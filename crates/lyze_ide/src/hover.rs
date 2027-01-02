use lyze_check::InferredUnit;
use lyze_db::{Db, FileKind, SourceFile};
use lyze_hir::{BindingId, BindingKind, ClassData, ClassMethodKind, Expr, Stmt};
use lyze_resolve::{ResolutionResult, ResolveMode, resolve_specifier};
use lyze_types::{CallThrowInfo, FnSig, Ty, TypeId, TypeStore};

use crate::html_ide::{find_html_js_script_at, hover_html_attr_or_importmap};
use crate::suggested_narrow::{
    format_suggested_hover_note, suggest_for_unit_binding, suggest_for_unit_expr,
};
use crate::util::{
    append_jsdoc, binding_kind_label, env_kind_for_file, fn_domain_throw_names, fn_reject_names,
    format_fn_sig_param_ty, lookup_binding_jsdoc, span_contains, span_len,
};
use crate::{CheckOptions, HoverResult, stdlib_ide};

pub(crate) fn hover(db: &dyn Db, file: SourceFile, offset: u32) -> Option<HoverResult> {
    if file.kind(db) == FileKind::Html {
        if let Some(res) = hover_html_attr_or_importmap(db, file, offset) {
            return Some(res);
        }
        let body_span = find_html_js_script_at(db, file, offset)?.1;
        let units = lyze_check::infer_file_units(db, file, CheckOptions::default());
        let unit = units.iter().find(|u| u.base_offset == body_span.start)?;
        return hover_in_unit(db, file, unit, offset);
    }

    if file.kind(db) == FileKind::Dts {
        return None;
    }

    let units = lyze_check::infer_file_units(db, file, CheckOptions::default());
    let unit = units.first()?;
    hover_in_unit(db, file, unit, offset)
}

fn format_fn_display(store: &TypeStore, sig: &FnSig) -> String {
    let mut parts: Vec<String> = sig
        .params
        .iter()
        .enumerate()
        .map(|(i, p)| {
            let opt = if p.optional { "?" } else { "" };
            let pty = format_fn_sig_param_ty(store, sig, i, p.ty);
            format!("{}{opt}: {pty}", p.name)
        })
        .collect();
    if let Some(rest) = sig.rest_param {
        parts.push(format!("...rest: {}[]", store.display(rest)));
    }
    format!("({}) => {}", parts.join(", "), store.display(sig.ret))
}

fn fn_throw_suffix(store: &TypeStore, ty: TypeId) -> Option<String> {
    let Ty::Callable(c) = store.get(ty) else {
        return None;
    };
    let sig = c.call_sigs.first().or_else(|| c.ctor_sigs.first())?;
    let mut lines = Vec::new();
    let throw_names = fn_domain_throw_names(store, sig);
    if !throw_names.is_empty() {
        lines.push(format!("// may throw: {}", throw_names.join(" | ")));
    }
    let reject_names = fn_reject_names(store, sig);
    if !reject_names.is_empty() {
        lines.push(format!("// may reject: {}", reject_names.join(" | ")));
    }
    if lines.is_empty() {
        None
    } else {
        Some(lines.join("\n"))
    }
}

fn display_ty_for_hover(store: &TypeStore, ty: TypeId) -> String {
    if let Ty::Callable(c) = store.get(ty) {
        if !c.call_sigs.is_empty() {
            let first = format_fn_display(store, &c.call_sigs[0]);
            if c.call_sigs.len() == 1 {
                return first;
            }
            return format!("{first} (+{} overloads)", c.call_sigs.len() - 1);
        }
        if !c.ctor_sigs.is_empty() {
            let first = format_fn_display(store, &c.ctor_sigs[0]);
            if c.ctor_sigs.len() == 1 {
                return first;
            }
            return format!("{first} (+{} overloads)", c.ctor_sigs.len() - 1);
        }
    }
    store.display(ty)
}

fn format_binding_hover(
    store: &TypeStore,
    binding_kind: BindingKind,
    name: &str,
    flow_ty: TypeId,
    life_ty: TypeId,
    throw_override: Option<Option<String>>,
) -> String {
    let kind = binding_kind_label(binding_kind);
    let flow_display = display_ty_for_hover(store, flow_ty);
    let life_display = display_ty_for_hover(store, life_ty);
    let throw_line = throw_override
        .unwrap_or_else(|| {
            fn_throw_suffix(store, flow_ty).or_else(|| fn_throw_suffix(store, life_ty))
        })
        .map(|s| format!("\n{s}"))
        .unwrap_or_default();
    if flow_display == life_display
        || matches!(
            binding_kind,
            BindingKind::Function | BindingKind::Class | BindingKind::Import
        )
    {
        format!("```js\n({kind}) {name}: {flow_display}{throw_line}\n```")
    } else if !flow_display.contains('(')
        && !life_display.contains('(')
        && life_display.matches(" | ").count() <= 1
    {
        format!("```js\n({kind}) {name}: {flow_display} ({life_display}){throw_line}\n```")
    } else {
        format!(
            "```js\n({kind}) {name}: {flow_display}\n// lifecycle: {life_display}{throw_line}\n```"
        )
    }
}

fn call_site_throw_line(
    unit: &InferredUnit,
    callee_expr_idx: usize,
    declared_has_throws: bool,
) -> Option<Option<String>> {
    let call_idx = unit.hir.exprs.iter().position(
        |e| matches!(e, Expr::Call { callee, .. } if callee.0 as usize == callee_expr_idx),
    )?;
    let call_expr_id = lyze_hir::ExprId(call_idx as u32);
    if let Some(rejects) = unit.inference.call_rejects.get(&call_expr_id) {
        return Some(Some(format!("// may reject: {}", rejects.join(" | "))));
    }
    let info = unit.inference.call_throws.get(&call_expr_id)?;
    Some(match info {
        CallThrowInfo::Never if declared_has_throws => Some("// throws: never".to_string()),
        CallThrowInfo::Never => None,
        CallThrowInfo::May(errs) => Some(format!("// may throw: {}", errs.join(" | "))),
        CallThrowInfo::Always(errs) => Some(format!("// always throws: {}", errs.join(" | "))),
    })
}

fn hover_in_unit(
    db: &dyn Db,
    file: SourceFile,
    unit: &InferredUnit,
    offset: u32,
) -> Option<HoverResult> {
    let local = offset.saturating_sub(unit.base_offset);
    let mut best: Option<(
        u32,
        HoverResult,
        Option<BindingId>,
        Option<lyze_hir::ExprId>,
    )> = None;

    for (idx, &span) in unit.source_map.binding_spans.iter().enumerate() {
        if !span_contains(span, local) {
            continue;
        }
        let len = span_len(span);
        if best
            .as_ref()
            .is_none_or(|(best_len, _, _, _)| len < *best_len)
            && let (Some(binding), Some(&life_ty)) = (
                unit.hir.bindings.get(idx),
                unit.inference.binding_types.get(idx),
            )
        {
            let flow_ty = unit
                .inference
                .binding_init_types
                .get(idx)
                .copied()
                .unwrap_or(life_ty);
            let contents = format_binding_hover(
                &unit.inference.store,
                binding.kind,
                &binding.name,
                flow_ty,
                life_ty,
                None,
            );
            best = Some((
                len,
                HoverResult {
                    contents,
                    span: span.offset_by(unit.base_offset),
                },
                Some(BindingId(idx as u32)),
                None,
            ));
        }
    }

    let include_dom = stdlib_ide::include_dom_for_env(env_kind_for_file(db, file));

    for (idx, &span) in unit.source_map.reference_spans.iter().enumerate() {
        if !span_contains(span, local) {
            continue;
        }
        let len = span_len(span);
        if best
            .as_ref()
            .is_none_or(|(best_len, _, _, _)| len < *best_len)
            && let Some(ref_data) = unit.hir.references.get(idx)
        {
            if let Some(bid) = ref_data.resolved {
                if let (Some(binding), Some(&life_ty)) = (
                    unit.hir.bindings.get(bid.0 as usize),
                    unit.inference.binding_types.get(bid.0 as usize),
                ) {
                    let expr_idx = unit.hir.exprs.iter().position(
                        |e| matches!(e, Expr::Ident { ref_id } if ref_id.0 as usize == idx),
                    );
                    let flow_ty = expr_idx
                        .and_then(|e_idx| unit.inference.expr_types.get(e_idx).copied())
                        .unwrap_or(life_ty);
                    let declared_has_throws = fn_throw_suffix(&unit.inference.store, flow_ty)
                        .is_some()
                        || fn_throw_suffix(&unit.inference.store, life_ty).is_some();
                    let throw_override = expr_idx
                        .and_then(|e_idx| call_site_throw_line(unit, e_idx, declared_has_throws));
                    let contents = format_binding_hover(
                        &unit.inference.store,
                        binding.kind,
                        &binding.name,
                        flow_ty,
                        life_ty,
                        throw_override,
                    );
                    best = Some((
                        len,
                        HoverResult {
                            contents,
                            span: span.offset_by(unit.base_offset),
                        },
                        Some(bid),
                        expr_idx.map(|i| lyze_hir::ExprId(i as u32)),
                    ));
                }
            } else {
                let expr_idx =
                    unit.hir.exprs.iter().position(
                        |e| matches!(e, Expr::Ident { ref_id } if ref_id.0 as usize == idx),
                    );
                let ty = expr_idx.and_then(|e_idx| unit.inference.expr_types.get(e_idx).copied());
                let doc = stdlib_ide::global_doc(&ref_data.name, include_dom);
                if doc.is_some()
                    || ty.is_some_and(|t| !matches!(unit.inference.store.get(t), Ty::Unknown))
                {
                    let display = ty
                        .map(|t| display_ty_for_hover(&unit.inference.store, t))
                        .unwrap_or_else(|| "unknown".to_string());
                    let declared_has_throws =
                        ty.is_some_and(|t| fn_throw_suffix(&unit.inference.store, t).is_some());
                    let throw_line = expr_idx
                        .and_then(|e_idx| call_site_throw_line(unit, e_idx, declared_has_throws))
                        .unwrap_or_else(|| {
                            ty.and_then(|t| fn_throw_suffix(&unit.inference.store, t))
                        })
                        .map(|s| format!("\n{s}"))
                        .unwrap_or_default();
                    let mut contents = format!(
                        "```js\n(global) {}: {display}{throw_line}\n```",
                        ref_data.name
                    );
                    if let Some(d) = doc {
                        contents.push_str("\n\n");
                        contents.push_str(d);
                    }
                    best = Some((
                        len,
                        HoverResult {
                            contents,
                            span: span.offset_by(unit.base_offset),
                        },
                        None,
                        expr_idx.map(|i| lyze_hir::ExprId(i as u32)),
                    ));
                }
            }
        }
    }

    for (idx, &span) in unit.source_map.expr_spans.iter().enumerate() {
        if !span_contains(span, local) {
            continue;
        }
        let len = span_len(span);
        if best
            .as_ref()
            .is_none_or(|(best_len, _, _, _)| len < *best_len)
            && let Some(&ty) = unit.inference.expr_types.get(idx)
        {
            let display = display_ty_for_hover(&unit.inference.store, ty);
            let throw_line = unit
                .inference
                .call_throws
                .get(&lyze_hir::ExprId(idx as u32))
                .map(|info| match info {
                    CallThrowInfo::Never => "\n// throws: never".to_string(),
                    CallThrowInfo::May(errs) => format!("\n// may throw: {}", errs.join(" | ")),
                    CallThrowInfo::Always(errs) => {
                        format!("\n// always throws: {}", errs.join(" | "))
                    }
                })
                .or_else(|| {
                    if !matches!(unit.hir.exprs.get(idx), Some(Expr::Member { .. })) {
                        return None;
                    }
                    let declared_has_throws = fn_throw_suffix(&unit.inference.store, ty).is_some();
                    call_site_throw_line(unit, idx, declared_has_throws)
                        .unwrap_or_else(|| fn_throw_suffix(&unit.inference.store, ty))
                        .map(|s| format!("\n{s}"))
                })
                .unwrap_or_default();
            let mut contents = format!("```js\n{display}{throw_line}\n```");
            if let Some(Expr::Member { object, prop, .. }) = unit.hir.exprs.get(idx) {
                let receiver_ty = unit
                    .inference
                    .expr_types
                    .get(object.0 as usize)
                    .copied()
                    .unwrap_or(TypeStore::UNKNOWN);
                let receiver_global_name = match unit.hir.exprs.get(object.0 as usize) {
                    Some(Expr::Ident { ref_id }) => unit
                        .hir
                        .references
                        .get(ref_id.0 as usize)
                        .filter(|r| r.resolved.is_none())
                        .map(|r| r.name.as_ref()),
                    _ => None,
                };
                if let Some(doc) = stdlib_ide::member_doc(
                    &unit.inference.store,
                    receiver_ty,
                    prop,
                    receiver_global_name,
                    include_dom,
                ) {
                    contents.push_str("\n\n");
                    contents.push_str(doc);
                }
            }
            best = Some((
                len,
                HoverResult {
                    contents,
                    span: span.offset_by(unit.base_offset),
                },
                None,
                Some(lyze_hir::ExprId(idx as u32)),
            ));
        }
    }

    if let Some(member_hover) = hover_class_member(unit, local)
        && best
            .as_ref()
            .is_none_or(|(best_len, _, _, _)| span_len(member_hover.span) <= *best_len)
    {
        return Some(member_hover);
    }

    if best.is_none()
        && let Some(import_hover) = hover_import_specifier(db, file, unit, local)
    {
        return Some(import_hover);
    }

    best.map(|(_, mut res, bid, expr_id)| {
        if let Some(bid) = bid {
            let jsdoc = lookup_binding_jsdoc(db, file, &unit.hir, bid);
            append_jsdoc(&mut res.contents, jsdoc.as_ref());
        }
        let suggested = bid
            .map(|b| suggest_for_unit_binding(unit, b, include_dom))
            .filter(|c| !c.is_empty())
            .or_else(|| {
                expr_id
                    .map(|e| suggest_for_unit_expr(unit, e, include_dom))
                    .filter(|c| !c.is_empty())
            });
        if let Some(cands) = suggested {
            res.contents.push_str(&format_suggested_hover_note(&cands));
        }
        res
    })
}

fn hover_import_specifier(
    db: &dyn Db,
    file: SourceFile,
    unit: &InferredUnit,
    local: u32,
) -> Option<HoverResult> {
    let html_host = (file.kind(db) == FileKind::Html).then_some(file);
    let full_text = file.text(db);
    let base = unit.base_offset as usize;
    for &stmt_id in &unit.hir.root_stmts {
        let Stmt::ImportDecl { source, .. } = &unit.hir.stmts[stmt_id.0 as usize] else {
            continue;
        };
        let Some(&stmt_span) = unit.source_map.stmt_spans.get(stmt_id.0 as usize) else {
            continue;
        };
        if !span_contains(stmt_span, local) {
            continue;
        }
        let abs_start = base.saturating_add(stmt_span.start as usize);
        let abs_end = base
            .saturating_add(stmt_span.end as usize)
            .min(full_text.len());
        let stmt_text = full_text.get(abs_start..abs_end)?;
        let Some(rel) = stmt_text.rfind(source.as_ref()) else {
            continue;
        };
        let spec_span = lyze_hir::TextSpan::new(
            stmt_span.start.saturating_add(rel as u32),
            stmt_span.start.saturating_add((rel + source.len()) as u32),
        );
        if !span_contains(spec_span, local) {
            continue;
        }
        let contents = match resolve_specifier(db, file, source, ResolveMode::Esm, html_host) {
            ResolutionResult::LocalFile(path) => format!("Module: `{}`", path.display()),
            ResolutionResult::NodeBuiltin(name) => {
                format!("Built-in Node.js module: `node:{name}`")
            }
            ResolutionResult::ExternalUrl(url) => format!("External URL: `{url}`"),
            ResolutionResult::Unresolved => format!("unresolved module `{source}`"),
        };
        return Some(HoverResult {
            contents,
            span: spec_span.offset_by(unit.base_offset),
        });
    }
    None
}

fn resolve_class_ctor_ty(
    unit: &InferredUnit,
    class: &ClassData,
    expr_idx: Option<usize>,
) -> Option<TypeId> {
    if let Some(bid) = class.name
        && let Some(&ty) = unit.inference.binding_types.get(bid.0 as usize)
    {
        return Some(ty);
    }
    expr_idx.and_then(|idx| unit.inference.expr_types.get(idx).copied())
}

fn lookup_class_member_ty(
    store: &mut TypeStore,
    ctor_ty: TypeId,
    name: &str,
    is_static: bool,
) -> Option<TypeId> {
    let cloned = store.get(ctor_ty).clone();
    if is_static {
        if let Ty::Callable(c) = cloned {
            return c
                .static_props
                .iter()
                .find(|p| p.name.as_ref() == name)
                .map(|p| p.ty);
        }
        return None;
    }
    let inst_ty = match cloned {
        Ty::Callable(c) => c
            .ctor_sigs
            .first()
            .map(|s| s.ret)
            .or_else(|| c.nominal.and_then(|nom| store.nominal_instance_ty(nom))),
        _ => None,
    }?;
    lyze_types::lookup_member_on_type(store, inst_ty, name)
}

fn hover_class_member(unit: &InferredUnit, local: u32) -> Option<HoverResult> {
    let mut classes: Vec<(&ClassData, Option<usize>)> = Vec::new();
    for stmt in &unit.hir.stmts {
        if let Stmt::ClassDecl(class) = stmt {
            classes.push((class, None));
        }
    }
    for (idx, expr) in unit.hir.exprs.iter().enumerate() {
        if let Expr::Class(class) = expr {
            classes.push((class, Some(idx)));
        }
    }

    for (class, expr_idx) in classes {
        let class_name = class
            .name
            .and_then(|bid| unit.hir.bindings.get(bid.0 as usize))
            .map(|b| b.name.as_ref())
            .unwrap_or("(anonymous)");
        let ctor_ty = resolve_class_ctor_ty(unit, class, expr_idx);

        for method in &class.methods {
            let Some(&member_span) = unit
                .source_map
                .class_member_spans
                .get(method.span_id as usize)
            else {
                continue;
            };
            if !span_contains(member_span, local) {
                continue;
            }
            let mut store = unit.inference.store.clone();
            let ty = ctor_ty
                .and_then(|ct| {
                    lookup_class_member_ty(&mut store, ct, &method.name, method.is_static)
                })
                .unwrap_or(TypeStore::UNKNOWN);
            let display = display_ty_for_hover(&store, ty);
            let throw_line = fn_throw_suffix(&store, ty)
                .map(|s| format!("\n{s}"))
                .unwrap_or_default();
            let kind_label = match method.kind {
                ClassMethodKind::Method => "method",
                ClassMethodKind::Get => "getter",
                ClassMethodKind::Set => "setter",
            };
            let static_prefix = if method.is_static { "static " } else { "" };
            let mut contents = format!(
                "```js\n({static_prefix}{kind_label}) {class_name}.{}: {display}{throw_line}\n```",
                method.name
            );
            append_jsdoc(&mut contents, method.jsdoc.as_ref());
            return Some(HoverResult {
                contents,
                span: member_span.offset_by(unit.base_offset),
            });
        }

        for field in &class.fields {
            let Some(&member_span) = unit
                .source_map
                .class_member_spans
                .get(field.span_id as usize)
            else {
                continue;
            };
            if !span_contains(member_span, local) {
                continue;
            }
            let mut store = unit.inference.store.clone();
            let ty = ctor_ty
                .and_then(|ct| lookup_class_member_ty(&mut store, ct, &field.name, field.is_static))
                .unwrap_or(TypeStore::UNKNOWN);
            let display = display_ty_for_hover(&store, ty);
            let static_prefix = if field.is_static { "static " } else { "" };
            let mut contents = format!(
                "```js\n({static_prefix}property) {class_name}.{}: {display}\n```",
                field.name
            );
            append_jsdoc(&mut contents, field.jsdoc.as_ref());
            return Some(HoverResult {
                contents,
                span: member_span.offset_by(unit.base_offset),
            });
        }
    }

    None
}
