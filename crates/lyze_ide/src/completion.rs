use std::collections::HashSet;
use std::sync::Arc;

use lyze_check::InferredUnit;
use lyze_db::{Db, FileKind, SourceFile};
use lyze_hir::{BindingKind, HirSourceMap, HirUnit, Stmt, TextSpan, html_script_body};
use lyze_types::{
    EnvKind, Ty, TypeId, TypeStore, UnitInferenceResult, builtin_globals, list_properties,
};

use crate::completion_scan::{
    CompletionReceiver, infer_repaired_completion_unit, scan_completion_context,
};
use crate::html_ide::{
    collect_html_classic_globals, complete_html_script_src, find_html_js_script_at,
};
use crate::suggested_narrow::{
    SuggestedCandidate, collect_demanded_member_names, collect_suggested_prop_providers,
    is_candidate_eligible_ty, suggest_for_completion_receiver,
};
use crate::util::{env_kind_for_file, span_contains, span_len};
use crate::{CheckOptions, CompletionItem, CompletionKind, stdlib_ide};

pub(crate) fn completions(db: &dyn Db, file: SourceFile, offset: u32) -> Vec<CompletionItem> {
    if file.kind(db) == FileKind::Html {
        if let Some(items) = complete_html_script_src(db, file, offset) {
            return items;
        }
        let Some((script_id, body_span)) = find_html_js_script_at(db, file, offset) else {
            return Vec::new();
        };
        let Some(raw_text) = html_script_body(db, file, script_id) else {
            return Vec::new();
        };
        let local_offset = offset.saturating_sub(body_span.start);
        let units = lyze_check::infer_file_units(db, file, CheckOptions::default());
        let unit = units.iter().find(|u| u.base_offset == body_span.start);
        let extra_globals = collect_html_classic_globals(db, file, script_id);
        return complete_in_js(
            db,
            file,
            Some(body_span),
            raw_text,
            local_offset,
            unit,
            &extra_globals,
        );
    }

    if file.kind(db) == FileKind::Dts {
        return Vec::new();
    }

    let raw_text = file.text(db);
    let units = lyze_check::infer_file_units(db, file, CheckOptions::default());
    let unit = units.first();
    complete_in_js(db, file, None, raw_text, offset, unit, &[])
}

fn strip_nullish(store: &mut TypeStore, ty: TypeId) -> TypeId {
    match store.get(ty) {
        Ty::Union(members) => {
            let filtered: Vec<TypeId> = members
                .iter()
                .copied()
                .filter(|&m| !matches!(store.get(m), Ty::Null | Ty::Undefined))
                .collect();
            if filtered.is_empty() {
                TypeStore::NEVER
            } else if filtered.len() == 1 {
                filtered[0]
            } else if filtered.len() == members.len() {
                ty
            } else {
                store.union(filtered)
            }
        }
        _ => ty,
    }
}

fn class_instance_type(store: &TypeStore, ctor_ty: TypeId) -> Option<TypeId> {
    match store.get(ctor_ty) {
        Ty::Callable(c) => c
            .prototype_ty
            .or_else(|| c.ctor_sigs.first().map(|s| s.ret))
            .or_else(|| c.call_sigs.first().map(|s| s.ret)),
        _ => None,
    }
}

fn find_enclosing_class_instance_type(
    hir: &HirUnit,
    source_map: &HirSourceMap,
    store: &TypeStore,
    binding_types: &[TypeId],
    expr_types: &[TypeId],
    offset: u32,
) -> Option<TypeId> {
    let mut best: Option<(u32, TypeId)> = None;

    for (idx, stmt) in hir.stmts.iter().enumerate() {
        let Stmt::ClassDecl(cls) = stmt else {
            continue;
        };
        let Some(&span) = source_map.stmt_spans.get(idx) else {
            continue;
        };
        if !span_contains(span, offset) {
            continue;
        }
        let Some(bid) = cls.name else {
            continue;
        };
        let Some(&ctor_ty) = binding_types.get(bid.0 as usize) else {
            continue;
        };
        let Some(inst_ty) = class_instance_type(store, ctor_ty) else {
            continue;
        };
        let len = span_len(span);
        if best.as_ref().is_none_or(|(best_len, _)| len < *best_len) {
            best = Some((len, inst_ty));
        }
    }

    for (idx, expr) in hir.exprs.iter().enumerate() {
        let lyze_hir::Expr::Class(cls) = expr else {
            continue;
        };
        let Some(&span) = source_map.expr_spans.get(idx) else {
            continue;
        };
        if !span_contains(span, offset) {
            continue;
        }
        let inst_ty = expr_types
            .get(idx)
            .copied()
            .and_then(|ty| class_instance_type(store, ty))
            .or_else(|| {
                cls.name
                    .and_then(|bid| binding_types.get(bid.0 as usize).copied())
                    .and_then(|ty| class_instance_type(store, ty))
            });
        let Some(inst_ty) = inst_ty else {
            continue;
        };
        let len = span_len(span);
        if best.as_ref().is_none_or(|(best_len, _)| len < *best_len) {
            best = Some((len, inst_ty));
        }
    }

    best.map(|(_, ty)| ty)
}

fn find_call_expr_type(
    hir: &HirUnit,
    source_map: &HirSourceMap,
    expr_types: &[TypeId],
    close_paren: usize,
) -> Option<TypeId> {
    let target_end = (close_paren + 1) as u32;
    for (idx, expr) in hir.exprs.iter().enumerate() {
        if !matches!(expr, lyze_hir::Expr::Call { .. }) {
            continue;
        }
        if let Some(&span) = source_map.expr_spans.get(idx)
            && span.end == target_end
            && let Some(&ty) = expr_types.get(idx)
        {
            return Some(ty);
        }
    }
    for (idx, &span) in source_map.expr_spans.iter().enumerate() {
        if span.end == target_end
            && let Some(&ty) = expr_types.get(idx)
        {
            return Some(ty);
        }
    }
    None
}

fn resolve_chain_root(
    root_name: &str,
    local_offset: u32,
    unit: Option<&InferredUnit>,
    repaired: Option<&(Arc<HirUnit>, Arc<HirSourceMap>, UnitInferenceResult)>,
    env: EnvKind,
) -> Option<(TypeStore, TypeId)> {
    if root_name == "this" {
        if let Some(u) = unit
            && let Some(ty) = find_enclosing_class_instance_type(
                &u.hir,
                &u.source_map,
                &u.inference.store,
                &u.inference.binding_types,
                &u.inference.expr_types,
                local_offset,
            )
        {
            return Some((u.inference.store.clone(), ty));
        }
        if let Some((hir, sm, inf)) = repaired
            && let Some(ty) = find_enclosing_class_instance_type(
                hir,
                sm,
                &inf.store,
                &inf.binding_types,
                &inf.expr_types,
                local_offset,
            )
        {
            return Some((inf.store.clone(), ty));
        }
        return None;
    }

    if let Some(u) = unit
        && let Some(idx) = u
            .hir
            .bindings
            .iter()
            .rposition(|b| b.name.as_ref() == root_name)
        && let Some(&ty) = u.inference.binding_types.get(idx)
        && !matches!(u.inference.store.get(ty), Ty::Error | Ty::Never)
    {
        return Some((u.inference.store.clone(), ty));
    }

    if let Some((hir, _, inf)) = repaired
        && let Some(idx) = hir
            .bindings
            .iter()
            .rposition(|b| b.name.as_ref() == root_name)
        && let Some(&ty) = inf.binding_types.get(idx)
        && !matches!(inf.store.get(ty), Ty::Error | Ty::Never)
    {
        return Some((inf.store.clone(), ty));
    }

    let mut store = TypeStore::new();
    let globals = builtin_globals(&mut store, env);
    globals
        .into_iter()
        .find(|(n, _)| n.as_ref() == root_name)
        .map(|(_, ty)| (store, ty))
}

fn walk_property_chain(
    store: &mut TypeStore,
    mut current_ty: TypeId,
    segments: &[(&str, bool)],
    strip_last: bool,
) -> Option<TypeId> {
    for &(prop_name, optional) in segments {
        if optional {
            current_ty = strip_nullish(store, current_ty);
        }
        let props = list_properties(store, current_ty);
        let (_, prop_ty) = props.into_iter().find(|(n, _)| n.as_ref() == prop_name)?;
        current_ty = prop_ty;
    }
    if strip_last {
        current_ty = strip_nullish(store, current_ty);
    }
    Some(current_ty)
}

fn complete_in_js(
    db: &dyn Db,
    file: SourceFile,
    body_span: Option<TextSpan>,
    raw_text: &str,
    local_offset: u32,
    unit: Option<&InferredUnit>,
    extra_globals: &[(Box<str>, Option<String>)],
) -> Vec<CompletionItem> {
    let env = if body_span.is_some() {
        EnvKind::Browser
    } else {
        env_kind_for_file(db, file)
    };
    let (prefix, receiver) = scan_completion_context(raw_text, local_offset);
    let prefix_lower = prefix.to_ascii_lowercase();
    let mut items = Vec::new();
    let mut seen = HashSet::new();

    let include_dom = stdlib_ide::include_dom_for_env(env);
    if let Some(recv) = receiver {
        let receiver_global_name = match &recv {
            CompletionReceiver::Chain(segments) if segments.len() == 1 => Some(segments[0].0),
            _ => None,
        };
        let repaired =
            infer_repaired_completion_unit(db, file, body_span, raw_text, local_offset, env);
        let recv_ref = &recv;
        let resolved: Option<(TypeStore, TypeId)> = match recv_ref {
            CompletionReceiver::Chain(segments) => {
                let (root_name, root_opt) = segments[0];
                resolve_chain_root(root_name, local_offset, unit, repaired.as_ref(), env).and_then(
                    |(mut store, mut root_ty)| {
                        if root_opt {
                            root_ty = strip_nullish(&mut store, root_ty);
                        }
                        let mut prev_opt = root_opt;
                        for &(seg_name, seg_opt) in &segments[1..] {
                            if prev_opt {
                                root_ty = strip_nullish(&mut store, root_ty);
                            }
                            let props = list_properties(&mut store, root_ty);
                            let (_, prop_ty) =
                                props.into_iter().find(|(n, _)| n.as_ref() == seg_name)?;
                            root_ty = prop_ty;
                            prev_opt = seg_opt;
                        }
                        if prev_opt {
                            root_ty = strip_nullish(&mut store, root_ty);
                        }
                        Some((store, root_ty))
                    },
                )
            }
            CompletionReceiver::Call {
                close_paren,
                optional,
                trailing,
            } => {
                let base = unit
                    .and_then(|u| {
                        find_call_expr_type(
                            &u.hir,
                            &u.source_map,
                            &u.inference.expr_types,
                            *close_paren,
                        )
                        .map(|ty| (u.inference.store.clone(), ty))
                    })
                    .or_else(|| {
                        repaired.as_ref().and_then(|(hir, sm, inf)| {
                            find_call_expr_type(hir, sm, &inf.expr_types, *close_paren)
                                .map(|ty| (inf.store.clone(), ty))
                        })
                    });
                base.and_then(|(mut store, mut ty)| {
                    if *optional {
                        ty = strip_nullish(&mut store, ty);
                    }
                    let final_ty = walk_property_chain(&mut store, ty, trailing, false)?;
                    Some((store, final_ty))
                })
            }
        };

        let mut ranked_items: Vec<(bool, usize, CompletionItem)> = Vec::new();
        let mut need_suggested = true;

        if let Some((mut store, recv_ty)) = resolved {
            let recv_ty = strip_nullish(&mut store, recv_ty);
            need_suggested = is_candidate_eligible_ty(&store, recv_ty);
            for (name, prop_ty) in list_properties(&mut store, recv_ty) {
                if !name.to_ascii_lowercase().starts_with(&prefix_lower) {
                    continue;
                }
                if !seen.insert(name.to_string()) {
                    continue;
                }
                let kind = match store.get(prop_ty) {
                    Ty::Callable(_) => CompletionKind::Method,
                    _ => CompletionKind::Property,
                };
                let documentation = stdlib_ide::member_doc(
                    &store,
                    recv_ty,
                    &name,
                    receiver_global_name,
                    include_dom,
                )
                .map(str::to_string);
                ranked_items.push((
                    false,
                    usize::MAX,
                    CompletionItem {
                        label: name.to_string(),
                        detail: Some(store.display(prop_ty)),
                        kind,
                        documentation,
                    },
                ));
            }
        }

        if need_suggested {
            let demanded_source = match recv_ref {
                CompletionReceiver::Chain(segments) if segments.len() == 1 => {
                    let root_name = segments[0].0;
                    unit.and_then(|u| {
                        let bidx = u
                            .hir
                            .bindings
                            .iter()
                            .rposition(|b| b.name.as_ref() == root_name)?;
                        Some(collect_demanded_member_names(
                            &u.hir,
                            lyze_hir::BindingId(bidx as u32),
                        ))
                    })
                    .or_else(|| {
                        repaired.as_ref().and_then(|(hir, _, _)| {
                            let bidx = hir
                                .bindings
                                .iter()
                                .rposition(|b| b.name.as_ref() == root_name)?;
                            Some(collect_demanded_member_names(
                                hir,
                                lyze_hir::BindingId(bidx as u32),
                            ))
                        })
                    })
                }
                _ => None,
            };
            if let Some(demanded) = demanded_source {
                for (name, is_call) in demanded {
                    if !name.to_ascii_lowercase().starts_with(&prefix_lower) {
                        continue;
                    }
                    if !seen.insert(name.clone()) {
                        continue;
                    }
                    ranked_items.push((
                        false,
                        usize::MAX,
                        CompletionItem {
                            label: name,
                            detail: Some(if is_call {
                                "(...args: unknown[]) => unknown".to_string()
                            } else {
                                "unknown".to_string()
                            }),
                            kind: if is_call {
                                CompletionKind::Method
                            } else {
                                CompletionKind::Property
                            },
                            documentation: None,
                        },
                    ));
                }
            }

            let suggested: Option<(TypeStore, Vec<SuggestedCandidate>)> = unit
                .and_then(|u| {
                    let mut st = u.inference.store.clone();
                    let cands = suggest_for_completion_receiver(
                        &u.hir,
                        &u.source_map,
                        &mut st,
                        &u.inference.binding_types,
                        &u.inference.expr_types,
                        recv_ref,
                        include_dom,
                    );
                    (!cands.is_empty()).then_some((st, cands))
                })
                .or_else(|| {
                    repaired.as_ref().and_then(|(hir, sm, inf)| {
                        let mut st = inf.store.clone();
                        let cands = suggest_for_completion_receiver(
                            hir,
                            sm,
                            &mut st,
                            &inf.binding_types,
                            &inf.expr_types,
                            recv_ref,
                            include_dom,
                        );
                        (!cands.is_empty()).then_some((st, cands))
                    })
                });

            if let Some((mut store, cands)) = suggested {
                let aggregated = collect_suggested_prop_providers(&mut store, &cands);
                for (name, prop_ty, providers) in aggregated {
                    if !name.to_ascii_lowercase().starts_with(&prefix_lower) {
                        continue;
                    }
                    if !seen.insert(name.clone()) {
                        continue;
                    }
                    let count = providers.len();
                    let prov_label = providers.join(" | ");
                    let kind = match store.get(prop_ty) {
                        Ty::Callable(_) => CompletionKind::Method,
                        _ => CompletionKind::Property,
                    };
                    let documentation = cands.first().and_then(|c| {
                        stdlib_ide::member_doc(&store, c.ty, &name, None, include_dom)
                            .map(str::to_string)
                    });
                    ranked_items.push((
                        true,
                        count,
                        CompletionItem {
                            label: name,
                            detail: Some(format!(
                                "{} (suggested: {prov_label})",
                                store.display(prop_ty)
                            )),
                            kind,
                            documentation,
                        },
                    ));
                }
            }
        }

        ranked_items.sort_by(|a, b| {
            a.0.cmp(&b.0)
                .then_with(|| b.1.cmp(&a.1))
                .then_with(|| is_all_caps_const(&a.2.label).cmp(&is_all_caps_const(&b.2.label)))
                .then_with(|| a.2.label.cmp(&b.2.label))
        });
        items.extend(ranked_items.into_iter().map(|(_, _, item)| item));
        return items;
    }

    if let Some(u) = unit {
        for (idx, binding) in u.hir.bindings.iter().enumerate() {
            if !binding.name.to_ascii_lowercase().starts_with(&prefix_lower) {
                continue;
            }
            if !seen.insert(binding.name.to_string()) {
                continue;
            }
            let detail = u
                .inference
                .binding_types
                .get(idx)
                .map(|&ty| u.inference.store.display(ty));
            let kind = match binding.kind {
                BindingKind::Function => CompletionKind::Function,
                BindingKind::Class => CompletionKind::Class,
                _ => CompletionKind::Variable,
            };
            items.push(CompletionItem {
                label: binding.name.to_string(),
                detail,
                kind,
                documentation: None,
            });
        }
    }

    for (name, detail) in extra_globals {
        if !name.to_ascii_lowercase().starts_with(&prefix_lower) {
            continue;
        }
        if !seen.insert(name.to_string()) {
            continue;
        }
        items.push(CompletionItem {
            label: name.to_string(),
            detail: detail.clone(),
            kind: CompletionKind::Variable,
            documentation: None,
        });
    }

    let mut store = TypeStore::new();
    for (name, ty) in builtin_globals(&mut store, env) {
        if !name.to_ascii_lowercase().starts_with(&prefix_lower) {
            continue;
        }
        if !seen.insert(name.to_string()) {
            continue;
        }
        let kind = match store.get(ty) {
            Ty::Callable(_) => CompletionKind::Function,
            _ => CompletionKind::Variable,
        };
        let documentation = stdlib_ide::global_doc(&name, include_dom).map(str::to_string);
        items.push(CompletionItem {
            label: name.to_string(),
            detail: Some(store.display(ty)),
            kind,
            documentation,
        });
    }

    items.sort_by(|a, b| a.label.cmp(&b.label));
    items
}

fn is_all_caps_const(label: &str) -> bool {
    label.len() >= 2
        && label
            .bytes()
            .all(|b| b.is_ascii_uppercase() || b.is_ascii_digit() || b == b'_')
        && label.bytes().any(|b| b.is_ascii_uppercase())
}
