use std::collections::BTreeMap;
use std::path::PathBuf;

use lyze_db::{Db, FileKind, JsUnit, ScriptId, SourceFile};
use lyze_hir::{
    AssignTarget, BindingId, BindingKind, CallArg, Expr, HirSourceMap, HirUnit, ObjectProp,
    Pattern, ScriptKind, Stmt, TextSpan, html_script_body, html_source_map, html_structure,
    unit_hir, unit_source_map,
};
use lyze_resolve::{ResolutionResult, ResolveMode, resolve_specifier};

use crate::TextEdit;
use crate::rename::{collect_binding_edits, is_id_continue};

pub(crate) fn is_node_modules_or_dts(db: &dyn Db, file: SourceFile) -> bool {
    file.kind(db) == FileKind::Dts
        || file
            .path(db)
            .components()
            .any(|c| c.as_os_str() == "node_modules")
}

pub(crate) fn is_import_from_external(
    db: &dyn Db,
    file: SourceFile,
    hir: &HirUnit,
    bid: BindingId,
) -> bool {
    let Some(binding) = hir.bindings.get(bid.0 as usize) else {
        return false;
    };
    if binding.kind != BindingKind::Import {
        return false;
    }
    let html_host = (file.kind(db) == FileKind::Html).then_some(file);
    for &stmt_id in &hir.root_stmts {
        let Stmt::ImportDecl { source, specifiers } = &hir.stmts[stmt_id.0 as usize] else {
            continue;
        };
        if specifiers.iter().any(|s| s.local == bid) {
            return match resolve_specifier(db, file, source, ResolveMode::Esm, html_host) {
                ResolutionResult::LocalFile(path) => match db.file_for_path(&path) {
                    Some(target) => is_node_modules_or_dts(db, target),
                    None => true,
                },
                _ => true,
            };
        }
    }
    false
}

pub(crate) fn resolve_import_rename_target(
    db: &dyn Db,
    file: SourceFile,
    hir: &HirUnit,
    source_map: &HirSourceMap,
    raw_text: &str,
    local_offset: u32,
    bid: BindingId,
) -> Option<(SourceFile, String)> {
    let html_host = (file.kind(db) == FileKind::Html).then_some(file);
    let local_binding = hir.bindings.get(bid.0 as usize)?;
    for &stmt_id in &hir.root_stmts {
        let Stmt::ImportDecl { source, specifiers } = &hir.stmts[stmt_id.0 as usize] else {
            continue;
        };
        let Some(spec) = specifiers.iter().find(|s| s.local == bid) else {
            continue;
        };
        let imported = spec.imported.as_ref();
        if imported == "default" || imported == "*" {
            return None;
        }
        let is_aliased = local_binding.name.as_ref() != imported;
        if is_aliased {
            let stmt_span = source_map.stmt_spans.get(stmt_id.0 as usize).copied()?;
            let imp_span = find_imported_spec_span(raw_text, stmt_span, imported)?;
            if local_offset < imp_span.start || local_offset > imp_span.end {
                return None;
            }
        }
        let ResolutionResult::LocalFile(path) =
            resolve_specifier(db, file, source, ResolveMode::Esm, html_host)
        else {
            return None;
        };
        let target_file = db.file_for_path(&path)?;
        if is_node_modules_or_dts(db, target_file) {
            return None;
        }
        return Some((target_file, imported.to_string()));
    }
    None
}

pub(crate) fn collect_export_names_for_binding(
    hir: &HirUnit,
    source_map: &HirSourceMap,
    bid: BindingId,
    name: &str,
) -> Vec<String> {
    let mut names = Vec::new();
    if let Some(binding) = hir.bindings.get(bid.0 as usize)
        && binding.exported
    {
        names.push(name.to_string());
    }
    for &stmt_id in &hir.root_stmts {
        let Some(Stmt::ExportNamed {
            source: None,
            specifiers,
            decl: None,
        }) = hir.stmts.get(stmt_id.0 as usize)
        else {
            continue;
        };
        for (local_name, exported_name, local_bid) in specifiers {
            if *local_bid == Some(bid)
                && local_name == exported_name
                && !names.iter().any(|n| n == exported_name.as_ref())
            {
                names.push(exported_name.to_string());
            }
        }
    }
    if is_cjs_exported_binding(hir, source_map, bid, name) && !names.iter().any(|n| n == name) {
        names.push(name.to_string());
    }
    names
}

pub(crate) fn find_cjs_exported_binding(
    hir: &HirUnit,
    _raw_text: &str,
    export_name: &str,
) -> Option<BindingId> {
    if let Some(decl) = hir
        .top_level_decls
        .iter()
        .find(|d| d.name.as_ref() == export_name)
    {
        return Some(decl.binding);
    }
    for &stmt_id in &hir.root_stmts {
        if let Some(Stmt::ExportNamed {
            source: None,
            specifiers,
            decl: None,
        }) = hir.stmts.get(stmt_id.0 as usize)
        {
            for (_, exported, local_bid) in specifiers {
                if exported.as_ref() == export_name
                    && let Some(bid) = local_bid
                {
                    return Some(*bid);
                }
            }
        }
    }
    for expr in &hir.exprs {
        let Expr::Assign { target, value, .. } = expr else {
            continue;
        };
        if is_module_exports_target(hir, target)
            && let Some(Expr::Object(props)) = hir.exprs.get(value.0 as usize)
        {
            for prop in props {
                if let ObjectProp::Prop { key, value: v } = prop
                    && key.as_ref() == export_name
                    && let Some(Expr::Ident { ref_id }) = hir.exprs.get(v.0 as usize)
                    && let Some(r) = hir.references.get(ref_id.0 as usize)
                    && let Some(bid) = r.resolved
                {
                    return Some(bid);
                }
            }
        } else if is_cjs_named_export_target(hir, target, export_name)
            && let Some(Expr::Ident { ref_id }) = hir.exprs.get(value.0 as usize)
            && let Some(r) = hir.references.get(ref_id.0 as usize)
            && let Some(bid) = r.resolved
        {
            return Some(bid);
        }
    }
    None
}

pub(crate) fn collect_cjs_export_obj_ref_spans(
    hir: &HirUnit,
    source_map: &HirSourceMap,
    old_name: &str,
) -> Vec<TextSpan> {
    let mut out = Vec::new();
    for expr in &hir.exprs {
        let Expr::Assign { target, value, .. } = expr else {
            continue;
        };
        if !is_module_exports_target(hir, target) {
            continue;
        }
        let Some(Expr::Object(props)) = hir.exprs.get(value.0 as usize) else {
            continue;
        };
        for prop in props {
            if let ObjectProp::Prop { key, value: v } = prop
                && key.as_ref() == old_name
                && let Some(&span) = source_map.expr_spans.get(v.0 as usize)
            {
                out.push(span);
            }
        }
    }
    out
}

fn is_cjs_exported_binding(
    hir: &HirUnit,
    _source_map: &HirSourceMap,
    bid: BindingId,
    name: &str,
) -> bool {
    for expr in &hir.exprs {
        let Expr::Assign { target, value, .. } = expr else {
            continue;
        };
        if is_module_exports_target(hir, target)
            && let Some(Expr::Object(props)) = hir.exprs.get(value.0 as usize)
        {
            for prop in props {
                if let ObjectProp::Prop { key, value: v } = prop
                    && key.as_ref() == name
                    && let Some(Expr::Ident { ref_id }) = hir.exprs.get(v.0 as usize)
                    && let Some(r) = hir.references.get(ref_id.0 as usize)
                    && r.resolved == Some(bid)
                {
                    return true;
                }
            }
        } else if is_cjs_named_export_target(hir, target, name)
            && let Some(Expr::Ident { ref_id }) = hir.exprs.get(value.0 as usize)
            && let Some(r) = hir.references.get(ref_id.0 as usize)
            && r.resolved == Some(bid)
        {
            return true;
        }
    }
    false
}

fn is_module_exports_target(hir: &HirUnit, target: &AssignTarget) -> bool {
    let AssignTarget::Member { object, prop } = target else {
        return false;
    };
    if prop.as_ref() != "exports" {
        return false;
    }
    matches!(
        hir.exprs.get(object.0 as usize),
        Some(Expr::Ident { ref_id })
            if hir.references.get(ref_id.0 as usize).is_some_and(|r| r.name.as_ref() == "module")
    )
}

fn is_cjs_named_export_target(hir: &HirUnit, target: &AssignTarget, name: &str) -> bool {
    let AssignTarget::Member { object, prop } = target else {
        return false;
    };
    if prop.as_ref() != name {
        return false;
    }
    match hir.exprs.get(object.0 as usize) {
        Some(Expr::Ident { ref_id }) => hir
            .references
            .get(ref_id.0 as usize)
            .is_some_and(|r| r.name.as_ref() == "exports"),
        Some(Expr::Member {
            object: inner_obj,
            prop: inner_prop,
            ..
        }) => {
            inner_prop.as_ref() == "exports"
                && matches!(
                    hir.exprs.get(inner_obj.0 as usize),
                    Some(Expr::Ident { ref_id })
                        if hir.references.get(ref_id.0 as usize).is_some_and(|r| r.name.as_ref() == "module")
                )
        }
        _ => false,
    }
}

pub(crate) fn collect_cross_file_export_edits(
    db: &dyn Db,
    target_file: SourceFile,
    old_name: &str,
    new_name: &str,
    edits: &mut BTreeMap<PathBuf, Vec<TextEdit>>,
) {
    let target_path = lyze_db::normalize_path(target_file.path(db));
    for other in db.all_files() {
        if is_node_modules_or_dts(db, other) {
            continue;
        }
        scan_jsdoc_import_refs_for_rename(
            db,
            other,
            &target_path,
            other.text(db),
            old_name,
            new_name,
            edits,
        );
        if other == target_file {
            continue;
        }
        if other.kind(db) == FileKind::Html {
            let structure = html_structure(db, other);
            let html_sm = html_source_map(db, other);
            for script in &structure.scripts {
                if script.in_template || !script.is_inline || script.kind != ScriptKind::Module {
                    continue;
                }
                let Some(body_span) = html_sm
                    .scripts
                    .get(script.index as usize)
                    .and_then(|s| s.body_span)
                else {
                    continue;
                };
                let sid = ScriptId(script.index);
                let unit = JsUnit::Embedded {
                    host: other,
                    script: sid,
                };
                let hir = unit_hir(db, unit);
                let source_map = unit_source_map(db, unit);
                let raw_text = html_script_body(db, other, sid).as_deref().unwrap_or("");
                scan_imports_for_rename(
                    db,
                    other,
                    Some(other),
                    &target_path,
                    &hir,
                    &source_map,
                    raw_text,
                    body_span.start,
                    old_name,
                    new_name,
                    edits,
                );
            }
        } else {
            let unit = JsUnit::Standalone(other);
            let hir = unit_hir(db, unit);
            let source_map = unit_source_map(db, unit);
            let raw_text = other.text(db);
            scan_imports_for_rename(
                db,
                other,
                None,
                &target_path,
                &hir,
                &source_map,
                raw_text,
                0,
                old_name,
                new_name,
                edits,
            );
            scan_cjs_requires_for_rename(
                db,
                other,
                &target_path,
                &hir,
                &source_map,
                raw_text,
                old_name,
                new_name,
                edits,
            );
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn scan_imports_for_rename(
    db: &dyn Db,
    from_file: SourceFile,
    html_host: Option<SourceFile>,
    target_path: &PathBuf,
    hir: &HirUnit,
    source_map: &HirSourceMap,
    raw_text: &str,
    base_offset: u32,
    old_name: &str,
    new_name: &str,
    edits: &mut BTreeMap<PathBuf, Vec<TextEdit>>,
) {
    for &stmt_id in &hir.root_stmts {
        let Stmt::ImportDecl { source, specifiers } = &hir.stmts[stmt_id.0 as usize] else {
            continue;
        };
        let ResolutionResult::LocalFile(resolved) =
            resolve_specifier(db, from_file, source, ResolveMode::Esm, html_host)
        else {
            continue;
        };
        if &lyze_db::normalize_path(&resolved) != target_path {
            continue;
        }
        let stmt_span = source_map.stmt_spans.get(stmt_id.0 as usize).copied();
        for spec in specifiers {
            if spec.imported.as_ref() != old_name {
                continue;
            }
            let local_binding = hir.bindings.get(spec.local.0 as usize);
            let is_aliased = local_binding.is_some_and(|b| b.name.as_ref() != old_name);
            if is_aliased {
                if let Some(span) = stmt_span
                    && let Some(imp_span) = find_imported_spec_span(raw_text, span, old_name)
                {
                    edits
                        .entry(from_file.path(db).to_path_buf())
                        .or_default()
                        .push(TextEdit {
                            span: imp_span.offset_by(base_offset),
                            new_text: new_name.to_string(),
                        });
                }
            } else {
                collect_binding_edits(
                    from_file.path(db),
                    hir,
                    source_map,
                    raw_text,
                    base_offset,
                    spec.local,
                    old_name,
                    new_name,
                    false,
                    edits,
                );
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn scan_cjs_requires_for_rename(
    db: &dyn Db,
    from_file: SourceFile,
    target_path: &PathBuf,
    hir: &HirUnit,
    source_map: &HirSourceMap,
    raw_text: &str,
    old_name: &str,
    new_name: &str,
    edits: &mut BTreeMap<PathBuf, Vec<TextEdit>>,
) {
    for &stmt_id in &hir.root_stmts {
        let Some(Stmt::VarDecl { declarators, .. }) = hir.stmts.get(stmt_id.0 as usize) else {
            continue;
        };
        let stmt_span = source_map.stmt_spans.get(stmt_id.0 as usize).copied();
        for decl in declarators {
            let Some(init_id) = decl.init else {
                continue;
            };
            let Some(Expr::Call { callee, args, .. }) = hir.exprs.get(init_id.0 as usize) else {
                continue;
            };
            let is_require = matches!(
                hir.exprs.get(callee.0 as usize),
                Some(Expr::Ident { ref_id })
                    if hir.references.get(ref_id.0 as usize).is_some_and(|r| r.name.as_ref() == "require")
            );
            if !is_require || args.len() != 1 {
                continue;
            }
            let CallArg::Expr(arg_id) = args[0] else {
                continue;
            };
            let Some(Expr::Str(spec)) = hir.exprs.get(arg_id.0 as usize) else {
                continue;
            };
            let ResolutionResult::LocalFile(resolved) =
                resolve_specifier(db, from_file, spec, ResolveMode::Cjs, None)
            else {
                continue;
            };
            if &lyze_db::normalize_path(&resolved) != target_path {
                continue;
            }
            let Pattern::Object { props, .. } = &decl.pattern else {
                continue;
            };
            for (key, inner, _) in props {
                if key.as_ref() != old_name {
                    continue;
                }
                if let Pattern::Ident(local_bid) = inner {
                    let is_aliased = hir
                        .bindings
                        .get(local_bid.0 as usize)
                        .is_some_and(|b| b.name.as_ref() != old_name);
                    if is_aliased {
                        if let Some(span) = stmt_span
                            && let Some(key_span) =
                                find_imported_spec_span(raw_text, span, old_name)
                        {
                            edits
                                .entry(from_file.path(db).to_path_buf())
                                .or_default()
                                .push(TextEdit {
                                    span: key_span,
                                    new_text: new_name.to_string(),
                                });
                        }
                    } else {
                        if let Some(&bspan) = source_map.binding_spans.get(local_bid.0 as usize) {
                            edits
                                .entry(from_file.path(db).to_path_buf())
                                .or_default()
                                .push(TextEdit {
                                    span: bspan,
                                    new_text: new_name.to_string(),
                                });
                        }
                        for (idx, r) in hir.references.iter().enumerate() {
                            if r.resolved == Some(*local_bid)
                                && let Some(&rspan) = source_map.reference_spans.get(idx)
                            {
                                edits
                                    .entry(from_file.path(db).to_path_buf())
                                    .or_default()
                                    .push(TextEdit {
                                        span: rspan,
                                        new_text: new_name.to_string(),
                                    });
                            }
                        }
                    }
                }
            }
        }
    }
}

fn scan_jsdoc_import_refs_for_rename(
    db: &dyn Db,
    from_file: SourceFile,
    target_path: &PathBuf,
    raw_text: &str,
    old_name: &str,
    new_name: &str,
    edits: &mut BTreeMap<PathBuf, Vec<TextEdit>>,
) {
    let html_host = (from_file.kind(db) == FileKind::Html).then_some(from_file);
    let mut search_from = 0usize;
    while let Some(rel) = raw_text[search_from..].find("import(") {
        let pos = search_from + rel + "import(".len();
        search_from = pos;
        let rest = &raw_text[pos..];
        let trimmed = rest.trim_start();
        let ws = rest.len() - trimmed.len();
        let Some(quote) = trimmed.chars().next().filter(|&c| c == '\'' || c == '"') else {
            continue;
        };
        let after_q = &trimmed[quote.len_utf8()..];
        let Some(end_q) = after_q.find(quote) else {
            continue;
        };
        let spec = &after_q[..end_q];
        let after_spec = &after_q[end_q + quote.len_utf8()..];
        let after_ws = after_spec.trim_start();
        let ws2 = after_spec.len() - after_ws.len();
        let Some(after_paren) = after_ws.strip_prefix(')') else {
            continue;
        };
        let after_paren_ws = after_paren.trim_start();
        let ws3 = after_paren.len() - after_paren_ws.len();
        let Some(after_dot) = after_paren_ws.strip_prefix('.') else {
            continue;
        };
        let after_dot_ws = after_dot.trim_start();
        let ws4 = after_dot.len() - after_dot_ws.len();
        if !after_dot_ws.starts_with(old_name) {
            continue;
        }
        let next_ch = after_dot_ws[old_name.len()..].chars().next();
        if next_ch.is_some_and(is_id_continue) {
            continue;
        }
        let ResolutionResult::LocalFile(resolved) =
            resolve_specifier(db, from_file, spec, ResolveMode::Esm, html_host)
        else {
            continue;
        };
        if &lyze_db::normalize_path(&resolved) != target_path {
            continue;
        }
        let ident_start =
            pos + ws + quote.len_utf8() + end_q + quote.len_utf8() + ws2 + 1 + ws3 + 1 + ws4;
        let ident_end = ident_start + old_name.len();
        edits
            .entry(from_file.path(db).to_path_buf())
            .or_default()
            .push(TextEdit {
                span: TextSpan::new(ident_start as u32, ident_end as u32),
                new_text: new_name.to_string(),
            });
    }
}

pub(crate) fn find_imported_spec_span(
    raw_text: &str,
    stmt_span: TextSpan,
    imported_name: &str,
) -> Option<TextSpan> {
    let slice = raw_text.get(stmt_span.start as usize..stmt_span.end as usize)?;
    let open = slice.find('{')?;
    let close_rel = slice[open + 1..].find('}')?;
    let clause_start = open + 1;
    let clause = &slice[clause_start..clause_start + close_rel];

    let mut offset = 0usize;
    for part in clause.split(',') {
        let part_start = clause_start + offset;
        offset += part.len() + 1;
        let trimmed_start = part.len() - part.trim_start().len();
        let trimmed = part.trim();
        if trimmed.is_empty() {
            continue;
        }
        let first_end = trimmed
            .find(|c: char| !is_id_continue(c))
            .unwrap_or(trimmed.len());
        let first_ident = &trimmed[..first_end];
        if first_ident == imported_name {
            let abs_start = stmt_span.start as usize + part_start + trimmed_start;
            let abs_end = abs_start + first_ident.len();
            return Some(TextSpan::new(abs_start as u32, abs_end as u32));
        }
    }
    None
}
