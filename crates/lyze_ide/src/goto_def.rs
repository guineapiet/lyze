use std::collections::HashSet;
use std::path::PathBuf;

use lyze_db::{Db, FileKind, JsUnit, SourceFile};
use lyze_hir::{
    BindingId, BindingKind, Expr, HirSourceMap, HirUnit, Stmt, TextSpan, unit_hir, unit_source_map,
};
use lyze_resolve::{ResolutionResult, ResolveMode, resolve_specifier};
use lyze_types::TypeStore;

use crate::goto_def_member::goto_user_member_def;
use crate::html_ide::{
    find_html_global_decl, find_html_js_script_at, goto_def_html_attr_or_importmap,
};
use crate::util::{SymbolTarget, env_kind_for_file, span_contains, span_len, target_at_offset};
use crate::{CheckOptions, Location, stdlib_ide};

pub(crate) fn goto_definition(db: &dyn Db, file: SourceFile, offset: u32) -> Option<Location> {
    if file.kind(db) == FileKind::Html {
        if let Some(loc) = goto_def_html_attr_or_importmap(db, file, offset) {
            return Some(loc);
        }
        let (script_id, body_span) = find_html_js_script_at(db, file, offset)?;
        let unit = JsUnit::Embedded {
            host: file,
            script: script_id,
        };
        let hir = unit_hir(db, unit);
        let source_map = unit_source_map(db, unit);
        return goto_def_in_unit(db, file, &hir, &source_map, body_span.start, offset);
    }

    if file.kind(db) == FileKind::Dts {
        return None;
    }

    let unit = JsUnit::Standalone(file);
    let hir = unit_hir(db, unit);
    let source_map = unit_source_map(db, unit);
    goto_def_in_unit(db, file, &hir, &source_map, 0, offset)
}

fn goto_def_in_unit(
    db: &dyn Db,
    file: SourceFile,
    hir: &HirUnit,
    source_map: &HirSourceMap,
    base_offset: u32,
    offset: u32,
) -> Option<Location> {
    let local = offset.saturating_sub(base_offset);
    let html_host = (file.kind(db) == FileKind::Html).then_some(file);

    let include_dom = stdlib_ide::include_dom_for_env(env_kind_for_file(db, file));

    if let Some(target) = target_at_offset(hir, source_map, local) {
        match target {
            SymbolTarget::Binding(bid) => {
                let binding = &hir.bindings[bid.0 as usize];
                if binding.kind == BindingKind::Import {
                    return resolve_import_binding_def(db, file, hir, bid, html_host);
                }
                let span = source_map
                    .binding_spans
                    .get(bid.0 as usize)
                    .copied()?
                    .offset_by(base_offset);
                return Some(Location {
                    path: file.path(db).to_path_buf(),
                    span,
                });
            }
            SymbolTarget::Unresolved(name) => {
                if file.kind(db) == FileKind::Html
                    && let Some(loc) = find_html_global_decl(db, file, &name)
                {
                    return Some(loc);
                }
                return stdlib_ide::global_def(&name, include_dom);
            }
        }
    }

    let mut best_member: Option<(u32, usize)> = None;
    for (idx, expr) in hir.exprs.iter().enumerate() {
        if matches!(expr, Expr::Member { .. })
            && let Some(&span) = source_map.expr_spans.get(idx)
            && span_contains(span, local)
        {
            let len = span_len(span);
            if best_member.is_none_or(|(best_len, _)| len < best_len) {
                best_member = Some((len, idx));
            }
        }
    }
    if let Some((_, member_idx)) = best_member
        && let Some(Expr::Member { object, prop, .. }) = hir.exprs.get(member_idx)
    {
        let units = lyze_check::infer_file_units(db, file, CheckOptions::default());
        if let Some(unit) = units.iter().find(|u| u.base_offset == base_offset) {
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
            if let Some(loc) = stdlib_ide::member_def(
                &unit.inference.store,
                receiver_ty,
                prop,
                receiver_global_name,
                include_dom,
            ) {
                return Some(loc);
            }
            if let Some(loc) = goto_user_member_def(db, file, unit, receiver_ty, prop) {
                return Some(loc);
            }
        }
    }

    for &stmt_id in &hir.root_stmts {
        if let Stmt::ImportDecl { source, .. } = &hir.stmts[stmt_id.0 as usize]
            && let Some(&span) = source_map.stmt_spans.get(stmt_id.0 as usize)
            && span_contains(span, local)
            && let ResolutionResult::LocalFile(path) =
                resolve_specifier(db, file, source, ResolveMode::Esm, html_host)
        {
            return Some(Location {
                path,
                span: TextSpan::new(0, 0),
            });
        }
    }

    None
}

fn resolve_import_binding_def(
    db: &dyn Db,
    from_file: SourceFile,
    hir: &HirUnit,
    binding_id: BindingId,
    html_host: Option<SourceFile>,
) -> Option<Location> {
    for &stmt_id in &hir.root_stmts {
        let Stmt::ImportDecl { source, specifiers } = &hir.stmts[stmt_id.0 as usize] else {
            continue;
        };
        let Some(spec) = specifiers.iter().find(|s| s.local == binding_id) else {
            continue;
        };
        let ResolutionResult::LocalFile(path) =
            resolve_specifier(db, from_file, source, ResolveMode::Esm, html_host)
        else {
            return None;
        };
        if let Some(target) = db.file_for_path(&path) {
            let mut visited = HashSet::new();
            visited.insert(lyze_db::normalize_path(from_file.path(db)));
            if let Some(loc) = find_exported_binding_loc(db, target, &spec.imported, &mut visited) {
                return Some(loc);
            }
        }
        return Some(Location {
            path,
            span: TextSpan::new(0, 0),
        });
    }
    None
}

fn find_exported_binding_loc(
    db: &dyn Db,
    file: SourceFile,
    export_name: &str,
    visited: &mut HashSet<PathBuf>,
) -> Option<Location> {
    let norm = lyze_db::normalize_path(file.path(db));
    if !visited.insert(norm) {
        return None;
    }

    let unit = JsUnit::Standalone(file);
    let hir = unit_hir(db, unit);
    let source_map = unit_source_map(db, unit);

    if let Some(decl) = hir
        .top_level_decls
        .iter()
        .find(|d| d.name.as_ref() == export_name)
        && let Some(&span) = source_map.binding_spans.get(decl.binding.0 as usize)
    {
        return Some(Location {
            path: file.path(db).to_path_buf(),
            span,
        });
    }

    for &stmt_id in &hir.root_stmts {
        match &hir.stmts[stmt_id.0 as usize] {
            Stmt::ExportNamed {
                source: None,
                specifiers,
                ..
            } => {
                for (_, exported, local_bid) in specifiers {
                    if exported.as_ref() == export_name
                        && let Some(bid) = local_bid
                        && let Some(&span) = source_map.binding_spans.get(bid.0 as usize)
                    {
                        return Some(Location {
                            path: file.path(db).to_path_buf(),
                            span,
                        });
                    }
                }
            }
            Stmt::ExportNamed {
                source: Some(src),
                specifiers,
                ..
            } => {
                for (local_name, exported, _) in specifiers {
                    if exported.as_ref() == export_name
                        && let ResolutionResult::LocalFile(target_path) =
                            resolve_specifier(db, file, src, ResolveMode::Esm, None)
                        && let Some(target_file) = db.file_for_path(&target_path)
                        && let Some(loc) =
                            find_exported_binding_loc(db, target_file, local_name, visited)
                    {
                        return Some(loc);
                    }
                }
            }
            Stmt::ExportAll {
                source: src,
                exported: None,
            } if export_name != "default" => {
                if let ResolutionResult::LocalFile(target_path) =
                    resolve_specifier(db, file, src, ResolveMode::Esm, None)
                    && let Some(target_file) = db.file_for_path(&target_path)
                    && let Some(loc) =
                        find_exported_binding_loc(db, target_file, export_name, visited)
                {
                    return Some(loc);
                }
            }
            Stmt::ExportDefault { .. } if export_name == "default" => {
                if let Some(&span) = source_map.stmt_spans.get(stmt_id.0 as usize) {
                    return Some(Location {
                        path: file.path(db).to_path_buf(),
                        span,
                    });
                }
            }
            _ => {}
        }
    }

    None
}
