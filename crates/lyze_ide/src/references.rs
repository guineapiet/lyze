use std::path::{Path, PathBuf};

use lyze_db::{Db, FileKind, JsUnit, ScriptId, SourceFile};
use lyze_hir::{
    BindingId, BindingKind, HirSourceMap, HirUnit, ScriptKind, Stmt, html_source_map,
    html_structure, unit_hir, unit_source_map,
};
use lyze_resolve::{ResolutionResult, ResolveMode, resolve_specifier};

use crate::html_ide::{collect_html_global_refs, find_html_js_script_at};
use crate::util::{SymbolTarget, target_at_offset};
use crate::{DocumentSymbol, Location, SymbolKind};

pub(crate) fn find_references(db: &dyn Db, file: SourceFile, offset: u32) -> Vec<Location> {
    let mut locations = Vec::new();

    if file.kind(db) == FileKind::Html {
        let Some((script_id, body_span)) = find_html_js_script_at(db, file, offset) else {
            return locations;
        };
        let unit = JsUnit::Embedded {
            host: file,
            script: script_id,
        };
        let hir = unit_hir(db, unit);
        let source_map = unit_source_map(db, unit);
        let local_offset = offset.saturating_sub(body_span.start);
        let target = target_at_offset(&hir, &source_map, local_offset);

        match target {
            Some(SymbolTarget::Binding(bid)) => {
                let binding = &hir.bindings[bid.0 as usize];
                let is_top_classic = !hir.is_module
                    && hir
                        .top_level_decls
                        .iter()
                        .any(|d| d.binding == bid && d.name == binding.name);
                if is_top_classic {
                    collect_html_global_refs(db, file, &binding.name, &mut locations);
                } else {
                    collect_local_refs(
                        file.path(db),
                        &hir,
                        &source_map,
                        body_span.start,
                        bid,
                        &mut locations,
                    );
                }
            }
            Some(SymbolTarget::Unresolved(name)) => {
                collect_html_global_refs(db, file, &name, &mut locations);
            }
            None => {}
        }
    } else if file.kind(db) != FileKind::Dts {
        let unit = JsUnit::Standalone(file);
        let hir = unit_hir(db, unit);
        let source_map = unit_source_map(db, unit);
        if let Some(SymbolTarget::Binding(bid)) = target_at_offset(&hir, &source_map, offset) {
            collect_local_refs(file.path(db), &hir, &source_map, 0, bid, &mut locations);
            let binding = &hir.bindings[bid.0 as usize];
            if binding.exported {
                collect_cross_file_import_refs(db, file, &binding.name, &mut locations);
            }
        }
    }

    locations.sort_by(|a, b| {
        (a.path.as_path(), a.span.start, a.span.end).cmp(&(
            b.path.as_path(),
            b.span.start,
            b.span.end,
        ))
    });
    locations.dedup();
    locations
}

pub(crate) fn document_symbols(db: &dyn Db, file: SourceFile) -> Vec<DocumentSymbol> {
    let mut symbols = Vec::new();

    if file.kind(db) == FileKind::Html {
        let structure = html_structure(db, file);
        let html_sm = html_source_map(db, file);
        for script in &structure.scripts {
            if script.in_template
                || !script.is_inline
                || !matches!(script.kind, ScriptKind::Classic | ScriptKind::Module)
            {
                continue;
            }
            let Some(body_span) = html_sm
                .scripts
                .get(script.index as usize)
                .and_then(|s| s.body_span)
            else {
                continue;
            };
            let unit = JsUnit::Embedded {
                host: file,
                script: ScriptId(script.index),
            };
            let hir = unit_hir(db, unit);
            let source_map = unit_source_map(db, unit);
            collect_unit_symbols(&hir, &source_map, body_span.start, &mut symbols);
        }
    } else if file.kind(db) != FileKind::Dts {
        let unit = JsUnit::Standalone(file);
        let hir = unit_hir(db, unit);
        let source_map = unit_source_map(db, unit);
        collect_unit_symbols(&hir, &source_map, 0, &mut symbols);
    }

    symbols.sort_by(|a, b| {
        (a.span.start, a.span.end, a.name.as_str()).cmp(&(
            b.span.start,
            b.span.end,
            b.name.as_str(),
        ))
    });
    symbols
}

pub(crate) fn collect_local_refs(
    path: &Path,
    hir: &HirUnit,
    source_map: &HirSourceMap,
    base_offset: u32,
    binding_id: BindingId,
    out: &mut Vec<Location>,
) {
    if let Some(&span) = source_map.binding_spans.get(binding_id.0 as usize) {
        out.push(Location {
            path: path.to_path_buf(),
            span: span.offset_by(base_offset),
        });
    }
    for (idx, ref_data) in hir.references.iter().enumerate() {
        if ref_data.resolved == Some(binding_id)
            && let Some(&span) = source_map.reference_spans.get(idx)
        {
            out.push(Location {
                path: path.to_path_buf(),
                span: span.offset_by(base_offset),
            });
        }
    }
}

fn collect_cross_file_import_refs(
    db: &dyn Db,
    target_file: SourceFile,
    export_name: &str,
    out: &mut Vec<Location>,
) {
    let query = ImportRefQuery {
        target_path: lyze_db::normalize_path(target_file.path(db)),
        export_name,
    };
    for other in db.all_files() {
        if other == target_file || other.kind(db) == FileKind::Dts {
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
                let unit = JsUnit::Embedded {
                    host: other,
                    script: ScriptId(script.index),
                };
                let hir = unit_hir(db, unit);
                let source_map = unit_source_map(db, unit);
                scan_imports_for_refs(
                    db,
                    other,
                    Some(other),
                    &query,
                    &hir,
                    &source_map,
                    body_span.start,
                    out,
                );
            }
        } else {
            let unit = JsUnit::Standalone(other);
            let hir = unit_hir(db, unit);
            let source_map = unit_source_map(db, unit);
            scan_imports_for_refs(db, other, None, &query, &hir, &source_map, 0, out);
        }
    }
}

struct ImportRefQuery<'a> {
    target_path: PathBuf,
    export_name: &'a str,
}

#[allow(clippy::too_many_arguments)]
fn scan_imports_for_refs(
    db: &dyn Db,
    from_file: SourceFile,
    html_host: Option<SourceFile>,
    query: &ImportRefQuery<'_>,
    hir: &HirUnit,
    source_map: &HirSourceMap,
    base_offset: u32,
    out: &mut Vec<Location>,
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
        if lyze_db::normalize_path(&resolved) != query.target_path {
            continue;
        }
        for spec in specifiers {
            if spec.imported.as_ref() == query.export_name {
                collect_local_refs(
                    from_file.path(db),
                    hir,
                    source_map,
                    base_offset,
                    spec.local,
                    out,
                );
            }
        }
    }
}

fn collect_unit_symbols(
    hir: &HirUnit,
    source_map: &HirSourceMap,
    base_offset: u32,
    out: &mut Vec<DocumentSymbol>,
) {
    for decl in &hir.top_level_decls {
        let Some(&span) = source_map.binding_spans.get(decl.binding.0 as usize) else {
            continue;
        };
        let kind = match decl.kind {
            BindingKind::Function => SymbolKind::Function,
            BindingKind::Class => SymbolKind::Class,
            _ => SymbolKind::Variable,
        };
        out.push(DocumentSymbol {
            name: decl.name.to_string(),
            kind,
            span: span.offset_by(base_offset),
        });
    }
}
