use std::path::{Component, Path, PathBuf};

use lyze_db::{Db, JsUnit, ScriptId, SourceFile};
use lyze_hir::{
    ScriptKind, TextSpan, html_importmap_data, html_importmap_source_map, html_source_map,
    html_structure, unit_hir, unit_source_map,
};
use lyze_resolve::{ResolutionResult, resolve_html_script_src};

use crate::references::collect_local_refs;
use crate::util::{snap_char_boundary, span_contains};
use crate::{CompletionItem, CompletionKind, HoverResult, Location};

pub(crate) fn find_html_js_script_at(
    db: &dyn Db,
    file: SourceFile,
    offset: u32,
) -> Option<(ScriptId, TextSpan)> {
    let structure = html_structure(db, file);
    let html_sm = html_source_map(db, file);
    for script in &structure.scripts {
        if script.in_template
            || !script.is_inline
            || !matches!(script.kind, ScriptKind::Classic | ScriptKind::Module)
        {
            continue;
        }
        if let Some(body_span) = html_sm
            .scripts
            .get(script.index as usize)
            .and_then(|s| s.body_span)
            && span_contains(body_span, offset)
        {
            return Some((ScriptId(script.index), body_span));
        }
    }
    None
}

pub(crate) fn hover_html_attr_or_importmap(
    db: &dyn Db,
    file: SourceFile,
    offset: u32,
) -> Option<HoverResult> {
    let structure = html_structure(db, file);
    let html_sm = html_source_map(db, file);

    for script in &structure.scripts {
        let Some(spans) = html_sm.scripts.get(script.index as usize) else {
            continue;
        };
        if let (Some(src), Some(src_span)) = (&script.src, spans.src_value_span)
            && span_contains(src_span, offset)
        {
            let contents = match resolve_html_script_src(db, file, src) {
                ResolutionResult::LocalFile(path) => format!("Script: `{}`", path.display()),
                ResolutionResult::NodeBuiltin(name) => {
                    format!("Built-in Node.js module: `node:{name}`")
                }
                ResolutionResult::ExternalUrl(url) => format!("External script: `{url}`"),
                ResolutionResult::Unresolved => format!("unresolved script `{src}`"),
            };
            return Some(HoverResult {
                contents,
                span: src_span,
            });
        }
        if !script.in_template
            && script.is_inline
            && script.kind == ScriptKind::ImportMap
            && let Some(body_span) = spans.body_span
            && span_contains(body_span, offset)
        {
            let script_id = ScriptId(script.index);
            let data = html_importmap_data(db, file, script_id);
            let map_sm = html_importmap_source_map(db, file, script_id);
            let local = offset.saturating_sub(body_span.start);

            for (idx, (_, raw_val)) in data.imports.iter().enumerate() {
                if let Some(&(key_span, val_span)) = map_sm.import_spans.get(idx) {
                    if span_contains(val_span, local) {
                        return Some(HoverResult {
                            contents: format_importmap_target(db, file, raw_val),
                            span: val_span.offset_by(body_span.start),
                        });
                    }
                    if span_contains(key_span, local) {
                        return Some(HoverResult {
                            contents: format_importmap_target(db, file, raw_val),
                            span: key_span.offset_by(body_span.start),
                        });
                    }
                }
            }

            for (s_idx, (_, entries)) in data.scopes.iter().enumerate() {
                let Some((_, entry_spans)) = map_sm.scope_spans.get(s_idx) else {
                    continue;
                };
                for (e_idx, (_, raw_val)) in entries.iter().enumerate() {
                    if let Some(&(key_span, val_span)) = entry_spans.get(e_idx) {
                        if span_contains(val_span, local) {
                            return Some(HoverResult {
                                contents: format_importmap_target(db, file, raw_val),
                                span: val_span.offset_by(body_span.start),
                            });
                        }
                        if span_contains(key_span, local) {
                            return Some(HoverResult {
                                contents: format_importmap_target(db, file, raw_val),
                                span: key_span.offset_by(body_span.start),
                            });
                        }
                    }
                }
            }
            return None;
        }
    }
    None
}

fn format_importmap_target(db: &dyn Db, html_file: SourceFile, raw_val: &str) -> String {
    match resolve_html_script_src(db, html_file, raw_val) {
        ResolutionResult::LocalFile(path) => format!("Module: `{}`", path.display()),
        ResolutionResult::NodeBuiltin(name) => format!("Built-in Node.js module: `node:{name}`"),
        ResolutionResult::ExternalUrl(url) => format!("External URL: `{url}`"),
        ResolutionResult::Unresolved => format!("unresolved target `{raw_val}`"),
    }
}

pub(crate) fn goto_def_html_attr_or_importmap(
    db: &dyn Db,
    file: SourceFile,
    offset: u32,
) -> Option<Location> {
    let structure = html_structure(db, file);
    let html_sm = html_source_map(db, file);

    for script in &structure.scripts {
        let Some(spans) = html_sm.scripts.get(script.index as usize) else {
            continue;
        };
        if let (Some(src), Some(src_span)) = (&script.src, spans.src_value_span)
            && span_contains(src_span, offset)
        {
            return match resolve_html_script_src(db, file, src) {
                ResolutionResult::LocalFile(path) => Some(Location {
                    path,
                    span: TextSpan::new(0, 0),
                }),
                _ => None,
            };
        }
        if !script.in_template
            && script.is_inline
            && script.kind == ScriptKind::ImportMap
            && let Some(body_span) = spans.body_span
            && span_contains(body_span, offset)
        {
            let script_id = ScriptId(script.index);
            let data = html_importmap_data(db, file, script_id);
            let map_sm = html_importmap_source_map(db, file, script_id);
            let local = offset.saturating_sub(body_span.start);

            for (idx, (_, raw_val)) in data.imports.iter().enumerate() {
                if let Some(&(_, val_span)) = map_sm.import_spans.get(idx)
                    && span_contains(val_span, local)
                {
                    return match resolve_html_script_src(db, file, raw_val) {
                        ResolutionResult::LocalFile(path) => Some(Location {
                            path,
                            span: TextSpan::new(0, 0),
                        }),
                        _ => None,
                    };
                }
            }
            for (s_idx, (_, entries)) in data.scopes.iter().enumerate() {
                let Some((_, entry_spans)) = map_sm.scope_spans.get(s_idx) else {
                    continue;
                };
                for (e_idx, (_, raw_val)) in entries.iter().enumerate() {
                    if let Some(&(_, val_span)) = entry_spans.get(e_idx)
                        && span_contains(val_span, local)
                    {
                        return match resolve_html_script_src(db, file, raw_val) {
                            ResolutionResult::LocalFile(path) => Some(Location {
                                path,
                                span: TextSpan::new(0, 0),
                            }),
                            _ => None,
                        };
                    }
                }
            }
            return None;
        }
    }
    None
}

pub(crate) fn find_html_global_decl(
    db: &dyn Db,
    html_file: SourceFile,
    name: &str,
) -> Option<Location> {
    let structure = html_structure(db, html_file);
    let html_sm = html_source_map(db, html_file);

    for script in &structure.scripts {
        if script.in_template || script.kind != ScriptKind::Classic {
            continue;
        }
        if script.is_inline {
            let Some(body_span) = html_sm
                .scripts
                .get(script.index as usize)
                .and_then(|s| s.body_span)
            else {
                continue;
            };
            let unit = JsUnit::Embedded {
                host: html_file,
                script: ScriptId(script.index),
            };
            let hir = unit_hir(db, unit);
            let source_map = unit_source_map(db, unit);
            if let Some(decl) = hir.top_level_decls.iter().find(|d| d.name.as_ref() == name)
                && let Some(&span) = source_map.binding_spans.get(decl.binding.0 as usize)
            {
                return Some(Location {
                    path: html_file.path(db).to_path_buf(),
                    span: span.offset_by(body_span.start),
                });
            }
        } else if let Some(src) = &script.src
            && let ResolutionResult::LocalFile(path) = resolve_html_script_src(db, html_file, src)
            && let Some(ext_file) = db.file_for_path(&path)
        {
            let unit = JsUnit::Standalone(ext_file);
            let hir = unit_hir(db, unit);
            let source_map = unit_source_map(db, unit);
            if let Some(decl) = hir.top_level_decls.iter().find(|d| d.name.as_ref() == name)
                && let Some(&span) = source_map.binding_spans.get(decl.binding.0 as usize)
            {
                return Some(Location { path, span });
            }
        }
    }

    None
}

pub(crate) fn collect_html_classic_globals(
    db: &dyn Db,
    html_file: SourceFile,
    current_script: ScriptId,
) -> Vec<(Box<str>, Option<String>)> {
    let mut globals = Vec::new();
    let structure = html_structure(db, html_file);

    for script in &structure.scripts {
        if script.in_template || script.kind != ScriptKind::Classic {
            continue;
        }
        if script.index == current_script.0 {
            continue;
        }
        if script.is_inline {
            let hir = unit_hir(
                db,
                JsUnit::Embedded {
                    host: html_file,
                    script: ScriptId(script.index),
                },
            );
            for decl in &hir.top_level_decls {
                globals.push((decl.name.clone(), None));
            }
        } else if let Some(src) = &script.src
            && let ResolutionResult::LocalFile(path) = resolve_html_script_src(db, html_file, src)
            && let Some(ext) = db.file_for_path(&path)
        {
            let hir = unit_hir(db, JsUnit::Standalone(ext));
            for decl in &hir.top_level_decls {
                globals.push((decl.name.clone(), None));
            }
        }
    }

    globals
}

pub(crate) fn complete_html_script_src(
    db: &dyn Db,
    html_file: SourceFile,
    offset: u32,
) -> Option<Vec<CompletionItem>> {
    let structure = html_structure(db, html_file);
    let html_sm = html_source_map(db, html_file);
    let html_text = html_file.text(db);

    let mut matched_span = None;
    for script in &structure.scripts {
        if let Some(spans) = html_sm.scripts.get(script.index as usize)
            && let Some(src_span) = spans.src_value_span
            && span_contains(src_span, offset)
        {
            matched_span = Some(src_span);
            break;
        }
    }
    let src_span = matched_span?;
    let prefix_end = snap_char_boundary(html_text, (offset as usize).min(src_span.end as usize));
    let prefix_start = snap_char_boundary(html_text, (src_span.start as usize).min(prefix_end));
    let prefix = html_text.get(prefix_start..prefix_end).unwrap_or("");

    let base_dir = html_file.path(db).parent().unwrap_or_else(|| Path::new(""));
    let mut items = Vec::new();
    for candidate in db.all_files() {
        let path = candidate.path(db);
        let is_js = path
            .extension()
            .and_then(|e| e.to_str())
            .is_some_and(|e| matches!(e, "js" | "mjs" | "cjs"));
        if !is_js {
            continue;
        }
        let rel = relative_path(base_dir, path);
        let label = if rel.starts_with('.') || rel.starts_with('/') {
            rel
        } else {
            format!("./{rel}")
        };
        if !label.starts_with(prefix) && !rel_without_dot(&label).starts_with(prefix) {
            continue;
        }
        items.push(CompletionItem {
            label,
            detail: None,
            kind: CompletionKind::File,
            documentation: None,
        });
    }

    items.sort_by(|a, b| a.label.cmp(&b.label));
    items.dedup_by(|a, b| a.label == b.label);
    Some(items)
}

fn rel_without_dot(s: &str) -> &str {
    s.strip_prefix("./").unwrap_or(s)
}

fn relative_path(base: &Path, target: &Path) -> String {
    let base_comps: Vec<Component<'_>> = base.components().collect();
    let target_comps: Vec<Component<'_>> = target.components().collect();
    let mut common = 0usize;
    while common < base_comps.len()
        && common < target_comps.len()
        && base_comps[common] == target_comps[common]
    {
        common += 1;
    }
    let mut out = PathBuf::new();
    for _ in common..base_comps.len() {
        out.push("..");
    }
    for comp in &target_comps[common..] {
        out.push(comp.as_os_str());
    }
    out.to_string_lossy().replace('\\', "/")
}

pub(crate) fn collect_html_global_refs(
    db: &dyn Db,
    html_file: SourceFile,
    name: &str,
    out: &mut Vec<Location>,
) {
    let structure = html_structure(db, html_file);
    let html_sm = html_source_map(db, html_file);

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
            host: html_file,
            script: ScriptId(script.index),
        };
        let hir = unit_hir(db, unit);
        let source_map = unit_source_map(db, unit);

        if script.kind == ScriptKind::Classic
            && let Some(decl) = hir.top_level_decls.iter().find(|d| d.name.as_ref() == name)
        {
            collect_local_refs(
                html_file.path(db),
                &hir,
                &source_map,
                body_span.start,
                decl.binding,
                out,
            );
        }

        for (idx, ref_data) in hir.references.iter().enumerate() {
            if ref_data.resolved.is_none()
                && ref_data.name.as_ref() == name
                && let Some(&span) = source_map.reference_spans.get(idx)
            {
                out.push(Location {
                    path: html_file.path(db).to_path_buf(),
                    span: span.offset_by(body_span.start),
                });
            }
        }
    }
}
