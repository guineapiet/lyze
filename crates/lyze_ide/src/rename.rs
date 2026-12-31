use std::collections::{BTreeMap, HashSet};
use std::path::{Path, PathBuf};

use lyze_db::{Db, FileKind, JsUnit, ScriptId, SourceFile};
use lyze_hir::{
    BindingId, BindingKind, HirSourceMap, HirUnit, Pattern, ScriptKind, Stmt, TextSpan,
    html_script_body, html_source_map, html_structure, unit_hir, unit_source_map,
};
use lyze_resolve::{ResolutionResult, ResolveMode, resolve_specifier};

use crate::TextEdit;
use crate::html_ide::find_html_js_script_at;
use crate::util::{SymbolTarget, span_contains, span_len, target_at_offset};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PrepareRenameResult {
    pub range: TextSpan,
    pub placeholder: String,
}

const RESERVED_KEYWORDS: &[&str] = &[
    "await",
    "break",
    "case",
    "catch",
    "class",
    "const",
    "continue",
    "debugger",
    "default",
    "delete",
    "do",
    "else",
    "enum",
    "export",
    "extends",
    "false",
    "finally",
    "for",
    "function",
    "if",
    "implements",
    "import",
    "in",
    "instanceof",
    "interface",
    "let",
    "new",
    "null",
    "package",
    "private",
    "protected",
    "public",
    "return",
    "static",
    "super",
    "switch",
    "this",
    "throw",
    "true",
    "try",
    "typeof",
    "var",
    "void",
    "while",
    "with",
    "yield",
];

pub(crate) fn is_valid_js_identifier(name: &str) -> bool {
    let mut chars = name.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    if !is_id_start(first) {
        return false;
    }
    if !chars.all(is_id_continue) {
        return false;
    }
    !RESERVED_KEYWORDS.contains(&name)
}

fn is_id_start(ch: char) -> bool {
    ch == '$' || ch == '_' || ch.is_alphabetic()
}

fn is_id_continue(ch: char) -> bool {
    ch == '$' || ch == '_' || ch.is_alphanumeric()
}

fn is_node_modules_or_dts(db: &dyn Db, file: SourceFile) -> bool {
    file.kind(db) == FileKind::Dts
        || file
            .path(db)
            .components()
            .any(|c| c.as_os_str() == "node_modules")
}

struct RenameOrigin {
    base_offset: u32,
    hir: std::sync::Arc<HirUnit>,
    source_map: std::sync::Arc<HirSourceMap>,
    local_offset: u32,
    is_html: bool,
    script_id: Option<ScriptId>,
}

fn resolve_origin(db: &dyn Db, file: SourceFile, offset: u32) -> Option<RenameOrigin> {
    if is_node_modules_or_dts(db, file) {
        return None;
    }
    if file.kind(db) == FileKind::Html {
        let (script_id, body_span) = find_html_js_script_at(db, file, offset)?;
        let unit = JsUnit::Embedded {
            host: file,
            script: script_id,
        };
        Some(RenameOrigin {
            base_offset: body_span.start,
            hir: unit_hir(db, unit),
            source_map: unit_source_map(db, unit),
            local_offset: offset.saturating_sub(body_span.start),
            is_html: true,
            script_id: Some(script_id),
        })
    } else {
        let unit = JsUnit::Standalone(file);
        Some(RenameOrigin {
            base_offset: 0,
            hir: unit_hir(db, unit),
            source_map: unit_source_map(db, unit),
            local_offset: offset,
            is_html: false,
            script_id: None,
        })
    }
}

fn unit_raw_text(db: &dyn Db, file: SourceFile, script_id: Option<ScriptId>) -> Option<&str> {
    match script_id {
        Some(sid) => html_script_body(db, file, sid).as_deref(),
        None => Some(file.text(db)),
    }
}

fn ident_span_at_local_offset(
    hir: &HirUnit,
    source_map: &HirSourceMap,
    local_offset: u32,
) -> Option<(TextSpan, String)> {
    let mut best: Option<(u32, TextSpan, String)> = None;
    for (idx, &span) in source_map.binding_spans.iter().enumerate() {
        if !span_contains(span, local_offset) {
            continue;
        }
        let len = span_len(span);
        if best.as_ref().is_none_or(|(b, _, _)| len < *b)
            && let Some(binding) = hir.bindings.get(idx)
        {
            best = Some((len, span, binding.name.to_string()));
        }
    }
    for (idx, &span) in source_map.reference_spans.iter().enumerate() {
        if !span_contains(span, local_offset) {
            continue;
        }
        let len = span_len(span);
        if best.as_ref().is_none_or(|(b, _, _)| len < *b)
            && let Some(r) = hir.references.get(idx)
        {
            best = Some((len, span, r.name.to_string()));
        }
    }
    best.map(|(_, span, name)| (span, name))
}

fn has_html_global_decl(db: &dyn Db, html_file: SourceFile, name: &str) -> bool {
    let structure = html_structure(db, html_file);
    for script in &structure.scripts {
        if script.in_template || !script.is_inline || script.kind != ScriptKind::Classic {
            continue;
        }
        let unit = JsUnit::Embedded {
            host: html_file,
            script: ScriptId(script.index),
        };
        let hir = unit_hir(db, unit);
        if hir.top_level_decls.iter().any(|d| d.name.as_ref() == name) {
            return true;
        }
    }
    false
}

fn is_import_from_external(db: &dyn Db, file: SourceFile, hir: &HirUnit, bid: BindingId) -> bool {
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

pub(crate) fn prepare_rename(
    db: &dyn Db,
    file: SourceFile,
    offset: u32,
) -> Option<PrepareRenameResult> {
    let origin = resolve_origin(db, file, offset)?;
    let target = target_at_offset(&origin.hir, &origin.source_map, origin.local_offset)?;
    match target {
        SymbolTarget::Binding(bid) => {
            if is_import_from_external(db, file, &origin.hir, bid) {
                return None;
            }
            let (span, name) =
                ident_span_at_local_offset(&origin.hir, &origin.source_map, origin.local_offset)?;
            Some(PrepareRenameResult {
                range: span.offset_by(origin.base_offset),
                placeholder: name,
            })
        }
        SymbolTarget::Unresolved(name) => {
            if origin.is_html && has_html_global_decl(db, file, &name) {
                let (span, placeholder) = ident_span_at_local_offset(
                    &origin.hir,
                    &origin.source_map,
                    origin.local_offset,
                )?;
                Some(PrepareRenameResult {
                    range: span.offset_by(origin.base_offset),
                    placeholder,
                })
            } else {
                None
            }
        }
    }
}

pub(crate) fn rename(
    db: &dyn Db,
    file: SourceFile,
    offset: u32,
    new_name: &str,
) -> Option<BTreeMap<PathBuf, Vec<TextEdit>>> {
    if !is_valid_js_identifier(new_name) {
        return None;
    }
    let origin = resolve_origin(db, file, offset)?;
    let target = target_at_offset(&origin.hir, &origin.source_map, origin.local_offset)?;
    let mut edits: BTreeMap<PathBuf, Vec<TextEdit>> = BTreeMap::new();

    match target {
        SymbolTarget::Binding(bid) => {
            if is_import_from_external(db, file, &origin.hir, bid) {
                return None;
            }
            let binding = origin.hir.bindings.get(bid.0 as usize)?;
            let old_name = binding.name.as_ref();
            let raw_text = unit_raw_text(db, file, origin.script_id).unwrap_or("");
            let is_top_classic = origin.is_html
                && !origin.hir.is_module
                && origin
                    .hir
                    .top_level_decls
                    .iter()
                    .any(|d| d.binding == bid && d.name.as_ref() == old_name);

            if is_top_classic {
                collect_html_global_edits(db, file, old_name, new_name, &mut edits);
            } else {
                collect_binding_edits(
                    file.path(db),
                    &origin.hir,
                    &origin.source_map,
                    raw_text,
                    origin.base_offset,
                    bid,
                    old_name,
                    new_name,
                    &mut edits,
                );
                if !origin.is_html && binding.exported {
                    collect_cross_file_export_edits(db, file, old_name, new_name, &mut edits);
                }
            }
        }
        SymbolTarget::Unresolved(name) => {
            if !origin.is_html || !has_html_global_decl(db, file, &name) {
                return None;
            }
            collect_html_global_edits(db, file, &name, new_name, &mut edits);
        }
    }

    if edits.is_empty() {
        return None;
    }

    for file_edits in edits.values_mut() {
        dedup_and_sort_edits(file_edits);
    }

    Some(edits)
}

fn dedup_and_sort_edits(edits: &mut Vec<TextEdit>) {
    edits.sort_by(|a, b| {
        (a.span.start, a.span.end, a.new_text.as_str()).cmp(&(
            b.span.start,
            b.span.end,
            b.new_text.as_str(),
        ))
    });
    edits.dedup();
    let mut out: Vec<TextEdit> = Vec::with_capacity(edits.len());
    for edit in edits.drain(..) {
        if let Some(prev) = out.last()
            && edit.span.start < prev.span.end
        {
            continue;
        }
        out.push(edit);
    }
    *edits = out;
}

fn collect_html_global_edits(
    db: &dyn Db,
    html_file: SourceFile,
    old_name: &str,
    new_name: &str,
    edits: &mut BTreeMap<PathBuf, Vec<TextEdit>>,
) {
    let html_path = html_file.path(db).to_path_buf();
    let structure = html_structure(db, html_file);
    let html_sm = html_source_map(db, html_file);
    for script in &structure.scripts {
        if script.in_template || !script.is_inline || script.kind != ScriptKind::Classic {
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
            host: html_file,
            script: sid,
        };
        let hir = unit_hir(db, unit);
        let source_map = unit_source_map(db, unit);
        let raw_text = html_script_body(db, html_file, sid)
            .as_deref()
            .unwrap_or("");
        for decl in &hir.top_level_decls {
            if decl.name.as_ref() == old_name {
                collect_binding_edits(
                    &html_path,
                    &hir,
                    &source_map,
                    raw_text,
                    body_span.start,
                    decl.binding,
                    old_name,
                    new_name,
                    edits,
                );
            }
        }
        for (idx, r) in hir.references.iter().enumerate() {
            if r.resolved.is_none()
                && r.name.as_ref() == old_name
                && let Some(&span) = source_map.reference_spans.get(idx)
            {
                let replacement =
                    format_ref_replacement(&hir, &source_map, raw_text, span, old_name, new_name);
                edits.entry(html_path.clone()).or_default().push(TextEdit {
                    span: span.offset_by(body_span.start),
                    new_text: replacement,
                });
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn collect_binding_edits(
    file_path: &Path,
    hir: &HirUnit,
    source_map: &HirSourceMap,
    raw_text: &str,
    base_offset: u32,
    bid: BindingId,
    old_name: &str,
    new_name: &str,
    edits: &mut BTreeMap<PathBuf, Vec<TextEdit>>,
) {
    let shorthand_bindings = collect_shorthand_object_bindings(hir, old_name);
    if let Some(&span) = source_map.binding_spans.get(bid.0 as usize) {
        let replacement = if shorthand_bindings.contains(&bid)
            && is_shorthand_binding_in_source(raw_text, span)
        {
            format!("{old_name}: {new_name}")
        } else {
            new_name.to_string()
        };
        edits
            .entry(file_path.to_path_buf())
            .or_default()
            .push(TextEdit {
                span: span.offset_by(base_offset),
                new_text: replacement,
            });
    }
    for (idx, r) in hir.references.iter().enumerate() {
        if r.resolved == Some(bid)
            && let Some(&span) = source_map.reference_spans.get(idx)
        {
            let replacement =
                format_ref_replacement(hir, source_map, raw_text, span, old_name, new_name);
            edits
                .entry(file_path.to_path_buf())
                .or_default()
                .push(TextEdit {
                    span: span.offset_by(base_offset),
                    new_text: replacement,
                });
        }
    }
}

fn collect_shorthand_in_pattern(pat: &Pattern, old_name: &str, out: &mut HashSet<BindingId>) {
    match pat {
        Pattern::Object { props, .. } => {
            for (key, inner, _) in props {
                if key.as_ref() == old_name
                    && let Pattern::Ident(bid) = inner
                {
                    out.insert(*bid);
                }
                collect_shorthand_in_pattern(inner, old_name, out);
            }
        }
        Pattern::Array { elements, .. } => {
            for (elem, _) in elements {
                if let Some(p) = elem {
                    collect_shorthand_in_pattern(p, old_name, out);
                }
            }
        }
        Pattern::Ident(_) | Pattern::Other => {}
    }
}

fn collect_shorthand_object_bindings(hir: &HirUnit, old_name: &str) -> HashSet<BindingId> {
    let mut set = HashSet::new();
    for stmt in &hir.stmts {
        match stmt {
            Stmt::VarDecl { declarators, .. } => {
                for decl in declarators {
                    collect_shorthand_in_pattern(&decl.pattern, old_name, &mut set);
                }
            }
            Stmt::FunctionDecl(f) => {
                for p in &f.params {
                    if let Some(pat) = &p.pattern {
                        collect_shorthand_in_pattern(pat, old_name, &mut set);
                    }
                }
            }
            Stmt::ClassDecl(c) => {
                for m in &c.methods {
                    for p in &m.func.params {
                        if let Some(pat) = &p.pattern {
                            collect_shorthand_in_pattern(pat, old_name, &mut set);
                        }
                    }
                }
            }
            _ => {}
        }
    }
    for expr in &hir.exprs {
        if let lyze_hir::Expr::Function(f) = expr {
            for p in &f.params {
                if let Some(pat) = &p.pattern {
                    collect_shorthand_in_pattern(pat, old_name, &mut set);
                }
            }
        }
    }
    set
}

fn is_shorthand_binding_in_source(raw_text: &str, span: TextSpan) -> bool {
    let Some(prev) = prev_non_ws_byte(raw_text, span.start as usize) else {
        return false;
    };
    if !matches!(prev, b'{' | b',') {
        return false;
    }
    let Some(next) = next_non_ws_byte(raw_text, span.end as usize) else {
        return false;
    };
    matches!(next, b',' | b'}' | b'=')
}

fn format_ref_replacement(
    hir: &HirUnit,
    source_map: &HirSourceMap,
    raw_text: &str,
    span: TextSpan,
    old_name: &str,
    new_name: &str,
) -> String {
    if is_inside_import_or_export_stmt(hir, source_map, span) {
        return new_name.to_string();
    }
    let start = span.start as usize;
    let end = span.end as usize;
    if is_preceded_by_spread(raw_text, start) {
        return new_name.to_string();
    }
    let Some(prev) = prev_non_ws_byte(raw_text, start) else {
        return new_name.to_string();
    };
    if !matches!(prev, b'{' | b',') {
        return new_name.to_string();
    }
    let Some(next) = next_non_ws_byte(raw_text, end) else {
        return new_name.to_string();
    };
    if matches!(next, b',' | b'}') {
        format!("{old_name}: {new_name}")
    } else {
        new_name.to_string()
    }
}

fn is_inside_import_or_export_stmt(
    hir: &HirUnit,
    source_map: &HirSourceMap,
    span: TextSpan,
) -> bool {
    for &stmt_id in &hir.root_stmts {
        if matches!(
            hir.stmts.get(stmt_id.0 as usize),
            Some(Stmt::ImportDecl { .. } | Stmt::ExportNamed { .. })
        ) && let Some(&stmt_span) = source_map.stmt_spans.get(stmt_id.0 as usize)
            && span.start >= stmt_span.start
            && span.end <= stmt_span.end
        {
            return true;
        }
    }
    false
}

fn is_preceded_by_spread(raw_text: &str, pos: usize) -> bool {
    let bytes = raw_text.as_bytes();
    let mut i = pos.min(bytes.len());
    while i > 0 && bytes[i - 1].is_ascii_whitespace() {
        i -= 1;
    }
    i >= 3 && &bytes[i - 3..i] == b"..."
}

fn prev_non_ws_byte(raw_text: &str, pos: usize) -> Option<u8> {
    let bytes = raw_text.as_bytes();
    let mut i = pos.min(bytes.len());
    while i > 0 {
        i -= 1;
        if !bytes[i].is_ascii_whitespace() {
            return Some(bytes[i]);
        }
    }
    None
}

fn next_non_ws_byte(raw_text: &str, pos: usize) -> Option<u8> {
    let bytes = raw_text.as_bytes();
    let mut i = pos.min(bytes.len());
    while i < bytes.len() {
        if !bytes[i].is_ascii_whitespace() {
            return Some(bytes[i]);
        }
        i += 1;
    }
    None
}

fn collect_cross_file_export_edits(
    db: &dyn Db,
    target_file: SourceFile,
    old_name: &str,
    new_name: &str,
    edits: &mut BTreeMap<PathBuf, Vec<TextEdit>>,
) {
    let target_path = lyze_db::normalize_path(target_file.path(db));
    for other in db.all_files() {
        if other == target_file || is_node_modules_or_dts(db, other) {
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
                    edits,
                );
            }
        }
    }
}

fn find_imported_spec_span(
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
