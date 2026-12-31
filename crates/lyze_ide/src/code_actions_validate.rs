use std::collections::HashMap;
use std::sync::Arc;

use lyze_check::{Diagnostic, InferredUnit, Severity};
use lyze_db::{Db, Durability, FileKind, RootDatabase, SourceFile};
use lyze_hir::{Stmt, TextSpan};
use lyze_proof::{ProofMode, verify_unit_proof};
use lyze_syntax::{JsParseMode, parse_js_diagnostics};

use crate::{CheckOptions, CodeAction, CodeActionKind, TextEdit};

pub(crate) fn certify_code_action(
    db: &dyn Db,
    file: SourceFile,
    unit: Option<&InferredUnit>,
    before_diags: &[Diagnostic],
    options: CheckOptions,
    action: &CodeAction,
) -> bool {
    if action.edits.is_empty() {
        return true;
    }
    if !validate_syntax_slice(db, file, unit, action) {
        return false;
    }

    let full_text = file.text(db);
    let Some(after_full_text) = apply_edits_to_slice(full_text.as_ref(), 0, &action.edits) else {
        return false;
    };

    let target_path = file.path(db).to_path_buf();
    let kind = file.kind(db);

    let mut overlay = RootDatabase::new();
    if let Some(root) = db.workspace_root() {
        overlay.set_workspace_root(root);
    }
    let all = db.all_files();
    let copy_all = all.len() <= 4096;
    for other in all {
        let op = other.path(db).to_path_buf();
        if op == target_path {
            continue;
        }
        if !copy_all && op.components().any(|c| c.as_os_str() == "node_modules") {
            continue;
        }
        overlay.set_file(op, other.kind(db), other.text(db).clone(), Durability::LOW);
    }
    let overlay_file = overlay.set_file(
        target_path,
        kind,
        Arc::<str>::from(after_full_text),
        Durability::LOW,
    );

    let check_opts = CheckOptions {
        verify_invariants: false,
        ..options
    };
    let after_diags = lyze_check::check_file_with_options(&overlay, overlay_file, check_opts);

    if let Some(target_code) = action.diagnostic_code {
        let before_target = before_diags
            .iter()
            .filter(|d| d.code == target_code)
            .count();
        let after_target = after_diags.iter().filter(|d| d.code == target_code).count();
        if action.kind == CodeActionKind::QuickFix && after_target >= before_target {
            return false;
        }
    }

    if action.kind == CodeActionKind::QuickFix {
        let mut before_errs: HashMap<&'static str, usize> = HashMap::new();
        for d in before_diags {
            if d.severity == Severity::Error {
                *before_errs.entry(d.code).or_default() += 1;
            }
        }
        let mut after_errs: HashMap<&'static str, usize> = HashMap::new();
        for d in &after_diags {
            if d.severity == Severity::Error {
                *after_errs.entry(d.code).or_default() += 1;
            }
        }
        for (code, after_cnt) in after_errs {
            let before_cnt = before_errs.get(code).copied().unwrap_or(0);
            if after_cnt > before_cnt {
                return false;
            }
        }
    } else if action.kind == CodeActionKind::Refactor {
        let mut before_counts: HashMap<&'static str, usize> = HashMap::new();
        for d in before_diags {
            *before_counts.entry(d.code).or_default() += 1;
        }
        let mut after_counts: HashMap<&'static str, usize> = HashMap::new();
        for d in &after_diags {
            *after_counts.entry(d.code).or_default() += 1;
        }
        for (code, after_cnt) in after_counts {
            let before_cnt = before_counts.get(code).copied().unwrap_or(0);
            if after_cnt > before_cnt {
                return false;
            }
        }
        if kind != FileKind::Html {
            let mode = options.analysis_mode();
            let before_ctx = lyze_check::host_context_for_file(db, file);
            let after_ctx = lyze_check::host_context_for_file(&overlay, overlay_file);
            let before_sum = lyze_check::module_summary_with_mode(db, file, before_ctx, mode);
            let after_sum =
                lyze_check::module_summary_with_mode(&overlay, overlay_file, after_ctx, mode);
            let before_names: Vec<&str> = before_sum
                .exports
                .iter()
                .map(|(name, _)| name.as_ref())
                .collect();
            let after_names: Vec<&str> = after_sum
                .exports
                .iter()
                .map(|(name, _)| name.as_ref())
                .collect();
            if before_names != after_names {
                return false;
            }
        }
    }

    let proof_mode = if options.certified {
        ProofMode::Certified
    } else if options.strict {
        ProofMode::Strict
    } else {
        ProofMode::Standard
    };
    let proof_opts = CheckOptions {
        verify_invariants: true,
        ..options
    };
    let after_units = lyze_check::infer_file_units(&overlay, overlay_file, proof_opts);
    for u in &after_units {
        if u.inference.proof_cert.is_some()
            && !verify_unit_proof(&u.hir, &u.inference, proof_mode).is_empty()
        {
            return false;
        }
    }

    true
}

fn validate_syntax_slice(
    db: &dyn Db,
    file: SourceFile,
    unit: Option<&InferredUnit>,
    action: &CodeAction,
) -> bool {
    let full_text = file.text(db);
    let (base_offset, slice_text, mode) = match file.kind(db) {
        FileKind::Html => {
            let Some(u) = unit else {
                return true;
            };
            let start = u.base_offset as usize;
            if start >= full_text.len() || !full_text.is_char_boundary(start) {
                return false;
            }
            let body_end = full_text[start..]
                .find("</script")
                .map(|i| start + i)
                .unwrap_or(full_text.len());
            if !full_text.is_char_boundary(body_end) {
                return false;
            }
            let mode = if u.hir.is_module {
                JsParseMode::Module
            } else {
                JsParseMode::Script
            };
            (start, &full_text[start..body_end], mode)
        }
        FileKind::Jsx => (0, full_text.as_ref(), JsParseMode::JsxModule),
        FileKind::Js => {
            let mode = match unit {
                Some(u) if u.hir.is_module => JsParseMode::Module,
                Some(_) => JsParseMode::Script,
                None => JsParseMode::Unambiguous,
            };
            (0, full_text.as_ref(), mode)
        }
        FileKind::Dts => return false,
    };

    let before_errs = parse_js_diagnostics(slice_text, mode).len();
    let Some(after_text) = apply_edits_to_slice(slice_text, base_offset, &action.edits) else {
        return false;
    };
    let after_errs = parse_js_diagnostics(&after_text, mode).len();
    after_errs <= before_errs
}

fn apply_edits_to_slice(slice: &str, base_offset: usize, edits: &[TextEdit]) -> Option<String> {
    let mut sorted: Vec<&TextEdit> = edits.iter().collect();
    sorted.sort_by(|a, b| {
        b.span
            .start
            .cmp(&a.span.start)
            .then_with(|| b.span.end.cmp(&a.span.end))
    });
    let mut out = slice.to_string();
    for edit in sorted {
        let rel_start = (edit.span.start as usize).checked_sub(base_offset)?;
        let rel_end = (edit.span.end as usize).checked_sub(base_offset)?;
        if rel_start > rel_end
            || rel_end > out.len()
            || !out.is_char_boundary(rel_start)
            || !out.is_char_boundary(rel_end)
        {
            return None;
        }
        out.replace_range(rel_start..rel_end, &edit.new_text);
    }
    Some(out)
}

pub(crate) fn fix_wrap_try_catch_hir(
    text: &str,
    unit: Option<&InferredUnit>,
    diag_span: TextSpan,
) -> Option<TextEdit> {
    if let Some(u) = unit
        && let Some((stmt_idx, stmt_span)) = find_enclosing_stmt(u, diag_span)
    {
        let host_span = stmt_span.offset_by(u.base_offset);
        let stmt = &u.hir.stmts[stmt_idx];
        match stmt {
            Stmt::ExportNamed {
                decl: Some(_),
                source: None,
                ..
            } => {
                return wrap_export_decl_stmt(text, host_span);
            }
            Stmt::ExportNamed { .. } | Stmt::ExportDefault { .. } => {
                return None;
            }
            Stmt::VarDecl { .. } | Stmt::Expr(_) => {
                return wrap_stmt_span(text, host_span);
            }
            _ => {}
        }
    }
    wrap_single_line_try_catch(text, diag_span)
}

fn find_enclosing_stmt(unit: &InferredUnit, diag_span: TextSpan) -> Option<(usize, TextSpan)> {
    let local_start = diag_span.start.saturating_sub(unit.base_offset);
    let local_end = diag_span.end.saturating_sub(unit.base_offset);
    let mut best: Option<(u32, usize, TextSpan)> = None;
    for (idx, stmt) in unit.hir.stmts.iter().enumerate() {
        if matches!(
            stmt,
            Stmt::Block(_) | Stmt::FunctionDecl(_) | Stmt::ClassDecl(_)
        ) {
            continue;
        }
        let Some(&span) = unit.source_map.stmt_spans.get(idx) else {
            continue;
        };
        if span.start <= local_start && local_end <= span.end {
            let len = span.end.saturating_sub(span.start);
            if best.is_none_or(|(b, _, _)| len < b) {
                best = Some((len, idx, span));
            }
        }
    }
    best.map(|(_, idx, span)| (idx, span))
}

fn line_bounds_for_span(text: &str, span: TextSpan) -> (usize, usize) {
    let bytes = text.as_bytes();
    let start = (span.start as usize).min(bytes.len());
    let end = (span.end as usize).min(bytes.len());
    let mut line_start = start;
    while line_start > 0 && bytes[line_start - 1] != b'\n' {
        line_start -= 1;
    }
    let mut line_end = end;
    while line_end < bytes.len() && bytes[line_end] != b'\n' && bytes[line_end] != b'\r' {
        line_end += 1;
    }
    (line_start, line_end)
}

fn wrap_export_decl_stmt(text: &str, host_span: TextSpan) -> Option<TextEdit> {
    let (line_start, line_end) = line_bounds_for_span(text, host_span);
    let raw_block = &text[line_start..line_end];
    let indent_len = raw_block.len() - raw_block.trim_start().len();
    let indent = &raw_block[..indent_len];
    let trimmed = raw_block.trim();
    let after_export = trimmed.strip_prefix("export")?.trim_start();
    let (ident, rhs) = split_simple_decl_init(after_export)?;
    let body = indent_multiline(&format!("{ident} = {rhs}"), &format!("{indent}  "));
    let new_text = format!(
        "{indent}let {ident};\n{indent}try {{\n{body}\n{indent}}} catch (_err) {{}}\n{indent}export {{ {ident} }};"
    );
    Some(TextEdit {
        span: TextSpan::new(line_start as u32, line_end as u32),
        new_text,
    })
}

fn wrap_stmt_span(text: &str, host_span: TextSpan) -> Option<TextEdit> {
    let (line_start, line_end) = line_bounds_for_span(text, host_span);
    let hs = host_span.start as usize;
    let he = host_span.end as usize;
    if hs > he || he > text.len() || !text.is_char_boundary(hs) || !text.is_char_boundary(he) {
        return None;
    }
    let has_sibling_before = hs >= line_start && !text[line_start..hs].trim().is_empty();
    let has_sibling_after = he <= line_end && !text[he..line_end].trim().is_empty();

    if has_sibling_before && text[line_start..hs].trim() == "export" {
        return wrap_export_decl_stmt(text, host_span);
    }

    if has_sibling_before || has_sibling_after {
        let stmt_text = text[hs..he].trim();
        if stmt_text.is_empty() {
            return None;
        }
        let new_text = if let Some((ident, rhs)) = split_simple_decl_init(stmt_text) {
            format!("let {ident}; try {{ {ident} = {rhs} }} catch (_err) {{}}")
        } else {
            format!("try {{ {stmt_text} }} catch (_err) {{}}")
        };
        return Some(TextEdit {
            span: TextSpan::new(hs as u32, he as u32),
            new_text,
        });
    }

    let raw_block = &text[line_start..line_end];
    let trimmed = raw_block.trim();
    if trimmed.is_empty() {
        return None;
    }
    if trimmed.starts_with("export ") || trimmed.starts_with("export{") {
        return wrap_export_decl_stmt(text, host_span);
    }
    let indent_len = raw_block.len() - raw_block.trim_start().len();
    let indent = &raw_block[..indent_len];
    let new_text = if let Some((ident, rhs)) = split_simple_decl_init(trimmed) {
        let body = indent_multiline(&format!("{ident} = {rhs}"), &format!("{indent}  "));
        format!("{indent}let {ident};\n{indent}try {{\n{body}\n{indent}}} catch (_err) {{}}")
    } else {
        let body = indent_multiline(trimmed, &format!("{indent}  "));
        format!("{indent}try {{\n{body}\n{indent}}} catch (_err) {{}}")
    };
    Some(TextEdit {
        span: TextSpan::new(line_start as u32, line_end as u32),
        new_text,
    })
}

fn wrap_single_line_try_catch(text: &str, span: TextSpan) -> Option<TextEdit> {
    let (line_start, line_end) = line_bounds_for_span(text, span);
    let line = &text[line_start..line_end];
    if line.contains('\n') || line.contains('\r') {
        return None;
    }
    let trimmed = line.trim();
    if trimmed.is_empty() {
        return None;
    }
    if trimmed.starts_with("export ") || trimmed.starts_with("export{") {
        return wrap_export_decl_stmt(text, span);
    }
    let indent_len = line.len() - line.trim_start().len();
    let indent = &line[..indent_len];
    let new_text = if let Some((ident, rhs)) = split_simple_decl_init(trimmed) {
        format!(
            "{indent}let {ident};\n{indent}try {{\n{indent}  {ident} = {rhs}\n{indent}}} catch (_err) {{}}"
        )
    } else {
        format!("{indent}try {{\n{indent}  {trimmed}\n{indent}}} catch (_err) {{}}")
    };
    Some(TextEdit {
        span: TextSpan::new(line_start as u32, line_end as u32),
        new_text,
    })
}

fn indent_multiline(text: &str, indent: &str) -> String {
    let mut lines: Vec<String> = Vec::new();
    let mut base_indent: Option<usize> = None;
    for (idx, line) in text.lines().enumerate() {
        if idx > 0 && !line.trim().is_empty() {
            let lead = line.len() - line.trim_start().len();
            base_indent = Some(base_indent.map_or(lead, |b| b.min(lead)));
        }
    }
    let strip = base_indent.unwrap_or(0);
    for (idx, line) in text.lines().enumerate() {
        if idx == 0 {
            lines.push(format!("{indent}{}", line.trim_start()));
        } else if line.trim().is_empty() {
            lines.push(String::new());
        } else {
            let drop = strip.min(line.len() - line.trim_start().len());
            lines.push(format!("{indent}{}", &line[drop..]));
        }
    }
    lines.join("\n")
}

fn split_simple_decl_init(trimmed: &str) -> Option<(&str, &str)> {
    let rest = trimmed
        .strip_prefix("const ")
        .or_else(|| trimmed.strip_prefix("let "))?;
    let rest = rest.trim_start();
    let mut chars = rest.char_indices();
    let (_, first) = chars.next()?;
    if !(first.is_ascii_alphabetic() || first == '_' || first == '$') {
        return None;
    }
    let mut ident_end = first.len_utf8();
    for (idx, ch) in chars {
        if ch.is_ascii_alphanumeric() || ch == '_' || ch == '$' {
            ident_end = idx + ch.len_utf8();
        } else {
            break;
        }
    }
    let ident = &rest[..ident_end];
    let after_ident = rest[ident_end..].trim_start();
    let after_eq = after_ident.strip_prefix('=')?;
    if after_eq.starts_with('=') || after_eq.starts_with('>') {
        return None;
    }
    let rhs = after_eq.trim_start();
    if rhs.is_empty() {
        return None;
    }
    Some((ident, rhs))
}
