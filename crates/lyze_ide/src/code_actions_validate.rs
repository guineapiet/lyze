use lyze_check::InferredUnit;
use lyze_db::{Db, FileKind, SourceFile};
use lyze_hir::{Stmt, TextSpan};
use lyze_syntax::{JsParseMode, parse_js_diagnostics};

use crate::{CodeAction, TextEdit};

pub(crate) fn validate_code_action_syntax(
    db: &dyn Db,
    file: SourceFile,
    unit: Option<&InferredUnit>,
    action: &CodeAction,
) -> bool {
    if action.edits.is_empty() {
        return true;
    }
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
