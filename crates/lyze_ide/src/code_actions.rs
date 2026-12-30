use lyze_check::{Diagnostic, InferredUnit};
use lyze_db::{Db, FileKind, SourceFile};
use lyze_hir::{ClassData, FunctionData, Stmt, TextSpan};
use lyze_types::{FnSig, Ty, TypeId, TypeStore};

use crate::html_ide::find_html_js_script_at;
use crate::util::{fn_domain_throw_names, fn_reject_names, format_fn_sig_param_ty, is_ident_byte};
use crate::{CheckOptions, CodeAction, CodeActionKind, TextEdit};

pub(crate) fn code_actions(
    db: &dyn Db,
    file: SourceFile,
    range: TextSpan,
    options: CheckOptions,
) -> Vec<CodeAction> {
    let base_offset = match file.kind(db) {
        FileKind::Html => {
            let Some((_, body_span)) = find_html_js_script_at(db, file, range.start) else {
                return Vec::new();
            };
            body_span.start
        }
        FileKind::Dts => return Vec::new(),
        FileKind::Js | FileKind::Jsx => 0,
    };

    let text = file.text(db);
    let diags = lyze_check::check_file_with_options(db, file, options);
    let units = lyze_check::infer_file_units(db, file, options);
    let unit = units.iter().find(|u| u.base_offset == base_offset);

    let mut actions = Vec::new();
    for diag in &diags {
        if !spans_overlap(diag.span, range) {
            continue;
        }
        collect_diag_actions(text, unit, diag, &mut actions);
    }

    if let Some(u) = unit {
        collect_jsdoc_refactors(text, u, range, &mut actions);
    }

    actions
}

fn spans_overlap(a: TextSpan, b: TextSpan) -> bool {
    a.start <= b.end && b.start <= a.end
}

fn collect_diag_actions(
    text: &str,
    unit: Option<&InferredUnit>,
    diag: &Diagnostic,
    out: &mut Vec<CodeAction>,
) {
    match diag.code {
        "nullable-access" => {
            if let Some(edit) = fix_nullable_access(text, diag.span) {
                out.push(CodeAction {
                    title: "Use optional chaining `?.`".to_string(),
                    kind: CodeActionKind::QuickFix,
                    edits: vec![edit],
                    is_preferred: true,
                    diagnostic_code: Some(diag.code),
                });
            }
        }
        "floating-promise" => {
            let can_await = unit.is_some_and(|u| can_use_await_at(u, diag.span.start));
            if can_await {
                out.push(CodeAction {
                    title: "Await promise (`await`)".to_string(),
                    kind: CodeActionKind::QuickFix,
                    edits: vec![TextEdit {
                        span: TextSpan::new(diag.span.start, diag.span.start),
                        new_text: "await ".to_string(),
                    }],
                    is_preferred: true,
                    diagnostic_code: Some(diag.code),
                });
            }
            out.push(CodeAction {
                title: "Ignore promise explicitly (`void`)".to_string(),
                kind: CodeActionKind::QuickFix,
                edits: vec![TextEdit {
                    span: TextSpan::new(diag.span.start, diag.span.start),
                    new_text: "void ".to_string(),
                }],
                is_preferred: !can_await,
                diagnostic_code: Some(diag.code),
            });
        }
        "unused-binding" => {
            if let Some(slice) = slice_span(text, diag.span)
                && !slice.is_empty()
                && !slice.starts_with('_')
            {
                out.push(CodeAction {
                    title: "Prefix unused binding with `_`".to_string(),
                    kind: CodeActionKind::QuickFix,
                    edits: vec![TextEdit {
                        span: TextSpan::new(diag.span.start, diag.span.start),
                        new_text: "_".to_string(),
                    }],
                    is_preferred: true,
                    diagnostic_code: Some(diag.code),
                });
            }
        }
        "unbound-method" => {
            if let Some(edit) = fix_unbound_method(text, diag.span) {
                out.push(CodeAction {
                    title: "Bind method to receiver (`.bind(...)`)".to_string(),
                    kind: CodeActionKind::QuickFix,
                    edits: vec![edit],
                    is_preferred: true,
                    diagnostic_code: Some(diag.code),
                });
            }
        }
        "may-throw" => {
            if let Some(edit) = fix_wrap_try_catch(text, diag.span) {
                out.push(CodeAction {
                    title: "Wrap statement in `try { ... } catch`".to_string(),
                    kind: CodeActionKind::QuickFix,
                    edits: vec![edit],
                    is_preferred: false,
                    diagnostic_code: Some(diag.code),
                });
            }
        }
        "property-not-found" => {
            if let Some(suggestion) = extract_did_you_mean(diag.help.as_deref())
                && let Some(edit) = fix_property_typo(text, diag.span, &suggestion)
            {
                out.push(CodeAction {
                    title: format!("Replace with `{suggestion}`"),
                    kind: CodeActionKind::QuickFix,
                    edits: vec![edit],
                    is_preferred: true,
                    diagnostic_code: Some(diag.code),
                });
            }
        }
        _ => {}
    }
}

fn slice_span(text: &str, span: TextSpan) -> Option<&str> {
    let s = span.start as usize;
    let e = span.end as usize;
    if s <= e && e <= text.len() && text.is_char_boundary(s) && text.is_char_boundary(e) {
        Some(&text[s..e])
    } else {
        None
    }
}

fn fix_nullable_access(text: &str, span: TextSpan) -> Option<TextEdit> {
    let bytes = text.as_bytes();
    let end = (span.end as usize).min(bytes.len());
    let mut pos = end;
    while pos < bytes.len() && bytes[pos].is_ascii_whitespace() {
        pos += 1;
    }
    if pos < bytes.len() {
        if bytes[pos] == b'.' && bytes.get(pos + 1) != Some(&b'.') {
            if pos > 0 && bytes[pos - 1] == b'?' {
                return None;
            }
            return Some(TextEdit {
                span: TextSpan::new(pos as u32, (pos + 1) as u32),
                new_text: "?.".to_string(),
            });
        }
        if bytes[pos] == b'[' {
            if pos > 1 && bytes[pos - 2] == b'?' && bytes[pos - 1] == b'.' {
                return None;
            }
            return Some(TextEdit {
                span: TextSpan::new(pos as u32, pos as u32),
                new_text: "?.".to_string(),
            });
        }
    }

    let start = (span.start as usize).min(end);
    let mut scan = end;
    while scan > start {
        scan -= 1;
        if bytes[scan] == b'.' && (scan == 0 || bytes[scan - 1] != b'?') {
            return Some(TextEdit {
                span: TextSpan::new(scan as u32, (scan + 1) as u32),
                new_text: "?.".to_string(),
            });
        }
        if bytes[scan] == b'[' {
            if scan >= 2 && bytes[scan - 2] == b'?' && bytes[scan - 1] == b'.' {
                return None;
            }
            return Some(TextEdit {
                span: TextSpan::new(scan as u32, scan as u32),
                new_text: "?.".to_string(),
            });
        }
    }
    None
}

fn can_use_await_at(unit: &InferredUnit, offset: u32) -> bool {
    let local = offset.saturating_sub(unit.base_offset);
    let mut enclosing_fn: Option<(u32, bool)> = None;
    for (idx, stmt) in unit.hir.stmts.iter().enumerate() {
        let is_async = match stmt {
            Stmt::FunctionDecl(f) => f.is_async,
            Stmt::ClassDecl(c) => {
                if let Some(m_async) = class_method_async_at(unit, c, local) {
                    if enclosing_fn.is_none_or(|(len, _)| 0 < len) {
                        enclosing_fn = Some((0, m_async));
                    }
                    continue;
                }
                continue;
            }
            _ => continue,
        };
        let Some(&span) = unit.source_map.stmt_spans.get(idx) else {
            continue;
        };
        if local >= span.start && local <= span.end {
            let len = span.end.saturating_sub(span.start);
            if enclosing_fn.is_none_or(|(best_len, _)| len <= best_len) {
                enclosing_fn = Some((len, is_async));
            }
        }
    }
    for (idx, expr) in unit.hir.exprs.iter().enumerate() {
        let is_async = match expr {
            lyze_hir::Expr::Function(f) => f.is_async,
            lyze_hir::Expr::Class(c) => {
                if let Some(m_async) = class_method_async_at(unit, c, local)
                    && enclosing_fn.is_none_or(|(len, _)| 0 < len)
                {
                    enclosing_fn = Some((0, m_async));
                }
                continue;
            }
            _ => continue,
        };
        let Some(&span) = unit.source_map.expr_spans.get(idx) else {
            continue;
        };
        if local >= span.start && local <= span.end {
            let len = span.end.saturating_sub(span.start);
            if enclosing_fn.is_none_or(|(best_len, _)| len <= best_len) {
                enclosing_fn = Some((len, is_async));
            }
        }
    }
    match enclosing_fn {
        Some((_, is_async)) => is_async,
        None => unit.hir.is_module,
    }
}

fn class_method_async_at(unit: &InferredUnit, class: &ClassData, local: u32) -> Option<bool> {
    for method in &class.methods {
        if let Some(body_span) = fn_body_span(unit, &method.func)
            && local >= body_span.start
            && local <= body_span.end
        {
            return Some(method.func.is_async);
        }
    }
    if let Some(ctor) = &class.constructor
        && let Some(body_span) = fn_body_span(unit, ctor)
        && local >= body_span.start
        && local <= body_span.end
    {
        return Some(false);
    }
    None
}

fn fn_body_span(unit: &InferredUnit, func: &FunctionData) -> Option<TextSpan> {
    let first = func
        .body
        .first()
        .and_then(|s| unit.source_map.stmt_spans.get(s.0 as usize).copied())?;
    let last = func
        .body
        .last()
        .and_then(|s| unit.source_map.stmt_spans.get(s.0 as usize).copied())?;
    Some(TextSpan::new(first.start, last.end))
}

fn fix_unbound_method(text: &str, span: TextSpan) -> Option<TextEdit> {
    let slice = slice_span(text, span)?;
    let dot_idx = slice.rfind('.')?;
    let recv = slice[..dot_idx].trim();
    if recv.is_empty() || recv.contains('\n') || recv.contains('\r') {
        return None;
    }
    let method = slice[dot_idx + 1..].trim();
    if method.is_empty() || !method.bytes().all(is_ident_byte) {
        return None;
    }
    let recv_clean = recv.trim_end_matches('?').trim();
    if recv_clean.is_empty() {
        return None;
    }
    Some(TextEdit {
        span: TextSpan::new(span.end, span.end),
        new_text: format!(".bind({recv_clean})"),
    })
}

fn fix_wrap_try_catch(text: &str, span: TextSpan) -> Option<TextEdit> {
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
    let line = &text[line_start..line_end];
    if line.contains('\n') || line.contains('\r') {
        return None;
    }
    let trimmed = line.trim();
    if trimmed.is_empty() {
        return None;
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

fn extract_did_you_mean(help: Option<&str>) -> Option<String> {
    let help = help?;
    let prefix = "Did you mean `";
    let start = help.find(prefix)? + prefix.len();
    let rest = &help[start..];
    let end = rest.find('`')?;
    let name = &rest[..end];
    (!name.is_empty()).then(|| name.to_string())
}

fn fix_property_typo(text: &str, span: TextSpan, suggestion: &str) -> Option<TextEdit> {
    let slice = slice_span(text, span)?;
    let prop_rel = slice.rfind('.').map(|i| i + 1).unwrap_or(0);
    let prop_start = span.start.saturating_add(prop_rel as u32);
    let prop_text = &slice[prop_rel..];
    if prop_text.trim().is_empty() {
        return None;
    }
    let lead_ws = prop_text.len() - prop_text.trim_start().len();
    let trail_ws = prop_text.len() - prop_text.trim_end().len();
    let edit_start = prop_start.saturating_add(lead_ws as u32);
    let edit_end = span.end.saturating_sub(trail_ws as u32);
    if edit_start >= edit_end {
        return None;
    }
    Some(TextEdit {
        span: TextSpan::new(edit_start, edit_end),
        new_text: suggestion.to_string(),
    })
}

fn collect_jsdoc_refactors(
    text: &str,
    unit: &InferredUnit,
    range: TextSpan,
    out: &mut Vec<CodeAction>,
) {
    let local_range = TextSpan::new(
        range.start.saturating_sub(unit.base_offset),
        range.end.saturating_sub(unit.base_offset),
    );

    for (idx, stmt) in unit.hir.stmts.iter().enumerate() {
        let Some(&stmt_span) = unit.source_map.stmt_spans.get(idx) else {
            continue;
        };
        if !spans_overlap(stmt_span, local_range) {
            continue;
        }
        match stmt {
            Stmt::FunctionDecl(func) => {
                let Some(bid) = func.name else {
                    continue;
                };
                if unit.hir.binding_jsdoc.iter().any(|(id, _)| *id == bid) {
                    continue;
                }
                let host_start = stmt_span.start.saturating_add(unit.base_offset);
                let decl_line_start = find_decl_line_start(text, host_start);
                if has_leading_jsdoc(text, decl_line_start) {
                    continue;
                }
                let Some(&fn_ty) = unit.inference.binding_types.get(bid.0 as usize) else {
                    continue;
                };
                if let Some(action) =
                    build_jsdoc_action(text, decl_line_start, &unit.inference.store, fn_ty)
                {
                    out.push(action);
                    return;
                }
            }
            Stmt::ClassDecl(class) => {
                if let Some(action) = class_method_jsdoc_action(text, unit, class, local_range) {
                    out.push(action);
                    return;
                }
            }
            _ => {}
        }
    }
}

fn class_method_jsdoc_action(
    text: &str,
    unit: &InferredUnit,
    class: &ClassData,
    local_range: TextSpan,
) -> Option<CodeAction> {
    let ctor_ty = class
        .name
        .and_then(|bid| unit.inference.binding_types.get(bid.0 as usize).copied())?;
    for method in &class.methods {
        let Some(&member_span) = unit
            .source_map
            .class_member_spans
            .get(method.span_id as usize)
        else {
            continue;
        };
        if !spans_overlap(member_span, local_range) {
            continue;
        }
        if method.jsdoc.is_some() {
            return None;
        }
        let host_start = member_span.start.saturating_add(unit.base_offset);
        let decl_line_start = find_decl_line_start(text, host_start);
        if has_leading_jsdoc(text, decl_line_start) {
            return None;
        }
        let mut store = unit.inference.store.clone();
        let member_ty = lookup_member_ty(&mut store, ctor_ty, &method.name, method.is_static)?;
        return build_jsdoc_action(text, decl_line_start, &store, member_ty);
    }
    None
}

fn lookup_member_ty(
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

fn find_decl_line_start(text: &str, offset: u32) -> usize {
    let bytes = text.as_bytes();
    let mut pos = (offset as usize).min(bytes.len());
    while pos > 0 && bytes[pos - 1] != b'\n' {
        pos -= 1;
    }
    pos
}

fn has_leading_jsdoc(text: &str, decl_line_start: usize) -> bool {
    let prefix = text[..decl_line_start].trim_end();
    if !prefix.ends_with("*/") {
        return false;
    }
    let Some(open) = prefix.rfind("/**") else {
        return false;
    };
    !prefix[open..].contains("/*\n")
}

fn build_jsdoc_action(
    text: &str,
    decl_line_start: usize,
    store: &TypeStore,
    ty: TypeId,
) -> Option<CodeAction> {
    let Ty::Callable(c) = store.get(ty) else {
        return None;
    };
    let sig = c.call_sigs.first()?;
    let line_slice = &text[decl_line_start..];
    let indent_len = line_slice
        .bytes()
        .take_while(|&b| b == b' ' || b == b'\t')
        .count();
    let indent = &line_slice[..indent_len];
    let jsdoc = format_inferred_jsdoc(store, sig, indent);
    Some(CodeAction {
        title: "Add inferred JSDoc annotation".to_string(),
        kind: CodeActionKind::Refactor,
        edits: vec![TextEdit {
            span: TextSpan::new(decl_line_start as u32, decl_line_start as u32),
            new_text: jsdoc,
        }],
        is_preferred: false,
        diagnostic_code: None,
    })
}

fn format_inferred_jsdoc(store: &TypeStore, sig: &FnSig, indent: &str) -> String {
    let mut out = String::new();
    out.push_str(indent);
    out.push_str("/**\n");
    for (i, p) in sig.params.iter().enumerate() {
        let pty = format_fn_sig_param_ty(store, sig, i, p.ty);
        let name = if p.optional {
            format!("[{}]", p.name)
        } else {
            p.name.to_string()
        };
        out.push_str(&format!("{indent} * @param {{{pty}}} {name}\n"));
    }
    if let Some(rest) = sig.rest_param {
        let rty = store.display(rest);
        out.push_str(&format!("{indent} * @param {{...{rty}}} rest\n"));
    }
    let ret = store.display(sig.ret);
    if ret != "void" && ret != "undefined" {
        out.push_str(&format!("{indent} * @returns {{{ret}}}\n"));
    }
    for err in fn_domain_throw_names(store, sig) {
        out.push_str(&format!("{indent} * @throws {{{err}}}\n"));
    }
    for rej in fn_reject_names(store, sig) {
        out.push_str(&format!("{indent} * @throws {{{rej}}}\n"));
    }
    out.push_str(indent);
    out.push_str(" */\n");
    out
}
