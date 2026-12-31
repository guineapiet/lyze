use lyze_check::{Diagnostic, InferredUnit};
use lyze_db::{Db, FileKind, SourceFile};
use lyze_hir::{BindingId, ClassData, FunctionData, Pattern, Stmt, TextSpan};
use lyze_types::{FnSig, Ty, TypeId, TypeStore};

use crate::code_actions_validate::{certify_code_action, fix_wrap_try_catch_hir};
use crate::html_ide::find_html_js_script_at;
use crate::util::{
    fn_domain_throw_names, fn_reject_names, format_fn_sig_param_ty_jsdoc, is_ident_byte,
};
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

    actions.retain(|action| certify_code_action(db, file, unit, &diags, options, action));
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
            if let Some(edit) = fix_unused_binding(text, unit, diag.span) {
                out.push(CodeAction {
                    title: "Prefix unused binding with `_`".to_string(),
                    kind: CodeActionKind::QuickFix,
                    edits: vec![edit],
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
            if let Some(edit) = fix_wrap_try_catch_hir(text, unit, diag.span) {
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

fn fix_unused_binding(text: &str, unit: Option<&InferredUnit>, span: TextSpan) -> Option<TextEdit> {
    let name = slice_span(text, span)?;
    if name.is_empty() || name.starts_with('_') {
        return None;
    }
    if !name.bytes().all(is_ident_byte) {
        return None;
    }
    let replacement_name = pick_unused_name(unit, span, name)?;
    let is_shorthand = is_object_shorthand_binding(text, unit, span, name);
    if is_shorthand {
        Some(TextEdit {
            span,
            new_text: format!("{name}: {replacement_name}"),
        })
    } else {
        Some(TextEdit {
            span,
            new_text: replacement_name,
        })
    }
}

fn pick_unused_name(unit: Option<&InferredUnit>, span: TextSpan, name: &str) -> Option<String> {
    let cand1 = format!("_{name}");
    let Some(u) = unit else {
        return Some(cand1);
    };
    let local = TextSpan::new(
        span.start.saturating_sub(u.base_offset),
        span.end.saturating_sub(u.base_offset),
    );
    let target_bid = u
        .source_map
        .binding_spans
        .iter()
        .position(|s| *s == local)
        .map(BindingId::from_idx);
    let Some(bid) = target_bid else {
        return Some(cand1);
    };
    let Some(bdata) = u.hir.bindings.get(bid.0 as usize) else {
        return Some(cand1);
    };
    let scope = bdata.scope;
    let collides = |candidate: &str| {
        u.hir.bindings.iter().any(|b| {
            b.name.as_ref() == candidate
                && (b.scope == scope || is_ancestor_scope(u, b.scope, scope))
        }) || u.hir.references.iter().any(|r| {
            r.name.as_ref() == candidate
                && (r.scope == scope || is_ancestor_scope(u, scope, r.scope))
        })
    };
    if !collides(&cand1) {
        return Some(cand1);
    }
    let cand2 = format!("__{name}");
    if !collides(&cand2) {
        return Some(cand2);
    }
    None
}

trait BindingIdExt {
    fn from_idx(idx: usize) -> Self;
}

impl BindingIdExt for BindingId {
    fn from_idx(idx: usize) -> Self {
        Self(idx as u32)
    }
}

fn is_ancestor_scope(
    unit: &InferredUnit,
    maybe_ancestor: lyze_hir::ScopeId,
    start: lyze_hir::ScopeId,
) -> bool {
    let mut cur = unit.hir.scopes.get(start.0 as usize).and_then(|s| s.parent);
    let mut steps = 0usize;
    while let Some(sid) = cur {
        if sid == maybe_ancestor {
            return true;
        }
        steps += 1;
        if steps > 128 {
            break;
        }
        cur = unit.hir.scopes.get(sid.0 as usize).and_then(|s| s.parent);
    }
    false
}

fn is_object_shorthand_binding(
    text: &str,
    unit: Option<&InferredUnit>,
    span: TextSpan,
    name: &str,
) -> bool {
    if let Some(u) = unit {
        let local = TextSpan::new(
            span.start.saturating_sub(u.base_offset),
            span.end.saturating_sub(u.base_offset),
        );
        if let Some(idx) = u.source_map.binding_spans.iter().position(|s| *s == local) {
            let bid = BindingId(idx as u32);
            if binding_is_in_object_pattern_key(u, bid, name) {
                return true;
            }
        }
    }
    let before = text[..span.start as usize].trim_end();
    let after = text[span.end as usize..].trim_start();
    let prev_ok = before.ends_with('{') || before.ends_with(',');
    let next_ok = after.starts_with('}') || after.starts_with(',') || after.starts_with('=');
    prev_ok && next_ok && !before.ends_with(':')
}

fn binding_is_in_object_pattern_key(unit: &InferredUnit, target: BindingId, name: &str) -> bool {
    for stmt in &unit.hir.stmts {
        match stmt {
            Stmt::VarDecl { declarators, .. } => {
                for d in declarators {
                    if pattern_has_shorthand(&d.pattern, target, name) {
                        return true;
                    }
                }
            }
            Stmt::FunctionDecl(f) => {
                for p in &f.params {
                    if let Some(pat) = &p.pattern
                        && pattern_has_shorthand(pat, target, name)
                    {
                        return true;
                    }
                }
            }
            _ => {}
        }
    }
    for expr in &unit.hir.exprs {
        if let lyze_hir::Expr::Function(f) = expr {
            for p in &f.params {
                if let Some(pat) = &p.pattern
                    && pattern_has_shorthand(pat, target, name)
                {
                    return true;
                }
            }
        }
    }
    false
}

fn pattern_has_shorthand(pat: &Pattern, target: BindingId, name: &str) -> bool {
    match pat {
        Pattern::Object { props, rest } => {
            for (key, val_pat, _) in props {
                if let Pattern::Ident(bid) = val_pat
                    && *bid == target
                    && key.as_ref() == name
                {
                    return true;
                }
                if pattern_has_shorthand(val_pat, target, name) {
                    return true;
                }
            }
            rest.as_deref()
                .is_some_and(|r| pattern_has_shorthand(r, target, name))
        }
        Pattern::Array { elements, rest } => {
            elements.iter().any(|(el, _)| {
                el.as_ref()
                    .is_some_and(|p| pattern_has_shorthand(p, target, name))
            }) || rest
                .as_deref()
                .is_some_and(|r| pattern_has_shorthand(r, target, name))
        }
        Pattern::Ident(_) | Pattern::Other => false,
    }
}

fn fix_nullable_access(text: &str, span: TextSpan) -> Option<TextEdit> {
    if is_assignment_or_delete_member(text, span) {
        return None;
    }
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

fn is_assignment_or_delete_member(text: &str, span: TextSpan) -> bool {
    let start = (span.start as usize).min(text.len());
    let before = text[..start].trim_end();
    if let Some(stripped) = before.strip_suffix("delete") {
        let boundary = stripped
            .bytes()
            .next_back()
            .is_none_or(|b| !is_ident_byte(b));
        if boundary {
            return true;
        }
    }
    let end = (span.end as usize).min(text.len());
    let after = text[end..].trim_start();
    if after.starts_with("++") || after.starts_with("--") {
        return true;
    }
    let bytes = after.as_bytes();
    if bytes.is_empty() {
        return false;
    }
    if bytes[0] == b'=' {
        return !matches!(bytes.get(1), Some(b'=' | b'>'));
    }
    bytes.len() >= 2
        && bytes[1] == b'='
        && matches!(
            bytes[0],
            b'+' | b'-' | b'*' | b'/' | b'%' | b'&' | b'|' | b'^'
        )
}

fn can_use_await_at(unit: &InferredUnit, offset: u32) -> bool {
    let local = offset.saturating_sub(unit.base_offset);
    let mut enclosing_fn: Option<(u32, bool)> = None;
    for (idx, stmt) in unit.hir.stmts.iter().enumerate() {
        let is_async = match stmt {
            Stmt::FunctionDecl(f) => f.is_async,
            Stmt::ClassDecl(c) => {
                if let Some((mlen, m_async)) = class_method_async_at(unit, c, local)
                    && enclosing_fn.is_none_or(|(best_len, _)| mlen <= best_len)
                {
                    enclosing_fn = Some((mlen, m_async));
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
                if let Some((mlen, m_async)) = class_method_async_at(unit, c, local)
                    && enclosing_fn.is_none_or(|(best_len, _)| mlen <= best_len)
                {
                    enclosing_fn = Some((mlen, m_async));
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

fn class_method_async_at(
    unit: &InferredUnit,
    class: &ClassData,
    local: u32,
) -> Option<(u32, bool)> {
    let mut best: Option<(u32, bool)> = None;
    for method in &class.methods {
        if let Some(body_span) = fn_body_span(unit, &method.func)
            && local >= body_span.start
            && local <= body_span.end
        {
            let len = body_span.end.saturating_sub(body_span.start);
            if best.is_none_or(|(b, _)| len <= b) {
                best = Some((len, method.func.is_async));
            }
        }
    }
    if let Some(ctor) = &class.constructor
        && let Some(body_span) = fn_body_span(unit, ctor)
        && local >= body_span.start
        && local <= body_span.end
    {
        let len = body_span.end.saturating_sub(body_span.start);
        if best.is_none_or(|(b, _)| len <= b) {
            best = Some((len, false));
        }
    }
    best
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
    if !is_pure_receiver(recv_clean) {
        return None;
    }
    Some(TextEdit {
        span: TextSpan::new(span.end, span.end),
        new_text: format!(".bind({recv_clean})"),
    })
}

fn is_pure_receiver(recv: &str) -> bool {
    if recv == "this" {
        return true;
    }
    !recv.is_empty() && recv.bytes().all(is_ident_byte)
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
    let dot_idx = if let Some(paren) = slice.find('(') {
        slice[..paren].rfind('.')
    } else {
        slice.rfind('.')
    };
    let prop_rel = dot_idx.map(|i| i + 1).unwrap_or(0);
    let after_dot = &slice[prop_rel..];
    let lead_ws = after_dot
        .bytes()
        .take_while(|b| b.is_ascii_whitespace())
        .count();
    let ident_start_rel = prop_rel + lead_ws;
    let ident_bytes = &slice.as_bytes()[ident_start_rel..];
    let ident_len = ident_bytes
        .iter()
        .copied()
        .take_while(|&b| is_ident_byte(b))
        .count();
    if ident_len == 0 {
        return None;
    }
    let edit_start = span.start.saturating_add(ident_start_rel as u32);
    let edit_end = edit_start.saturating_add(ident_len as u32);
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
        let pty = format_fn_sig_param_ty_jsdoc(store, sig, i, p.ty);
        let name = if p.optional {
            format!("[{}]", p.name)
        } else {
            p.name.to_string()
        };
        out.push_str(&format!("{indent} * @param {{{pty}}} {name}\n"));
    }
    if let Some(rest) = sig.rest_param {
        let rty = store.display_jsdoc(rest);
        out.push_str(&format!("{indent} * @param {{...{rty}}} rest\n"));
    }
    let ret = store.display_jsdoc(sig.ret);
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
