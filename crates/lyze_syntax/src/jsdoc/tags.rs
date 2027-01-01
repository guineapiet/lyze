use oxc_ast::ast::{Comment, CommentKind};

use super::type_parser::parse_type_expr;
use super::{
    JsDocInfo, JsDocParam, ParsedJsDoc, TypeDefDecl, TypeExpr, TypeExprFnSig, TypeExprParam,
    TypeExprProp,
};

pub fn extract_leading_jsdoc(
    source: &str,
    comments: &[Comment],
    target_start: u32,
) -> Option<ParsedJsDoc> {
    let comment = comments.iter().rev().find(|c| {
        if c.kind == CommentKind::Line || c.span.end > target_start {
            return false;
        }
        source
            .get(c.span.end as usize..target_start as usize)
            .is_some_and(|between| between.trim().is_empty())
    })?;
    let raw = source.get(comment.span.start as usize..comment.span.end as usize)?;
    parse_jsdoc_block(raw)
}

pub fn extract_all_typedefs(source: &str, comments: &[Comment]) -> Vec<TypeDefDecl> {
    let mut typedefs = Vec::new();
    for comment in comments {
        if comment.kind == CommentKind::Line {
            continue;
        }
        let Some(raw) = source.get(comment.span.start as usize..comment.span.end as usize) else {
            continue;
        };
        if let Some(parsed) = parse_jsdoc_block(raw) {
            typedefs.extend(parsed.typedefs);
        }
    }
    typedefs
}

struct ActiveTypedef {
    name: Box<str>,
    base_ty: TypeExpr,
    props: Vec<TypeExprProp>,
    templates: Vec<Box<str>>,
}

struct ActiveCallback {
    name: Box<str>,
    params: Vec<TypeExprParam>,
    ret: Option<TypeExpr>,
    templates: Vec<Box<str>>,
}

pub fn parse_jsdoc_block(raw: &str) -> Option<ParsedJsDoc> {
    let inner = raw.strip_prefix("/**")?.strip_suffix("*/")?;
    if raw.len() <= 4 {
        return None;
    }

    let mut lines: Vec<&str> = Vec::new();
    for line in inner.lines() {
        let trimmed = line.trim();
        let stripped = trimmed
            .strip_prefix('*')
            .map(|s| s.strip_prefix(' ').unwrap_or(s))
            .unwrap_or(trimmed);
        lines.push(stripped.trim_end());
    }

    let mut info = JsDocInfo::default();
    let mut typedefs: Vec<TypeDefDecl> = Vec::new();
    let mut summary_lines: Vec<&str> = Vec::new();
    let mut seen_tag = false;
    let mut active_typedef: Option<ActiveTypedef> = None;
    let mut active_callback: Option<ActiveCallback> = None;

    let mut logical_lines: Vec<String> = Vec::new();
    let mut i = 0usize;
    while i < lines.len() {
        let mut buf = lines[i].to_string();
        let mut depth = brace_depth_delta(&buf);
        if depth > 0 && buf.trim_start().starts_with('@') {
            while depth > 0 && i + 1 < lines.len() {
                i += 1;
                buf.push('\n');
                buf.push_str(lines[i]);
                depth = brace_depth_delta(&buf);
            }
        }
        logical_lines.push(buf);
        i += 1;
    }

    for line in &logical_lines {
        let mut cur = line.trim();
        let mut handled_tag = false;
        while let Some(tag_rest) = cur.strip_prefix('@') {
            handled_tag = true;
            seen_tag = true;
            let (tag, after_tag) = split_tag(tag_rest);
            let mut next_cur: Option<&str> = find_next_inline_tag(after_tag);
            match tag {
                "type" => {
                    if let Some((type_str, _)) = extract_braced(after_tag) {
                        info.type_ann = Some(parse_type_expr(type_str));
                    } else if !after_tag.trim_start().starts_with('{') {
                        let end = next_cur
                            .map(|rem| after_tag.len().saturating_sub(rem.len()))
                            .unwrap_or(after_tag.len());
                        let raw = after_tag[..end].trim();
                        if !raw.is_empty() {
                            let parsed = parse_type_expr(raw);
                            if !matches!(parsed, TypeExpr::UnsupportedDts) {
                                info.type_ann = Some(parsed);
                            }
                        }
                    }
                }
                "param" | "arg" | "argument" => {
                    let (ty, is_rest, ty_opt, rest) =
                        if let Some((type_str, r)) = extract_braced(after_tag) {
                            let (clean, ty_opt) = strip_closure_optional_eq(type_str);
                            if let Some(inner) = clean.strip_prefix("...") {
                                (Some(parse_type_expr(inner.trim())), true, ty_opt, r)
                            } else {
                                (Some(parse_type_expr(clean)), false, ty_opt, r)
                            }
                        } else {
                            (None, false, false, after_tag)
                        };
                    if let Some((name, name_opt)) = parse_jsdoc_name(rest) {
                        let optional = name_opt || ty_opt;
                        if let Some(ref mut cb) = active_callback {
                            cb.params.push(TypeExprParam {
                                name,
                                ty: ty.unwrap_or(TypeExpr::Any),
                                optional,
                                is_rest,
                            });
                        } else {
                            info.params.push(JsDocParam {
                                name,
                                ty,
                                optional,
                                is_rest,
                            });
                        }
                    }
                }
                "returns" | "return" => {
                    if let Some((type_str, _)) = extract_braced(after_tag) {
                        let parsed = parse_type_expr(type_str);
                        if let Some(ref mut cb) = active_callback {
                            cb.ret = Some(parsed);
                        } else {
                            info.returns = Some(parsed);
                        }
                    }
                }
                "this" => {
                    if let Some((type_str, _)) = extract_braced(after_tag) {
                        info.this_ty = Some(parse_type_expr(type_str));
                    }
                }
                "extends" | "augments" => {
                    if let Some((type_str, _)) = extract_braced(after_tag) {
                        info.extends_ty = Some(parse_type_expr(type_str));
                    }
                }
                "template" => {
                    let defs = parse_template_decls(after_tag);
                    let names: Vec<Box<str>> = defs.iter().map(|d| d.name.clone()).collect();
                    if let Some(ref mut td) = active_typedef {
                        td.templates.extend(names);
                    } else if let Some(ref mut cb) = active_callback {
                        cb.templates.extend(names);
                    } else {
                        info.templates.extend(names);
                        info.template_defs.extend(defs);
                    }
                }
                "callback" => {
                    flush_typedef(&mut active_typedef, &mut typedefs);
                    flush_callback(&mut active_callback, &mut typedefs);
                    if let Some((name, _)) = parse_jsdoc_name(after_tag) {
                        let templates = std::mem::take(&mut info.templates);
                        active_callback = Some(ActiveCallback {
                            name,
                            params: Vec::new(),
                            ret: None,
                            templates,
                        });
                    }
                }
                "throws" | "exception" => {
                    if let Some((type_str, _)) = extract_braced(after_tag) {
                        info.throws.push(parse_type_expr(type_str));
                    }
                }
                "typedef" => {
                    flush_typedef(&mut active_typedef, &mut typedefs);
                    flush_callback(&mut active_callback, &mut typedefs);
                    let (base_ty, rest) = if let Some((type_str, r)) = extract_braced(after_tag) {
                        (parse_type_expr(type_str), r)
                    } else {
                        (TypeExpr::ObjectKind, after_tag)
                    };
                    if let Some((name, _)) = parse_jsdoc_name(rest) {
                        let templates = std::mem::take(&mut info.templates);
                        active_typedef = Some(ActiveTypedef {
                            name,
                            base_ty,
                            props: Vec::new(),
                            templates,
                        });
                    }
                }
                "property" | "prop" => {
                    if let Some(ref mut td) = active_typedef
                        && let Some((type_str, rest)) = extract_braced(after_tag)
                        && let Some((name, name_opt)) = parse_jsdoc_name(rest)
                    {
                        let (clean, ty_opt) = strip_closure_optional_eq(type_str);
                        td.props.push(TypeExprProp {
                            name,
                            ty: parse_type_expr(clean),
                            optional: name_opt || ty_opt,
                            readonly: false,
                        });
                    }
                }
                "deprecated" => {
                    let msg = after_tag.trim();
                    info.deprecated = Some(if msg.is_empty() {
                        "".into()
                    } else {
                        msg.into()
                    });
                }
                "readonly" => {
                    info.readonly = true;
                    let rem = after_tag.trim_start();
                    if rem.starts_with('@') {
                        next_cur = Some(rem);
                    }
                }
                "private" => {
                    info.is_private = true;
                    let rem = after_tag.trim_start();
                    if rem.starts_with('@') {
                        next_cur = Some(rem);
                    }
                }
                "abstract" => {
                    info.is_abstract = true;
                    let rem = after_tag.trim_start();
                    if rem.starts_with('@') {
                        next_cur = Some(rem);
                    }
                }
                "override" => {
                    info.is_override = true;
                    let rem = after_tag.trim_start();
                    if rem.starts_with('@') {
                        next_cur = Some(rem);
                    }
                }
                "enum" => {
                    if let Some((type_str, _)) = extract_braced(after_tag) {
                        info.enum_ty = Some(parse_type_expr(type_str));
                    } else {
                        info.enum_ty = Some(TypeExpr::Unknown);
                    }
                }
                _ => {}
            }
            if let Some(rem) = next_cur {
                cur = rem;
            } else {
                break;
            }
        }
        if !handled_tag && !seen_tag && !cur.is_empty() {
            summary_lines.push(cur);
        }
    }

    flush_typedef(&mut active_typedef, &mut typedefs);
    flush_callback(&mut active_callback, &mut typedefs);

    if !summary_lines.is_empty() {
        info.summary = Some(summary_lines.join("\n").into_boxed_str());
    }

    if info.summary.is_none()
        && info.type_ann.is_none()
        && info.params.is_empty()
        && info.returns.is_none()
        && info.throws.is_empty()
        && info.templates.is_empty()
        && info.this_ty.is_none()
        && info.extends_ty.is_none()
        && info.deprecated.is_none()
        && !info.readonly
        && !info.is_private
        && !info.is_abstract
        && !info.is_override
        && info.enum_ty.is_none()
        && typedefs.is_empty()
    {
        return None;
    }

    Some(ParsedJsDoc { info, typedefs })
}

fn flush_typedef(active: &mut Option<ActiveTypedef>, out: &mut Vec<TypeDefDecl>) {
    if let Some(td) = active.take() {
        let ty = if !td.props.is_empty() {
            TypeExpr::Object {
                props: td.props,
                index_sig: None,
                ctor_sig: None,
            }
        } else {
            td.base_ty
        };
        out.push(TypeDefDecl {
            name: td.name,
            ty,
            templates: td.templates,
        });
    }
}

fn flush_callback(active: &mut Option<ActiveCallback>, out: &mut Vec<TypeDefDecl>) {
    if let Some(cb) = active.take() {
        let ty = TypeExpr::Function(TypeExprFnSig {
            params: cb.params,
            ret: Box::new(cb.ret.unwrap_or(TypeExpr::Void)),
            this_ty: None,
        });
        out.push(TypeDefDecl {
            name: cb.name,
            ty,
            templates: cb.templates,
        });
    }
}

fn parse_template_decls(s: &str) -> Vec<super::JsDocTemplateDecl> {
    let (constraint, rest) = if let Some((type_str, after)) = extract_braced(s) {
        (Some(parse_type_expr(type_str)), after)
    } else {
        (None, s.trim_start())
    };
    let mut out = Vec::new();
    for raw_tok in rest.split(',') {
        let tok = raw_tok.trim();
        let tok = tok.find(" @").map(|p| tok[..p].trim()).unwrap_or(tok);
        if tok.is_empty() {
            continue;
        }
        let (tok, default) =
            if let Some(inner) = tok.strip_prefix('[').and_then(|t| t.strip_suffix(']')) {
                if let Some((name_part, def_part)) = inner.split_once('=') {
                    (name_part.trim(), Some(parse_type_expr(def_part.trim())))
                } else {
                    (inner.trim(), None)
                }
            } else {
                (tok, None)
            };
        let first_word = tok.split_whitespace().next().unwrap_or("");
        let mut chars = first_word.chars();
        let Some(first) = chars.next() else {
            continue;
        };
        if (first.is_ascii_alphabetic() || first == '_' || first == '$')
            && chars.all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '$')
        {
            out.push(super::JsDocTemplateDecl {
                name: first_word.into(),
                constraint: constraint.clone(),
                default,
            });
        } else {
            break;
        }
    }
    out
}

fn find_next_inline_tag(s: &str) -> Option<&str> {
    let mut brace_depth = 0usize;
    let mut bracket_depth = 0usize;
    let mut in_str: Option<char> = None;
    let mut escaped = false;
    let mut prev_ws = false;
    let bytes = s.as_bytes();
    for (idx, ch) in s.char_indices() {
        if let Some(q) = in_str {
            if escaped {
                escaped = false;
            } else if ch == '\\' {
                escaped = true;
            } else if ch == q {
                in_str = None;
            }
            prev_ws = false;
            continue;
        }
        match ch {
            '"' | '\'' => {
                in_str = Some(ch);
                prev_ws = false;
            }
            '{' => {
                brace_depth += 1;
                prev_ws = false;
            }
            '}' => {
                brace_depth = brace_depth.saturating_sub(1);
                prev_ws = false;
            }
            '[' => {
                bracket_depth += 1;
                prev_ws = false;
            }
            ']' => {
                bracket_depth = bracket_depth.saturating_sub(1);
                prev_ws = false;
            }
            '@' if prev_ws && brace_depth == 0 && bracket_depth == 0 => {
                if let Some(&b) = bytes.get(idx + 1)
                    && b.is_ascii_alphabetic()
                {
                    return Some(&s[idx..]);
                }
                prev_ws = false;
            }
            _ => prev_ws = ch.is_whitespace(),
        }
    }
    None
}

fn brace_depth_delta(s: &str) -> isize {
    let mut depth = 0isize;
    let mut in_str: Option<char> = None;
    let mut escaped = false;
    for ch in s.chars() {
        if let Some(q) = in_str {
            if escaped {
                escaped = false;
            } else if ch == '\\' {
                escaped = true;
            } else if ch == q {
                in_str = None;
            }
            continue;
        }
        match ch {
            '"' | '\'' => in_str = Some(ch),
            '{' => depth += 1,
            '}' => depth -= 1,
            _ => {}
        }
    }
    depth
}

fn split_tag(s: &str) -> (&str, &str) {
    let end = s
        .find(|c: char| c.is_whitespace() || c == '{')
        .unwrap_or(s.len());
    (&s[..end], s[end..].trim_start())
}

fn extract_braced(s: &str) -> Option<(&str, &str)> {
    let s = s.trim_start();
    let rest = s.strip_prefix('{')?;
    let mut depth = 1usize;
    let mut in_str: Option<char> = None;
    let mut escaped = false;
    for (idx, ch) in rest.char_indices() {
        if let Some(q) = in_str {
            if escaped {
                escaped = false;
            } else if ch == '\\' {
                escaped = true;
            } else if ch == q {
                in_str = None;
            }
            continue;
        }
        match ch {
            '"' | '\'' => in_str = Some(ch),
            '{' => depth += 1,
            '}' => {
                depth -= 1;
                if depth == 0 {
                    return Some((rest[..idx].trim(), rest[idx + 1..].trim_start()));
                }
            }
            _ => {}
        }
    }
    None
}

fn strip_closure_optional_eq(s: &str) -> (&str, bool) {
    let trimmed = s.trim();
    if let Some(inner) = trimmed.strip_suffix('=')
        && !inner.ends_with(['=', '!', '<', '>'])
    {
        (inner.trim(), true)
    } else {
        (trimmed, false)
    }
}

fn parse_jsdoc_name(s: &str) -> Option<(Box<str>, bool)> {
    let s = s.trim_start();
    if s.is_empty() {
        return None;
    }
    if let Some(rest) = s.strip_prefix('[') {
        let end = rest.find(']').unwrap_or(rest.len());
        let inside = rest[..end].trim();
        let name = inside.split('=').next().unwrap_or(inside).trim();
        let name = name.strip_prefix('-').unwrap_or(name).trim();
        if name.is_empty() {
            return None;
        }
        return Some((name.into(), true));
    }
    let end = s
        .find(|c: char| c.is_whitespace() || c == '-' || c == ',')
        .unwrap_or(s.len());
    let name = s[..end].trim();
    if name.is_empty() {
        return None;
    }
    Some((name.into(), false))
}
