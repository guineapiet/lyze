use oxc_ast::ast::{Comment, CommentKind};

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct TypeExprProp {
    pub name: Box<str>,
    pub ty: TypeExpr,
    pub optional: bool,
    pub readonly: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct TypeExprParam {
    pub name: Box<str>,
    pub ty: TypeExpr,
    pub optional: bool,
    pub is_rest: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct TypeExprFnSig {
    pub params: Vec<TypeExprParam>,
    pub ret: Box<TypeExpr>,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum TypeExpr {
    Number,
    String,
    Boolean,
    BigInt,
    Symbol,
    Null,
    Undefined,
    Void,
    Never,
    Unknown,
    Any,
    ObjectKind,
    StringLit(Box<str>),
    NumberLit(u64),
    BoolLit(bool),
    Array(Box<TypeExpr>),
    Tuple(Vec<TypeExpr>),
    Promise(Box<TypeExpr>),
    Map(Box<TypeExpr>, Box<TypeExpr>),
    Set(Box<TypeExpr>),
    Record(Box<TypeExpr>, Box<TypeExpr>),
    Partial(Box<TypeExpr>),
    Required(Box<TypeExpr>),
    Readonly(Box<TypeExpr>),
    Pick(Box<TypeExpr>, Box<TypeExpr>),
    Omit(Box<TypeExpr>, Box<TypeExpr>),
    Union(Vec<TypeExpr>),
    Intersection(Vec<TypeExpr>),
    Object {
        props: Vec<TypeExprProp>,
        index_sig: Option<Box<TypeExpr>>,
        ctor_sig: Option<Box<TypeExprFnSig>>,
    },
    Function(TypeExprFnSig),
    Overloaded(Vec<TypeExprFnSig>),
    KeyOf(Box<TypeExpr>),
    IndexedAccess(Box<TypeExpr>, Box<TypeExpr>),
    Named {
        name: Box<str>,
        args: Vec<TypeExpr>,
    },
    UnsupportedDts,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct JsDocParam {
    pub name: Box<str>,
    pub ty: Option<TypeExpr>,
    pub optional: bool,
    pub is_rest: bool,
}

#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct JsDocInfo {
    pub summary: Option<Box<str>>,
    pub type_ann: Option<TypeExpr>,
    pub params: Vec<JsDocParam>,
    pub returns: Option<TypeExpr>,
    pub throws: Vec<TypeExpr>,
    pub deprecated: Option<Box<str>>,
    pub readonly: bool,
    pub is_private: bool,
    pub is_abstract: bool,
    pub enum_ty: Option<TypeExpr>,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct TypeDefDecl {
    pub name: Box<str>,
    pub ty: TypeExpr,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct DtsExport {
    pub name: Box<str>,
    pub ty: TypeExpr,
    pub is_type_only: bool,
}

#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct ParsedJsDoc {
    pub info: JsDocInfo,
    pub typedefs: Vec<TypeDefDecl>,
}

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
    let mut active_typedef: Option<(Box<str>, TypeExpr, Vec<TypeExprProp>)> = None;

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
        let trimmed = line.trim();
        if let Some(tag_rest) = trimmed.strip_prefix('@') {
            seen_tag = true;
            let (tag, after_tag) = split_tag(tag_rest);
            match tag {
                "type" => {
                    if let Some((type_str, _)) = extract_braced(after_tag) {
                        info.type_ann = Some(parse_type_expr(type_str));
                    }
                }
                "param" | "arg" | "argument" => {
                    let (ty, is_rest, rest) = if let Some((type_str, r)) = extract_braced(after_tag)
                    {
                        if let Some(inner) = type_str.trim().strip_prefix("...") {
                            (Some(parse_type_expr(inner.trim())), true, r)
                        } else {
                            (Some(parse_type_expr(type_str)), false, r)
                        }
                    } else {
                        (None, false, after_tag)
                    };
                    if let Some((name, optional)) = parse_jsdoc_name(rest) {
                        info.params.push(JsDocParam {
                            name,
                            ty,
                            optional,
                            is_rest,
                        });
                    }
                }
                "returns" | "return" => {
                    if let Some((type_str, _)) = extract_braced(after_tag) {
                        info.returns = Some(parse_type_expr(type_str));
                    }
                }
                "throws" | "exception" => {
                    if let Some((type_str, _)) = extract_braced(after_tag) {
                        info.throws.push(parse_type_expr(type_str));
                    }
                }
                "typedef" => {
                    flush_typedef(&mut active_typedef, &mut typedefs);
                    let (ty, rest) = if let Some((type_str, r)) = extract_braced(after_tag) {
                        (parse_type_expr(type_str), r)
                    } else {
                        (TypeExpr::ObjectKind, after_tag)
                    };
                    if let Some((name, _)) = parse_jsdoc_name(rest) {
                        active_typedef = Some((name, ty, Vec::new()));
                    }
                }
                "property" | "prop" => {
                    if let Some((_, _, ref mut props)) = active_typedef
                        && let Some((type_str, rest)) = extract_braced(after_tag)
                        && let Some((name, optional)) = parse_jsdoc_name(rest)
                    {
                        props.push(TypeExprProp {
                            name,
                            ty: parse_type_expr(type_str),
                            optional,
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
                }
                "private" => {
                    info.is_private = true;
                }
                "abstract" => {
                    info.is_abstract = true;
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
        } else if !seen_tag && !trimmed.is_empty() {
            summary_lines.push(trimmed);
        }
    }

    flush_typedef(&mut active_typedef, &mut typedefs);

    if !summary_lines.is_empty() {
        info.summary = Some(summary_lines.join("\n").into_boxed_str());
    }

    if info.summary.is_none()
        && info.type_ann.is_none()
        && info.params.is_empty()
        && info.returns.is_none()
        && info.throws.is_empty()
        && info.deprecated.is_none()
        && !info.readonly
        && !info.is_private
        && !info.is_abstract
        && info.enum_ty.is_none()
        && typedefs.is_empty()
    {
        return None;
    }

    Some(ParsedJsDoc { info, typedefs })
}

fn flush_typedef(
    active: &mut Option<(Box<str>, TypeExpr, Vec<TypeExprProp>)>,
    out: &mut Vec<TypeDefDecl>,
) {
    if let Some((name, base_ty, props)) = active.take() {
        let ty = if !props.is_empty() {
            TypeExpr::Object {
                props,
                index_sig: None,
                ctor_sig: None,
            }
        } else {
            base_ty
        };
        out.push(TypeDefDecl { name, ty });
    }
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

pub fn parse_type_expr(input: &str) -> TypeExpr {
    let mut parser = TypeParser::new(input);
    let ty = parser.parse_union();
    parser.skip_ws();
    if parser.peek_word("extends") {
        return TypeExpr::UnsupportedDts;
    }
    ty
}

struct TypeParser<'a> {
    src: &'a str,
    pos: usize,
    depth: u8,
}

impl<'a> TypeParser<'a> {
    fn new(src: &'a str) -> Self {
        Self {
            src,
            pos: 0,
            depth: 0,
        }
    }

    fn rest(&self) -> &'a str {
        &self.src[self.pos..]
    }

    fn skip_ws(&mut self) {
        let bytes = self.src.as_bytes();
        while self.pos < bytes.len() && bytes[self.pos].is_ascii_whitespace() {
            self.pos += 1;
        }
    }

    fn peek_char(&mut self) -> Option<char> {
        self.skip_ws();
        self.rest().chars().next()
    }

    fn eat_char(&mut self, ch: char) -> bool {
        self.skip_ws();
        if self.rest().starts_with(ch) {
            self.pos += ch.len_utf8();
            true
        } else {
            false
        }
    }

    fn eat_str(&mut self, pat: &str) -> bool {
        self.skip_ws();
        if self.rest().starts_with(pat) {
            self.pos += pat.len();
            true
        } else {
            false
        }
    }

    fn peek_word(&mut self, word: &str) -> bool {
        self.skip_ws();
        let rest = self.rest();
        if let Some(after) = rest.strip_prefix(word) {
            after
                .chars()
                .next()
                .is_none_or(|c| !c.is_ascii_alphanumeric() && c != '_' && c != '$')
        } else {
            false
        }
    }

    fn eat_word(&mut self, word: &str) -> bool {
        if self.peek_word(word) {
            self.pos += word.len();
            true
        } else {
            false
        }
    }

    fn parse_ident(&mut self) -> Option<Box<str>> {
        self.skip_ws();
        let rest = self.rest();
        let mut end = 0usize;
        for (idx, ch) in rest.char_indices() {
            let valid = if idx == 0 {
                ch.is_ascii_alphabetic() || ch == '_' || ch == '$'
            } else {
                ch.is_ascii_alphanumeric() || ch == '_' || ch == '$'
            };
            if valid {
                end = idx + ch.len_utf8();
            } else {
                break;
            }
        }
        if end == 0 {
            return None;
        }
        let name = &rest[..end];
        self.pos += end;
        Some(name.into())
    }

    fn parse_union(&mut self) -> TypeExpr {
        if self.depth > 24 {
            return TypeExpr::UnsupportedDts;
        }
        self.depth += 1;
        let _ = self.eat_char('|');
        let first = self.parse_intersection();
        let mut items = vec![first];
        while self.eat_char('|') {
            items.push(self.parse_intersection());
        }
        self.depth -= 1;
        if items.len() == 1 {
            items.pop().unwrap_or(TypeExpr::Any)
        } else {
            TypeExpr::Union(items)
        }
    }

    fn parse_intersection(&mut self) -> TypeExpr {
        let _ = self.eat_char('&');
        let first = self.parse_prefix();
        let mut items = vec![first];
        while self.eat_char('&') {
            items.push(self.parse_prefix());
        }
        if items.len() == 1 {
            items.pop().unwrap_or(TypeExpr::Any)
        } else {
            TypeExpr::Intersection(items)
        }
    }

    fn parse_prefix(&mut self) -> TypeExpr {
        self.skip_ws();
        if self.eat_str("...") {
            let inner = self.parse_prefix();
            return TypeExpr::Array(Box::new(inner));
        }
        if self.eat_char('?') {
            let inner = self.parse_prefix();
            return TypeExpr::Union(vec![inner, TypeExpr::Null]);
        }
        if self.eat_char('!') {
            return self.parse_prefix();
        }
        if self.eat_word("keyof") {
            let inner = self.parse_prefix();
            return TypeExpr::KeyOf(Box::new(inner));
        }
        if self.eat_word("readonly") {
            let inner = self.parse_prefix();
            return TypeExpr::Readonly(Box::new(inner));
        }
        if self.eat_word("typeof") {
            let _ = self.parse_qualified_name();
            return TypeExpr::UnsupportedDts;
        }
        self.parse_postfix()
    }

    fn parse_postfix(&mut self) -> TypeExpr {
        let mut base = self.parse_primary();
        loop {
            self.skip_ws();
            if self.eat_str("[]") {
                base = TypeExpr::Array(Box::new(base));
                continue;
            }
            if self.eat_char('[') {
                let idx = self.parse_union();
                let _ = self.eat_char(']');
                base = TypeExpr::IndexedAccess(Box::new(base), Box::new(idx));
                continue;
            }
            break;
        }
        base
    }

    fn parse_primary(&mut self) -> TypeExpr {
        let Some(ch) = self.peek_char() else {
            return TypeExpr::Any;
        };

        match ch {
            '*' => {
                self.pos += 1;
                TypeExpr::Any
            }
            '`' => {
                self.skip_template_literal();
                TypeExpr::UnsupportedDts
            }
            '"' | '\'' => self.parse_string_lit(ch),
            '-' | '0'..='9' => self.parse_number_lit(),
            '(' => self.parse_paren_or_fn(),
            '[' => self.parse_tuple(),
            '{' => self.parse_object(),
            _ => self.parse_named_or_keyword(),
        }
    }

    fn skip_template_literal(&mut self) {
        self.skip_ws();
        if !self.rest().starts_with('`') {
            return;
        }
        self.pos += 1;
        let mut escaped = false;
        while self.pos < self.src.len() {
            let ch = self.rest().chars().next().unwrap_or('`');
            self.pos += ch.len_utf8();
            if escaped {
                escaped = false;
            } else if ch == '\\' {
                escaped = true;
            } else if ch == '`' {
                break;
            }
        }
    }

    fn parse_string_lit(&mut self, quote: char) -> TypeExpr {
        self.pos += quote.len_utf8();
        let mut out = String::new();
        let mut escaped = false;
        while self.pos < self.src.len() {
            let Some(ch) = self.rest().chars().next() else {
                break;
            };
            self.pos += ch.len_utf8();
            if escaped {
                out.push(ch);
                escaped = false;
            } else if ch == '\\' {
                escaped = true;
            } else if ch == quote {
                break;
            } else {
                out.push(ch);
            }
        }
        TypeExpr::StringLit(out.into_boxed_str())
    }

    fn parse_number_lit(&mut self) -> TypeExpr {
        let start = self.pos;
        if self.rest().starts_with('-') {
            self.pos += 1;
        }
        while self.pos < self.src.len() {
            let ch = self.src.as_bytes()[self.pos];
            if ch.is_ascii_digit() || ch == b'.' {
                self.pos += 1;
            } else {
                break;
            }
        }
        let s = &self.src[start..self.pos];
        if let Ok(n) = s.parse::<f64>() {
            let norm = if n == 0.0 {
                0.0f64.to_bits()
            } else {
                n.to_bits()
            };
            TypeExpr::NumberLit(norm)
        } else {
            TypeExpr::Number
        }
    }

    fn parse_paren_or_fn(&mut self) -> TypeExpr {
        let saved = self.pos;
        if let Some(fn_ty) = self.try_parse_fn_type() {
            return fn_ty;
        }
        self.pos = saved;
        let _ = self.eat_char('(');
        let inner = self.parse_union();
        let _ = self.eat_char(')');
        inner
    }

    fn try_parse_fn_type(&mut self) -> Option<TypeExpr> {
        if !self.eat_char('(') {
            return None;
        }
        let mut params = Vec::new();
        self.skip_ws();
        if !self.eat_char(')') {
            loop {
                self.skip_ws();
                let is_rest = self.eat_str("...");
                let name = self.parse_ident()?;
                let optional = self.eat_char('?');
                if !self.eat_char(':') {
                    return None;
                }
                let ty = self.parse_union();
                params.push(TypeExprParam {
                    name,
                    ty,
                    optional,
                    is_rest,
                });
                if !self.eat_char(',') {
                    break;
                }
                if self.peek_char() == Some(')') {
                    break;
                }
            }
            if !self.eat_char(')') {
                return None;
            }
        }
        if !self.eat_str("=>") {
            return None;
        }
        let ret = self.parse_union();
        Some(TypeExpr::Function(TypeExprFnSig {
            params,
            ret: Box::new(ret),
        }))
    }

    fn parse_tuple(&mut self) -> TypeExpr {
        let _ = self.eat_char('[');
        let mut items = Vec::new();
        self.skip_ws();
        if !self.eat_char(']') {
            loop {
                self.skip_ws();
                if self.peek_char() == Some(']') {
                    let _ = self.eat_char(']');
                    break;
                }
                items.push(self.parse_union());
                if !self.eat_char(',') {
                    let _ = self.eat_char(']');
                    break;
                }
            }
        }
        TypeExpr::Tuple(items)
    }

    fn parse_object(&mut self) -> TypeExpr {
        let _ = self.eat_char('{');
        let mut props = Vec::new();
        let mut index_sig = None;
        let mut unsupported = false;

        loop {
            self.skip_ws();
            if self.pos >= self.src.len() || self.eat_char('}') {
                break;
            }
            if self.eat_char(',') || self.eat_char(';') {
                continue;
            }
            let readonly = self.eat_word("readonly");
            if self.eat_char('[') {
                let _key_name = self.parse_ident();
                self.skip_ws();
                if self.eat_word("in") {
                    unsupported = true;
                    let mut depth = 1usize;
                    while self.pos < self.src.len() && depth > 0 {
                        let ch = self.src.as_bytes()[self.pos];
                        self.pos += 1;
                        if ch == b'{' {
                            depth += 1;
                        } else if ch == b'}' {
                            depth -= 1;
                        }
                    }
                    break;
                }
                let _ = self.eat_char(':');
                let _key_ty = self.parse_union();
                let _ = self.eat_char(']');
                let _ = self.eat_char(':');
                let val_ty = self.parse_union();
                index_sig = Some(Box::new(val_ty));
                continue;
            }

            let name = match self.peek_char() {
                Some(q @ ('"' | '\'')) => match self.parse_string_lit(q) {
                    TypeExpr::StringLit(s) => s,
                    _ => break,
                },
                _ => match self.parse_ident() {
                    Some(n) => n,
                    None => {
                        self.pos += 1;
                        continue;
                    }
                },
            };
            let optional = self.eat_char('?');
            if !self.eat_char(':') {
                if self.eat_char(',') || self.eat_char(';') || self.peek_char() == Some('}') {
                    props.push(TypeExprProp {
                        name,
                        ty: TypeExpr::Any,
                        optional,
                        readonly,
                    });
                    continue;
                }
                break;
            }
            let ty = self.parse_union();
            props.push(TypeExprProp {
                name,
                ty,
                optional,
                readonly,
            });
        }

        if unsupported {
            TypeExpr::UnsupportedDts
        } else {
            TypeExpr::Object {
                props,
                index_sig,
                ctor_sig: None,
            }
        }
    }

    fn parse_qualified_name(&mut self) -> Option<Box<str>> {
        let mut name = self.parse_ident()?.into_string();
        while self.rest().starts_with('.') && !self.rest().starts_with(".<") {
            self.pos += 1;
            if let Some(part) = self.parse_ident() {
                name.push('.');
                name.push_str(&part);
            } else {
                break;
            }
        }
        Some(name.into_boxed_str())
    }

    fn parse_type_args(&mut self) -> Vec<TypeExpr> {
        let _ = self.eat_str(".<");
        if self.src[..self.pos].ends_with('<') {
            self.pos -= 1;
        }
        if !self.eat_char('<') {
            return Vec::new();
        }
        let mut args = Vec::new();
        self.skip_ws();
        if !self.eat_char('>') {
            loop {
                self.skip_ws();
                if self.peek_char() == Some('>') {
                    let _ = self.eat_char('>');
                    break;
                }
                args.push(self.parse_union());
                if !self.eat_char(',') {
                    let _ = self.eat_char('>');
                    break;
                }
            }
        }
        args
    }

    fn parse_named_or_keyword(&mut self) -> TypeExpr {
        let Some(name) = self.parse_qualified_name() else {
            return TypeExpr::Any;
        };

        self.skip_ws();
        let has_args = self.rest().starts_with('<') || self.rest().starts_with(".<");
        let args = if has_args {
            if self.eat_str(".<") {
                let mut a = Vec::new();
                if !self.eat_char('>') {
                    loop {
                        a.push(self.parse_union());
                        if !self.eat_char(',') {
                            let _ = self.eat_char('>');
                            break;
                        }
                    }
                }
                a
            } else {
                self.parse_type_args()
            }
        } else {
            Vec::new()
        };

        match name.as_ref() {
            "number" | "Number" => TypeExpr::Number,
            "string" | "String" => TypeExpr::String,
            "boolean" | "Boolean" => TypeExpr::Boolean,
            "bigint" | "BigInt" => TypeExpr::BigInt,
            "symbol" | "Symbol" => TypeExpr::Symbol,
            "null" => TypeExpr::Null,
            "undefined" => TypeExpr::Undefined,
            "void" => TypeExpr::Void,
            "never" => TypeExpr::Never,
            "unknown" => TypeExpr::Unknown,
            "any" => TypeExpr::Any,
            "object" | "Object" => TypeExpr::ObjectKind,
            "true" => TypeExpr::BoolLit(true),
            "false" => TypeExpr::BoolLit(false),
            "Array" | "ReadonlyArray" => {
                let elem = args.into_iter().next().unwrap_or(TypeExpr::Any);
                TypeExpr::Array(Box::new(elem))
            }
            "Promise" => {
                let inner = args.into_iter().next().unwrap_or(TypeExpr::Any);
                TypeExpr::Promise(Box::new(inner))
            }
            "Set" => {
                let elem = args.into_iter().next().unwrap_or(TypeExpr::Any);
                TypeExpr::Set(Box::new(elem))
            }
            "Map" => {
                let mut it = args.into_iter();
                let k = it.next().unwrap_or(TypeExpr::Any);
                let v = it.next().unwrap_or(TypeExpr::Any);
                TypeExpr::Map(Box::new(k), Box::new(v))
            }
            "Record" => {
                let mut it = args.into_iter();
                let k = it.next().unwrap_or(TypeExpr::String);
                let v = it.next().unwrap_or(TypeExpr::Any);
                TypeExpr::Record(Box::new(k), Box::new(v))
            }
            "Partial" => {
                let inner = args.into_iter().next().unwrap_or(TypeExpr::Any);
                TypeExpr::Partial(Box::new(inner))
            }
            "Required" => {
                let inner = args.into_iter().next().unwrap_or(TypeExpr::Any);
                TypeExpr::Required(Box::new(inner))
            }
            "Readonly" => {
                let inner = args.into_iter().next().unwrap_or(TypeExpr::Any);
                TypeExpr::Readonly(Box::new(inner))
            }
            "Pick" => {
                let mut it = args.into_iter();
                let t = it.next().unwrap_or(TypeExpr::Any);
                let k = it.next().unwrap_or(TypeExpr::Never);
                TypeExpr::Pick(Box::new(t), Box::new(k))
            }
            "Omit" => {
                let mut it = args.into_iter();
                let t = it.next().unwrap_or(TypeExpr::Any);
                let k = it.next().unwrap_or(TypeExpr::Never);
                TypeExpr::Omit(Box::new(t), Box::new(k))
            }
            _ => TypeExpr::Named { name, args },
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parse_jsdoc_tags_and_typedef() {
        let block = "/**\n * Greets a user.\n * @param {User} user\n * @param {string} [prefix='hi']\n * @returns {string}\n * @deprecated Use greetV2\n */";
        let parsed = parse_jsdoc_block(block).expect("should parse");
        assert_eq!(parsed.info.summary.as_deref(), Some("Greets a user."));
        assert_eq!(parsed.info.params.len(), 2);
        assert_eq!(parsed.info.params[0].name.as_ref(), "user");
        assert!(!parsed.info.params[0].optional);
        assert_eq!(parsed.info.params[1].name.as_ref(), "prefix");
        assert!(parsed.info.params[1].optional);
        assert_eq!(parsed.info.returns, Some(TypeExpr::String));
        assert_eq!(parsed.info.deprecated.as_deref(), Some("Use greetV2"));

        let td = "/**\n * @typedef {Object} User\n * @property {string} name\n * @property {number} [age]\n */";
        let parsed_td = parse_jsdoc_block(td).expect("should parse typedef");
        assert_eq!(parsed_td.typedefs.len(), 1);
        assert_eq!(parsed_td.typedefs[0].name.as_ref(), "User");
        assert!(matches!(
            &parsed_td.typedefs[0].ty,
            TypeExpr::Object { props, .. } if props.len() == 2 && props[1].optional
        ));
    }

    #[test]
    fn parse_type_expr_forms() {
        assert_eq!(parse_type_expr("number"), TypeExpr::Number);
        assert_eq!(
            parse_type_expr("?string"),
            TypeExpr::Union(vec![TypeExpr::String, TypeExpr::Null])
        );
        assert_eq!(
            parse_type_expr("Array.<number>"),
            TypeExpr::Array(Box::new(TypeExpr::Number))
        );
        assert_eq!(
            parse_type_expr("string[]"),
            TypeExpr::Array(Box::new(TypeExpr::String))
        );
        assert_eq!(
            parse_type_expr("keyof User"),
            TypeExpr::KeyOf(Box::new(TypeExpr::Named {
                name: "User".into(),
                args: Vec::new()
            }))
        );
        assert_eq!(
            parse_type_expr("User['name']"),
            TypeExpr::IndexedAccess(
                Box::new(TypeExpr::Named {
                    name: "User".into(),
                    args: Vec::new()
                }),
                Box::new(TypeExpr::StringLit("name".into()))
            )
        );
        assert_eq!(
            parse_type_expr("T extends string ? number : boolean"),
            TypeExpr::UnsupportedDts
        );
        assert_eq!(
            parse_type_expr("{ [K in keyof T]: T[K] }"),
            TypeExpr::UnsupportedDts
        );
    }

    #[test]
    fn parse_multiline_param_and_rest_param() {
        let block = "/**\n * @param {{\n *   a: number,\n *   b: string\n * }} opts\n * @param {...number} nums\n */";
        let parsed = parse_jsdoc_block(block).expect("should parse");
        assert_eq!(parsed.info.params.len(), 2);
        assert_eq!(parsed.info.params[0].name.as_ref(), "opts");
        assert!(!parsed.info.params[0].is_rest);
        assert!(matches!(
            &parsed.info.params[0].ty,
            Some(TypeExpr::Object { props, .. }) if props.len() == 2
        ));
        assert_eq!(parsed.info.params[1].name.as_ref(), "nums");
        assert!(parsed.info.params[1].is_rest);
        assert_eq!(parsed.info.params[1].ty, Some(TypeExpr::Number));
    }
}
