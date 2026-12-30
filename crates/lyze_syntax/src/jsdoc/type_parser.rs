use super::{TypeExpr, TypeExprFnSig, TypeExprParam, TypeExprProp, resolve_builtin_type};

pub fn parse_type_expr(input: &str) -> TypeExpr {
    let mut parser = TypeParser::new(input);
    if let Some(pred) = parser.try_parse_type_predicate() {
        parser.skip_ws();
        if parser.pos < parser.src.len() {
            return TypeExpr::UnsupportedDts;
        }
        return pred;
    }
    let ty = parser.parse_union();
    parser.skip_ws();
    if parser.pos < parser.src.len() {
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
            this_ty: None,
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
        self.skip_ws();
        let is_module = self.rest().starts_with("module:");
        if is_module {
            self.pos += "module:".len();
        }
        let mut name = self.parse_ident()?.into_string();
        loop {
            let rest = self.rest();
            if rest.starts_with(".<") {
                break;
            }
            let sep = if rest.starts_with('.') {
                Some('.')
            } else if rest.starts_with('~') {
                Some('~')
            } else if rest.starts_with('#') {
                Some('#')
            } else if is_module && rest.starts_with('/') {
                Some('/')
            } else {
                None
            };
            let Some(ch) = sep else {
                break;
            };
            let saved = self.pos;
            self.pos += ch.len_utf8();
            if let Some(part) = self.parse_ident() {
                name.push(ch);
                name.push_str(&part);
            } else {
                self.pos = saved;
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

    fn try_parse_type_predicate(&mut self) -> Option<TypeExpr> {
        let saved = self.pos;
        let asserts = self.eat_word("asserts");
        let param = self.parse_ident()?;
        if self.eat_word("is") {
            let ty = self.parse_union();
            return Some(TypeExpr::TypePredicate {
                param,
                ty: Some(Box::new(ty)),
                asserts,
            });
        }
        if asserts {
            return Some(TypeExpr::TypePredicate {
                param,
                ty: None,
                asserts: true,
            });
        }
        self.pos = saved;
        None
    }

    fn parse_import_type(&mut self) -> Option<TypeExpr> {
        if !self.eat_char('(') {
            return None;
        }
        let quote = match self.peek_char() {
            Some(q @ ('"' | '\'')) => q,
            _ => return None,
        };
        let specifier = match self.parse_string_lit(quote) {
            TypeExpr::StringLit(s) => s,
            _ => return None,
        };
        if !self.eat_char(')') {
            return None;
        }
        let mut qualifier: Option<String> = None;
        while self.rest().starts_with('.') && !self.rest().starts_with(".<") {
            let saved = self.pos;
            self.pos += 1;
            if let Some(part) = self.parse_ident() {
                if let Some(ref mut q) = qualifier {
                    q.push('.');
                    q.push_str(&part);
                } else {
                    qualifier = Some(part.into_string());
                }
            } else {
                self.pos = saved;
                break;
            }
        }
        self.skip_ws();
        let args = if self.rest().starts_with('<') || self.rest().starts_with(".<") {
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
        Some(TypeExpr::Import {
            specifier,
            qualifier: qualifier.map(String::into_boxed_str),
            args,
        })
    }

    fn parse_named_or_keyword(&mut self) -> TypeExpr {
        let saved = self.pos;
        if self.eat_word("import")
            && self.peek_char() == Some('(')
            && let Some(imp) = self.parse_import_type()
        {
            return imp;
        }
        self.pos = saved;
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

        resolve_builtin_type(name, args)
    }
}
