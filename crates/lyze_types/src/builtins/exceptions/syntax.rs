use crate::ty::{Ty, TypeId, TypeStore};

use super::RangeCheckResult;

pub(crate) fn check_string_normalize(arg_ty: TypeId, store: &TypeStore) -> RangeCheckResult {
    let valid = |s: &str| matches!(s, "NFC" | "NFD" | "NFKC" | "NFKD");
    match store.get(arg_ty) {
        Ty::Undefined => RangeCheckResult::NeverThrows,
        Ty::StringLiteral(s) => {
            if valid(s) {
                RangeCheckResult::NeverThrows
            } else {
                RangeCheckResult::AlwaysThrows {
                    err_name: "RangeError",
                    msg: "The normalization form should be one of NFC, NFD, NFKC, NFKD",
                }
            }
        }
        Ty::Union(ms) => {
            if ms.iter().all(|&m| {
                matches!(store.get(m), Ty::Undefined)
                    || matches!(store.get(m), Ty::StringLiteral(s) if valid(s))
            }) {
                RangeCheckResult::NeverThrows
            } else if ms
                .iter()
                .all(|&m| matches!(store.get(m), Ty::StringLiteral(s) if !valid(s)))
            {
                RangeCheckResult::AlwaysThrows {
                    err_name: "RangeError",
                    msg: "The normalization form should be one of NFC, NFD, NFKC, NFKD",
                }
            } else {
                RangeCheckResult::MayThrow("RangeError")
            }
        }
        _ => RangeCheckResult::MayThrow("RangeError"),
    }
}

pub(crate) fn check_base64_literal(s: &str) -> RangeCheckResult {
    let clean: Vec<u8> = s
        .bytes()
        .filter(|b| !matches!(b, b' ' | b'\t' | b'\n' | b'\r' | 0x0C))
        .collect();
    if clean.len() % 4 == 1 {
        return RangeCheckResult::AlwaysThrows {
            err_name: "SyntaxError",
            msg: "Invalid base64 string literal",
        };
    }
    let mut seen_pad = false;
    for b in clean {
        if b == b'=' {
            seen_pad = true;
            continue;
        }
        if seen_pad
            || !matches!(
                b,
                b'A'..=b'Z' | b'a'..=b'z' | b'0'..=b'9' | b'+' | b'/' | b'-' | b'_'
            )
        {
            return RangeCheckResult::AlwaysThrows {
                err_name: "SyntaxError",
                msg: "Invalid base64 string literal",
            };
        }
    }
    RangeCheckResult::NeverThrows
}

pub(crate) fn check_hex_literal(s: &str) -> RangeCheckResult {
    if !s.len().is_multiple_of(2) || !s.bytes().all(|b| b.is_ascii_hexdigit()) {
        RangeCheckResult::AlwaysThrows {
            err_name: "SyntaxError",
            msg: "Invalid hex string literal",
        }
    } else {
        RangeCheckResult::NeverThrows
    }
}

pub(crate) fn check_btoa_literal(s: &str) -> RangeCheckResult {
    if s.chars().any(|c| (c as u32) > 0xFF) {
        RangeCheckResult::AlwaysThrows {
            err_name: "InvalidCharacterError",
            msg: "btoa() string contains characters outside the Latin1 range",
        }
    } else {
        RangeCheckResult::NeverThrows
    }
}

pub(crate) fn check_uri_literal(s: &str) -> RangeCheckResult {
    let bytes = s.as_bytes();
    let mut decoded = Vec::with_capacity(bytes.len());
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'%' {
            if i + 2 >= bytes.len()
                || !bytes[i + 1].is_ascii_hexdigit()
                || !bytes[i + 2].is_ascii_hexdigit()
            {
                return RangeCheckResult::AlwaysThrows {
                    err_name: "URIError",
                    msg: "URI malformed",
                };
            }
            let hex = std::str::from_utf8(&bytes[i + 1..i + 3]).unwrap_or("");
            if let Ok(val) = u8::from_str_radix(hex, 16) {
                decoded.push(val);
            }
            i += 3;
        } else {
            decoded.push(bytes[i]);
            i += 1;
        }
    }
    if std::str::from_utf8(&decoded).is_err() {
        return RangeCheckResult::AlwaysThrows {
            err_name: "URIError",
            msg: "URI malformed",
        };
    }
    RangeCheckResult::NeverThrows
}

pub(crate) fn check_url_literal(s: &str) -> RangeCheckResult {
    let Some(pos) = s.find(':') else {
        return RangeCheckResult::AlwaysThrows {
            err_name: "TypeError",
            msg: "Invalid URL",
        };
    };
    let scheme = &s[..pos];
    let mut chars = scheme.chars();
    let valid_scheme = chars.next().is_some_and(|c| c.is_ascii_alphabetic())
        && chars.all(|c| c.is_ascii_alphanumeric() || matches!(c, '+' | '-' | '.'));
    if !valid_scheme {
        RangeCheckResult::AlwaysThrows {
            err_name: "TypeError",
            msg: "Invalid URL",
        }
    } else {
        RangeCheckResult::NeverThrows
    }
}

pub(crate) fn check_regexp_literal(pattern: Option<&str>, flags: Option<&str>) -> RangeCheckResult {
    if let Some(f) = flags {
        let mut seen = [false; 128];
        for b in f.bytes() {
            if !matches!(b, b'd' | b'g' | b'i' | b'm' | b's' | b'u' | b'v' | b'y')
                || seen[b as usize]
            {
                return RangeCheckResult::AlwaysThrows {
                    err_name: "SyntaxError",
                    msg: "Invalid regular expression flags",
                };
            }
            seen[b as usize] = true;
        }
    }
    if let Some(p) = pattern {
        let bytes = p.as_bytes();
        let mut i = 0;
        let mut in_class = false;
        let mut class_prev: Option<u8> = None;
        let mut class_dash_after: Option<u8> = None;
        let mut paren_depth: i32 = 0;
        while i < bytes.len() {
            let b = bytes[i];
            if b == b'\\' {
                if i + 1 >= bytes.len() {
                    return RangeCheckResult::AlwaysThrows {
                        err_name: "SyntaxError",
                        msg: "Invalid regular expression: trailing backslash",
                    };
                }
                let esc = bytes[i + 1];
                if in_class {
                    let is_char_set = matches!(esc, b'd' | b'D' | b'w' | b'W' | b's' | b'S');
                    if let Some(lo) = class_dash_after.take()
                        && !is_char_set
                        && lo > esc
                    {
                        return RangeCheckResult::AlwaysThrows {
                            err_name: "SyntaxError",
                            msg: "Invalid regular expression: range out of order in character class",
                        };
                    }
                    class_prev = if is_char_set { None } else { Some(esc) };
                }
                i += 2;
                continue;
            }
            if in_class {
                if b == b']' {
                    in_class = false;
                    class_prev = None;
                    class_dash_after = None;
                } else if b == b'-' && class_dash_after.is_none() && class_prev.is_some() {
                    class_dash_after = class_prev.take();
                } else if let Some(lo) = class_dash_after.take() {
                    if lo > b {
                        return RangeCheckResult::AlwaysThrows {
                            err_name: "SyntaxError",
                            msg: "Invalid regular expression: range out of order in character class",
                        };
                    }
                    class_prev = None;
                } else {
                    class_prev = Some(b);
                }
            } else if b == b'[' {
                in_class = true;
                class_prev = None;
                class_dash_after = None;
            } else if b == b'{' {
                let mut j = i + 1;
                let mut min_val: u64 = 0;
                let min_start = j;
                while j < bytes.len() && bytes[j].is_ascii_digit() {
                    min_val = min_val
                        .saturating_mul(10)
                        .saturating_add((bytes[j] - b'0') as u64);
                    j += 1;
                }
                if j > min_start && j < bytes.len() && bytes[j] == b',' {
                    j += 1;
                    let max_start = j;
                    let mut max_val: u64 = 0;
                    while j < bytes.len() && bytes[j].is_ascii_digit() {
                        max_val = max_val
                            .saturating_mul(10)
                            .saturating_add((bytes[j] - b'0') as u64);
                        j += 1;
                    }
                    if j > max_start && j < bytes.len() && bytes[j] == b'}' && min_val > max_val {
                        return RangeCheckResult::AlwaysThrows {
                            err_name: "SyntaxError",
                            msg: "Invalid regular expression: numbers out of order in {} quantifier",
                        };
                    }
                }
            } else if b == b'(' {
                paren_depth += 1;
            } else if b == b')' {
                paren_depth -= 1;
                if paren_depth < 0 {
                    return RangeCheckResult::AlwaysThrows {
                        err_name: "SyntaxError",
                        msg: "Invalid regular expression: unmatched ')'",
                    };
                }
            }
            i += 1;
        }
        if in_class || paren_depth != 0 {
            return RangeCheckResult::AlwaysThrows {
                err_name: "SyntaxError",
                msg: "Invalid regular expression: unclosed group or character class",
            };
        }
    }
    RangeCheckResult::NeverThrows
}

pub(crate) fn check_intl_locale_literal(s: &str) -> RangeCheckResult {
    if s.is_empty()
        || s.starts_with('-')
        || s.ends_with('-')
        || !s.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'-')
    {
        RangeCheckResult::AlwaysThrows {
            err_name: "RangeError",
            msg: "Incorrect locale information provided",
        }
    } else {
        RangeCheckResult::NeverThrows
    }
}

pub(crate) fn check_selector_literal(s: &str) -> RangeCheckResult {
    let trimmed = s.trim();
    if trimmed.is_empty() || trimmed.starts_with("[[") {
        return RangeCheckResult::AlwaysThrows {
            err_name: "SyntaxError",
            msg: "Invalid CSS selector",
        };
    }
    let mut bracket: i32 = 0;
    let mut paren: i32 = 0;
    for b in trimmed.bytes() {
        match b {
            b'[' => bracket += 1,
            b']' => {
                bracket -= 1;
                if bracket < 0 {
                    return RangeCheckResult::AlwaysThrows {
                        err_name: "SyntaxError",
                        msg: "Invalid CSS selector: unmatched ']'",
                    };
                }
            }
            b'(' => paren += 1,
            b')' => {
                paren -= 1;
                if paren < 0 {
                    return RangeCheckResult::AlwaysThrows {
                        err_name: "SyntaxError",
                        msg: "Invalid CSS selector: unmatched ')'",
                    };
                }
            }
            _ => {}
        }
    }
    if bracket != 0 || paren != 0 {
        RangeCheckResult::AlwaysThrows {
            err_name: "SyntaxError",
            msg: "Invalid CSS selector: unclosed delimiter",
        }
    } else {
        RangeCheckResult::NeverThrows
    }
}

struct JsonScanner<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> JsonScanner<'a> {
    fn skip_ws(&mut self) {
        while self.pos < self.bytes.len()
            && matches!(self.bytes[self.pos], b' ' | b'\t' | b'\n' | b'\r')
        {
            self.pos += 1;
        }
    }

    fn parse_value(&mut self) -> bool {
        self.skip_ws();
        let Some(&b) = self.bytes.get(self.pos) else {
            return false;
        };
        match b {
            b'{' => self.parse_object(),
            b'[' => self.parse_array(),
            b'"' => self.parse_string(),
            b't' => self.eat(b"true"),
            b'f' => self.eat(b"false"),
            b'n' => self.eat(b"null"),
            b'-' | b'0'..=b'9' => self.parse_number(),
            _ => false,
        }
    }

    fn eat(&mut self, lit: &[u8]) -> bool {
        if self.bytes[self.pos..].starts_with(lit) {
            self.pos += lit.len();
            true
        } else {
            false
        }
    }

    fn parse_string(&mut self) -> bool {
        self.pos += 1;
        while let Some(&b) = self.bytes.get(self.pos) {
            self.pos += 1;
            if b == b'"' {
                return true;
            }
            if b == b'\\' {
                let Some(&esc) = self.bytes.get(self.pos) else {
                    return false;
                };
                self.pos += 1;
                if esc == b'u' {
                    if self.pos + 4 > self.bytes.len()
                        || !self.bytes[self.pos..self.pos + 4]
                            .iter()
                            .all(|x| x.is_ascii_hexdigit())
                    {
                        return false;
                    }
                    self.pos += 4;
                } else if !matches!(esc, b'"' | b'\\' | b'/' | b'b' | b'f' | b'n' | b'r' | b't') {
                    return false;
                }
            } else if b < 0x20 {
                return false;
            }
        }
        false
    }

    fn parse_number(&mut self) -> bool {
        if self.bytes.get(self.pos) == Some(&b'-') {
            self.pos += 1;
        }
        let Some(&d) = self.bytes.get(self.pos) else {
            return false;
        };
        if d == b'0' {
            self.pos += 1;
        } else if d.is_ascii_digit() {
            while self.pos < self.bytes.len() && self.bytes[self.pos].is_ascii_digit() {
                self.pos += 1;
            }
        } else {
            return false;
        }
        if self.bytes.get(self.pos) == Some(&b'.') {
            self.pos += 1;
            let start = self.pos;
            while self.pos < self.bytes.len() && self.bytes[self.pos].is_ascii_digit() {
                self.pos += 1;
            }
            if self.pos == start {
                return false;
            }
        }
        if matches!(self.bytes.get(self.pos), Some(b'e' | b'E')) {
            self.pos += 1;
            if matches!(self.bytes.get(self.pos), Some(b'+' | b'-')) {
                self.pos += 1;
            }
            let start = self.pos;
            while self.pos < self.bytes.len() && self.bytes[self.pos].is_ascii_digit() {
                self.pos += 1;
            }
            if self.pos == start {
                return false;
            }
        }
        true
    }

    fn parse_array(&mut self) -> bool {
        self.pos += 1;
        self.skip_ws();
        if self.bytes.get(self.pos) == Some(&b']') {
            self.pos += 1;
            return true;
        }
        loop {
            if !self.parse_value() {
                return false;
            }
            self.skip_ws();
            match self.bytes.get(self.pos) {
                Some(b',') => self.pos += 1,
                Some(b']') => {
                    self.pos += 1;
                    return true;
                }
                _ => return false,
            }
        }
    }

    fn parse_object(&mut self) -> bool {
        self.pos += 1;
        self.skip_ws();
        if self.bytes.get(self.pos) == Some(&b'}') {
            self.pos += 1;
            return true;
        }
        loop {
            self.skip_ws();
            if self.bytes.get(self.pos) != Some(&b'"') || !self.parse_string() {
                return false;
            }
            self.skip_ws();
            if self.bytes.get(self.pos) != Some(&b':') {
                return false;
            }
            self.pos += 1;
            if !self.parse_value() {
                return false;
            }
            self.skip_ws();
            match self.bytes.get(self.pos) {
                Some(b',') => self.pos += 1,
                Some(b'}') => {
                    self.pos += 1;
                    return true;
                }
                _ => return false,
            }
        }
    }
}

pub(crate) fn check_json_parse_literal(s: &str) -> RangeCheckResult {
    let mut sc = JsonScanner {
        bytes: s.as_bytes(),
        pos: 0,
    };
    if sc.parse_value() {
        sc.skip_ws();
        if sc.pos == sc.bytes.len() {
            return RangeCheckResult::NeverThrows;
        }
    }
    RangeCheckResult::AlwaysThrows {
        err_name: "SyntaxError",
        msg: "Invalid JSON literal",
    }
}

pub(crate) fn check_json_raw_literal(s: &str) -> RangeCheckResult {
    let trimmed = s.trim();
    if trimmed.is_empty() || trimmed.starts_with('{') || trimmed.starts_with('[') {
        return RangeCheckResult::AlwaysThrows {
            err_name: "SyntaxError",
            msg: "JSON.rawJSON() requires a primitive JSON value",
        };
    }
    check_json_parse_literal(trimmed)
}

pub(crate) fn check_json_stringify_arg(arg_ty: TypeId, store: &TypeStore) -> RangeCheckResult {
    match store.get(arg_ty) {
        Ty::BigInt | Ty::RefinedBigInt(_) => RangeCheckResult::AlwaysThrows {
            err_name: "TypeError",
            msg: "Do not know how to serialize a BigInt",
        },
        Ty::Object(obj) => {
            let has_to_json = obj.properties.iter().any(|p| p.name.as_ref() == "toJSON");
            if !has_to_json
                && obj.properties.iter().any(|p| {
                    !p.optional && matches!(store.get(p.ty), Ty::BigInt | Ty::RefinedBigInt(_))
                })
            {
                RangeCheckResult::AlwaysThrows {
                    err_name: "TypeError",
                    msg: "Do not know how to serialize a BigInt property",
                }
            } else {
                RangeCheckResult::NeverThrows
            }
        }
        _ => RangeCheckResult::NeverThrows,
    }
}

fn is_provably_structured_cloneable(store: &TypeStore, ty: TypeId, depth: u8) -> bool {
    if depth > 6 {
        return false;
    }
    match store.get(ty) {
        Ty::Number
        | Ty::NumberLiteral(_)
        | Ty::RefinedNumber(_)
        | Ty::String
        | Ty::StringLiteral(_)
        | Ty::RefinedString(_)
        | Ty::Boolean
        | Ty::BoolLiteral(_)
        | Ty::BigInt
        | Ty::RefinedBigInt(_)
        | Ty::Null
        | Ty::Undefined => true,
        Ty::Array(elem) | Ty::Set(elem) => {
            is_provably_structured_cloneable(store, *elem, depth + 1)
        }
        Ty::Tuple(items) | Ty::Union(items) => items
            .iter()
            .all(|&t| is_provably_structured_cloneable(store, t, depth + 1)),
        Ty::Map(k, v) => {
            is_provably_structured_cloneable(store, *k, depth + 1)
                && is_provably_structured_cloneable(store, *v, depth + 1)
        }
        Ty::Object(o) => {
            if let Some(nom) = o.nominal {
                matches!(
                    store.nominal_name(nom),
                    "Date"
                        | "RegExp"
                        | "ArrayBuffer"
                        | "Int8Array"
                        | "Uint8Array"
                        | "Uint8ClampedArray"
                        | "Int16Array"
                        | "Uint16Array"
                        | "Int32Array"
                        | "Uint32Array"
                        | "Float16Array"
                        | "Float32Array"
                        | "Float64Array"
                        | "BigInt64Array"
                        | "BigUint64Array"
                        | "DataView"
                )
            } else {
                !o.open
                    && o.properties
                        .iter()
                        .all(|p| is_provably_structured_cloneable(store, p.ty, depth + 1))
            }
        }
        _ => false,
    }
}

pub(crate) fn check_structured_clone_arg(arg_ty: TypeId, store: &TypeStore) -> RangeCheckResult {
    match store.get(arg_ty) {
        Ty::Callable(_) | Ty::Symbol | Ty::RefinedSymbol(_) => RangeCheckResult::AlwaysThrows {
            err_name: "DataCloneError",
            msg: "Functions and symbols cannot be cloned by structuredClone()",
        },
        _ if is_provably_structured_cloneable(store, arg_ty, 0) => RangeCheckResult::NeverThrows,
        _ => RangeCheckResult::MayThrow("DataCloneError"),
    }
}
