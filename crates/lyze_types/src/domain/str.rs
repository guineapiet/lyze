use super::num::{Bound, NanState, NumDomain};

pub const CHAR_LOWER: u8 = 1 << 0;
pub const CHAR_UPPER: u8 = 1 << 1;
pub const CHAR_DIGIT: u8 = 1 << 2;
pub const CHAR_IDENT_EXTRA: u8 = 1 << 3;
pub const CHAR_ASCII_OTHER: u8 = 1 << 4;
pub const CHAR_NON_ASCII: u8 = 1 << 5;
pub const CHAR_ALL: u8 = 0x3F;

pub(super) const MAX_AFFIX: usize = 64;
const MAX_CONTAINS: usize = 4;
const MAX_EXCLUDES_LIT: usize = 8;
const MAX_EXCLUDES_SUB: usize = 4;

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct StrDomain {
    pub len: NumDomain,
    pub prefix: Box<str>,
    pub suffix: Box<str>,
    pub contains: Vec<Box<str>>,
    pub excludes_lit: Vec<Box<str>>,
    pub excludes_sub: Vec<Box<str>>,
    pub charset: u8,
}

impl StrDomain {
    pub fn top() -> Self {
        Self {
            len: NumDomain::non_negative_int(),
            prefix: "".into(),
            suffix: "".into(),
            contains: Vec::new(),
            excludes_lit: Vec::new(),
            excludes_sub: Vec::new(),
            charset: CHAR_ALL,
        }
    }

    pub fn from_literal(s: &str) -> Self {
        let len_units = s.encode_utf16().count() as f64;
        let prefix = truncate_prefix(s, MAX_AFFIX);
        let suffix = truncate_suffix(s, MAX_AFFIX);
        let mut d = Self {
            len: NumDomain::singleton(len_units),
            prefix,
            suffix,
            contains: Vec::new(),
            excludes_lit: Vec::new(),
            excludes_sub: Vec::new(),
            charset: classify_str(s),
        };
        d.normalize();
        d
    }

    pub fn non_empty() -> Self {
        let mut d = Self::top();
        d.len = NumDomain::range(
            Bound::finite(1.0, true),
            Bound::pos_inf(false),
            true,
            NanState::Absent,
        );
        d.normalize();
        d
    }

    pub fn normalize(&mut self) {
        self.len = self.len.intersect(&NumDomain::non_negative_int());
        self.len.is_int = true;
        self.len.nan = NanState::Absent;
        self.len.normalize();

        let min_affix_len = self
            .prefix
            .encode_utf16()
            .count()
            .max(self.suffix.encode_utf16().count());
        if min_affix_len > 0 {
            let min_dom = NumDomain::range(
                Bound::finite(min_affix_len as f64, true),
                Bound::pos_inf(false),
                true,
                NanState::Absent,
            );
            self.len = self.len.intersect(&min_dom);
        }

        if self.prefix.len() > MAX_AFFIX {
            self.prefix = truncate_prefix(&self.prefix, MAX_AFFIX);
        }
        if self.suffix.len() > MAX_AFFIX {
            self.suffix = truncate_suffix(&self.suffix, MAX_AFFIX);
        }

        self.contains.retain(|s| !s.is_empty());
        self.contains.sort();
        self.contains.dedup();
        self.contains.truncate(MAX_CONTAINS);

        self.excludes_lit.sort();
        self.excludes_lit.dedup();
        self.excludes_lit.truncate(MAX_EXCLUDES_LIT);

        self.excludes_sub.retain(|s| !s.is_empty());
        self.excludes_sub.sort();
        self.excludes_sub.dedup();
        self.excludes_sub.truncate(MAX_EXCLUDES_SUB);

        if self.charset == 0 && !self.len.contains_finite(0.0) {
            self.charset = CHAR_ALL;
        }
    }

    pub fn is_bottom(&self) -> bool {
        if self.len.is_bottom() {
            return true;
        }
        if let Some(s) = self.singleton_str()
            && self.excludes_lit.iter().any(|e| &**e == s)
        {
            return true;
        }
        for sub in &self.excludes_sub {
            if self.prefix.contains(&**sub) || self.suffix.contains(&**sub) {
                return true;
            }
            if self.contains.iter().any(|c| c.contains(&**sub)) {
                return true;
            }
        }
        false
    }

    pub fn is_top(&self) -> bool {
        self.prefix.is_empty()
            && self.suffix.is_empty()
            && self.contains.is_empty()
            && self.excludes_lit.is_empty()
            && self.excludes_sub.is_empty()
            && self.charset == CHAR_ALL
            && self.len == NumDomain::non_negative_int()
    }

    pub fn singleton_str(&self) -> Option<&str> {
        if let Some(bits) = self.len.singleton_f64() {
            let k = f64::from_bits(bits);
            if k == 0.0 {
                return Some("");
            }
            if k.is_finite() && k.fract() == 0.0 && k >= 0.0 {
                let ku = k as usize;
                if self.prefix.encode_utf16().count() == ku {
                    return Some(&self.prefix);
                }
                if self.suffix.encode_utf16().count() == ku {
                    return Some(&self.suffix);
                }
            }
        }
        None
    }

    pub fn union(&self, other: &Self) -> Self {
        let len = self.len.union(&other.len);
        let prefix = common_prefix(&self.prefix, &other.prefix).into();
        let suffix = common_suffix(&self.suffix, &other.suffix).into();
        let contains: Vec<Box<str>> = self
            .contains
            .iter()
            .filter(|c| other.contains.contains(*c))
            .cloned()
            .collect();
        let excludes_lit: Vec<Box<str>> = self
            .excludes_lit
            .iter()
            .filter(|c| other.excludes_lit.contains(*c))
            .cloned()
            .collect();
        let excludes_sub: Vec<Box<str>> = self
            .excludes_sub
            .iter()
            .filter(|c| other.excludes_sub.contains(*c))
            .cloned()
            .collect();
        let charset = self.charset | other.charset;
        let mut d = Self {
            len,
            prefix,
            suffix,
            contains,
            excludes_lit,
            excludes_sub,
            charset,
        };
        d.normalize();
        d
    }

    pub fn intersect(&self, other: &Self) -> Self {
        let len = self.len.intersect(&other.len);
        let prefix = if other.prefix.starts_with(&*self.prefix) {
            other.prefix.clone()
        } else if self.prefix.starts_with(&*other.prefix) {
            self.prefix.clone()
        } else {
            return Self::bottom();
        };
        let suffix = if other.suffix.ends_with(&*self.suffix) {
            other.suffix.clone()
        } else if self.suffix.ends_with(&*other.suffix) {
            self.suffix.clone()
        } else {
            return Self::bottom();
        };
        let mut contains = self.contains.clone();
        contains.extend(other.contains.iter().cloned());
        let mut excludes_lit = self.excludes_lit.clone();
        excludes_lit.extend(other.excludes_lit.iter().cloned());
        let mut excludes_sub = self.excludes_sub.clone();
        excludes_sub.extend(other.excludes_sub.iter().cloned());
        let charset = self.charset & other.charset;
        let mut d = Self {
            len,
            prefix,
            suffix,
            contains,
            excludes_lit,
            excludes_sub,
            charset,
        };
        d.normalize();
        d
    }

    pub fn bottom() -> Self {
        Self {
            len: NumDomain::bottom(),
            prefix: "".into(),
            suffix: "".into(),
            contains: Vec::new(),
            excludes_lit: Vec::new(),
            excludes_sub: Vec::new(),
            charset: 0,
        }
    }

    pub fn is_subset(&self, other: &Self) -> bool {
        if self.is_bottom() {
            return true;
        }
        if other.is_bottom() {
            return false;
        }
        if !self.len.is_subset(&other.len) {
            return false;
        }
        if !self.prefix.starts_with(&*other.prefix) {
            return false;
        }
        if !self.suffix.ends_with(&*other.suffix) {
            return false;
        }
        if (self.charset & !other.charset) != 0 {
            return false;
        }
        for c in &other.contains {
            if !self.contains.contains(c)
                && !self.prefix.contains(&**c)
                && !self.suffix.contains(&**c)
            {
                return false;
            }
        }
        for e in &other.excludes_sub {
            if !self.excludes_sub.contains(e) {
                return false;
            }
        }
        for e in &other.excludes_lit {
            if !self.excludes_lit.contains(e) {
                let len_excl = !self.len.contains_finite(e.encode_utf16().count() as f64);
                let pfx_excl = !e.starts_with(&*self.prefix) && !self.prefix.starts_with(&**e);
                let sfx_excl = !e.ends_with(&*self.suffix) && !self.suffix.ends_with(&**e);
                let cls_excl = (classify_str(e) & !self.charset) != 0;
                if !len_excl && !pfx_excl && !sfx_excl && !cls_excl {
                    return false;
                }
            }
        }
        true
    }

    pub fn is_disjoint(&self, other: &Self) -> bool {
        self.intersect(other).is_bottom()
    }

    pub fn widen(&self, other: &Self) -> Self {
        let mut d = self.union(other);
        if self.len != other.len {
            d.len = NumDomain::non_negative_int();
        }
        d.normalize();
        d
    }
    pub fn display(&self) -> String {
        if self.is_bottom() {
            return "never".to_string();
        }
        if let Some(s) = self.singleton_str() {
            return format!("\"{s}\"");
        }
        if !self.prefix.is_empty() && !self.suffix.is_empty() {
            return format!("`{}${{string}}{}`", self.prefix, self.suffix);
        }
        if !self.prefix.is_empty() {
            return format!("`{}${{string}}`", self.prefix);
        }
        if !self.suffix.is_empty() {
            return format!("`${{string}}{}`", self.suffix);
        }
        if self.charset == CHAR_DIGIT {
            if let Some(len_clause) = self.format_len_clause() {
                return format!("string (digits, {len_clause})");
            }
            return "string (digits)".to_string();
        }
        if self
            .len
            .min_bound()
            .is_some_and(|b| b.val.as_f64() >= 1.0 && b.inclusive)
            && self.charset == CHAR_ALL
        {
            return "string (!= \"\")".to_string();
        }
        if let Some(len_clause) = self.format_len_clause() {
            return format!("string ({len_clause})");
        }
        "string".to_string()
    }

    fn format_len_clause(&self) -> Option<String> {
        let lo = self.len.min_bound()?;
        let hi = self.len.max_bound()?;
        let lo_v = lo.val.as_f64();
        let hi_v = hi.val.as_f64();
        if lo_v == 0.0 && hi_v.is_infinite() {
            return None;
        }
        if hi_v.is_finite() {
            Some(format!("len {lo_v:.0}..{hi_v:.0}"))
        } else {
            Some(format!("len >= {lo_v:.0}"))
        }
    }
}

pub(super) fn truncate_prefix(s: &str, max_bytes: usize) -> Box<str> {
    if s.len() <= max_bytes {
        return s.into();
    }
    let mut end = max_bytes;
    while end > 0 && !s.is_char_boundary(end) {
        end -= 1;
    }
    s[..end].into()
}

pub(super) fn truncate_suffix(s: &str, max_bytes: usize) -> Box<str> {
    if s.len() <= max_bytes {
        return s.into();
    }
    let mut start = s.len() - max_bytes;
    while start < s.len() && !s.is_char_boundary(start) {
        start += 1;
    }
    s[start..].into()
}

fn common_prefix<'a>(a: &'a str, b: &'a str) -> &'a str {
    let mut end = 0;
    for (ca, cb) in a.chars().zip(b.chars()) {
        if ca == cb {
            end += ca.len_utf8();
        } else {
            break;
        }
    }
    &a[..end]
}

fn common_suffix<'a>(a: &'a str, b: &'a str) -> &'a str {
    let mut len = 0;
    for (ca, cb) in a.chars().rev().zip(b.chars().rev()) {
        if ca == cb {
            len += ca.len_utf8();
        } else {
            break;
        }
    }
    &a[a.len() - len..]
}

fn classify_char(c: char) -> u8 {
    if c.is_ascii_lowercase() {
        CHAR_LOWER
    } else if c.is_ascii_uppercase() {
        CHAR_UPPER
    } else if c.is_ascii_digit() {
        CHAR_DIGIT
    } else if c == '_' || c == '-' {
        CHAR_IDENT_EXTRA
    } else if c.is_ascii() {
        CHAR_ASCII_OTHER
    } else {
        CHAR_NON_ASCII
    }
}

fn classify_str(s: &str) -> u8 {
    s.chars().fold(0u8, |acc, c| acc | classify_char(c))
}
