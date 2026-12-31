use super::num::{Bound, BoundVal, CmpMask, NanState, NumDomain};
use super::str::{
    CHAR_ASCII_OTHER, CHAR_DIGIT, CHAR_IDENT_EXTRA, CHAR_LOWER, CHAR_NON_ASCII, CHAR_UPPER,
    MAX_AFFIX, StrDomain, truncate_prefix, truncate_suffix,
};

impl StrDomain {
    pub fn concat(&self, other: &Self) -> Self {
        let len = self.len.add(&other.len);
        let prefix = if self.singleton_str().is_some() {
            let combined = format!("{}{}", self.prefix, other.prefix);
            truncate_prefix(&combined, MAX_AFFIX)
        } else {
            self.prefix.clone()
        };
        let suffix = if other.singleton_str().is_some() {
            let combined = format!("{}{}", self.suffix, other.suffix);
            truncate_suffix(&combined, MAX_AFFIX)
        } else {
            other.suffix.clone()
        };
        let mut contains = self.contains.clone();
        contains.extend(other.contains.iter().cloned());
        let excludes_sub: Vec<Box<str>> = self
            .excludes_sub
            .iter()
            .filter(|sub| {
                other.excludes_sub.contains(*sub)
                    && !self.suffix.contains(&***sub)
                    && !other.prefix.contains(&***sub)
                    && !boundary_contains(&self.suffix, &other.prefix, sub)
            })
            .cloned()
            .collect();
        let charset = self.charset | other.charset;
        let mut d = Self {
            len,
            prefix,
            suffix,
            contains,
            excludes_lit: Vec::new(),
            excludes_sub,
            charset,
        };
        d.normalize();
        d
    }

    pub fn trim(&self) -> Self {
        if let Some(s) = self.singleton_str() {
            return Self::from_literal(s.trim());
        }
        let hi = self.len.max_bound().unwrap_or(Bound::pos_inf(false));
        let mut d = Self {
            len: NumDomain::range(Bound::finite(0.0, true), hi, true, NanState::Absent),
            prefix: "".into(),
            suffix: "".into(),
            contains: Vec::new(),
            excludes_lit: Vec::new(),
            excludes_sub: self.excludes_sub.clone(),
            charset: self.charset,
        };
        d.normalize();
        d
    }

    pub fn narrow_starts_with(&self, pfx: &str, truthy: bool) -> Self {
        let mut d = self.clone();
        if truthy {
            if pfx.starts_with(&*d.prefix) {
                d.prefix = truncate_prefix(pfx, MAX_AFFIX);
            } else if !d.prefix.starts_with(pfx) {
                return Self::bottom();
            }
            let min_dom = NumDomain::range(
                Bound::finite(pfx.encode_utf16().count() as f64, true),
                Bound::pos_inf(false),
                true,
                NanState::Absent,
            );
            d.len = d.len.intersect(&min_dom);
        }
        d.normalize();
        d
    }

    pub fn narrow_ends_with(&self, sfx: &str, truthy: bool) -> Self {
        let mut d = self.clone();
        if truthy {
            if sfx.ends_with(&*d.suffix) {
                d.suffix = truncate_suffix(sfx, MAX_AFFIX);
            } else if !d.suffix.ends_with(sfx) {
                return Self::bottom();
            }
            let min_dom = NumDomain::range(
                Bound::finite(sfx.encode_utf16().count() as f64, true),
                Bound::pos_inf(false),
                true,
                NanState::Absent,
            );
            d.len = d.len.intersect(&min_dom);
        }
        d.normalize();
        d
    }

    pub fn narrow_includes(&self, sub: &str, truthy: bool) -> Self {
        let mut d = self.clone();
        if sub.is_empty() {
            return if truthy { d } else { Self::bottom() };
        }
        if truthy {
            d.contains.push(sub.into());
            let min_dom = NumDomain::range(
                Bound::finite(sub.encode_utf16().count() as f64, true),
                Bound::pos_inf(false),
                true,
                NanState::Absent,
            );
            d.len = d.len.intersect(&min_dom);
        } else {
            d.excludes_sub.push(sub.into());
        }
        d.normalize();
        d
    }

    pub fn narrow_length_cmp(&self, mask: CmpMask, c: f64) -> Self {
        let mut d = self.clone();
        d.len = d.len.narrow_cmp(mask, c);
        d.normalize();
        d
    }

    pub fn narrow_exclude_lit(&self, lit: &str) -> Self {
        let mut d = self.clone();
        if lit.is_empty() {
            d.len = d.len.exclude_singleton(0.0);
        } else {
            d.excludes_lit.push(lit.into());
        }
        d.normalize();
        d
    }

    pub fn keep_truthy(&self) -> Self {
        self.narrow_length_cmp(CmpMask::gt(), 0.0)
    }

    pub fn narrow_regex_test(&self, pattern: &str, flags: &str, truthy: bool) -> Self {
        if !truthy || flags.contains('m') {
            return self.clone();
        }
        let Some(parsed) = parse_simple_anchored_regex(pattern) else {
            return self.clone();
        };
        self.intersect(&parsed)
    }

    pub fn to_number_domain(&self) -> NumDomain {
        if let Some(s) = self.singleton_str() {
            return super::str_num::str_literal_to_number_domain(s);
        }
        if self.charset == CHAR_DIGIT
            && let (Some(lo_b), Some(hi_b)) = (self.len.min_bound(), self.len.max_bound())
            && lo_b.val.is_finite()
            && lo_b.val.as_f64() >= 1.0
        {
            let is_single_digit =
                lo_b.val.as_f64() == 1.0 && hi_b.val.is_finite() && hi_b.val.as_f64() == 1.0;
            let min_val = if is_single_digit && self.excludes_lit.iter().any(|e| &**e == "0") {
                1.0
            } else {
                0.0
            };
            let max_bound = match hi_b.val {
                BoundVal::Finite(bits) => {
                    let max_len = f64::from_bits(bits);
                    if max_len <= 15.0 {
                        let max_val = 10f64.powi(max_len as i32) - 1.0;
                        Bound::finite(max_val, true)
                    } else if max_len < 309.0 {
                        Bound::pos_inf(false)
                    } else {
                        Bound::pos_inf(true)
                    }
                }
                _ => Bound::pos_inf(true),
            };
            return NumDomain::range(
                Bound::finite(min_val, true),
                max_bound,
                true,
                NanState::Absent,
            );
        }
        NumDomain::top_explicit_nan()
    }
}

fn boundary_contains(left_suffix: &str, right_prefix: &str, sub: &str) -> bool {
    if left_suffix.is_empty() || right_prefix.is_empty() {
        return false;
    }
    let combined = format!("{left_suffix}{right_prefix}");
    combined.contains(sub)
}

fn parse_simple_anchored_regex(pattern: &str) -> Option<StrDomain> {
    let inner = pattern.strip_prefix('^')?.strip_suffix('$')?;
    if let Some(rest) = inner.strip_prefix("[1-9]") {
        let (q_min, q_max) = if let Some(after) = rest.strip_prefix("\\d") {
            parse_quantifier(after)?
        } else if rest.is_empty() {
            (0, Some(0))
        } else {
            return None;
        };
        let min_len = (1 + q_min) as f64;
        let max_b = match q_max {
            Some(m) => Bound::finite((1 + m) as f64, true),
            None => Bound::pos_inf(false),
        };
        let mut d = StrDomain {
            len: NumDomain::range(Bound::finite(min_len, true), max_b, true, NanState::Absent),
            prefix: "".into(),
            suffix: "".into(),
            contains: Vec::new(),
            excludes_lit: vec!["0".into()],
            excludes_sub: vec!["..".into(), "/".into()],
            charset: CHAR_DIGIT,
        };
        d.normalize();
        return Some(d);
    }

    if let Some(after) = inner.strip_prefix("\\d") {
        let (q_min, q_max) = parse_quantifier(after)?;
        let max_b = match q_max {
            Some(m) => Bound::finite(m as f64, true),
            None => Bound::pos_inf(false),
        };
        let mut d = StrDomain {
            len: NumDomain::range(
                Bound::finite(q_min as f64, true),
                max_b,
                true,
                NanState::Absent,
            ),
            prefix: "".into(),
            suffix: "".into(),
            contains: Vec::new(),
            excludes_lit: Vec::new(),
            excludes_sub: vec!["..".into(), "/".into()],
            charset: CHAR_DIGIT,
        };
        d.normalize();
        return Some(d);
    }

    if let Some(rest) = inner.strip_prefix('[') {
        let close = rest.find(']')?;
        let class_body = &rest[..close];
        let after = &rest[close + 1..];
        let mask = parse_char_class(class_body)?;
        let (q_min, q_max) = parse_quantifier(after)?;
        let max_b = match q_max {
            Some(m) => Bound::finite(m as f64, true),
            None => Bound::pos_inf(false),
        };
        let mut excludes_sub = Vec::new();
        if (mask & (CHAR_ASCII_OTHER | CHAR_NON_ASCII)) == 0 {
            excludes_sub.push("..".into());
            excludes_sub.push("/".into());
        }
        let mut d = StrDomain {
            len: NumDomain::range(
                Bound::finite(q_min as f64, true),
                max_b,
                true,
                NanState::Absent,
            ),
            prefix: "".into(),
            suffix: "".into(),
            contains: Vec::new(),
            excludes_lit: Vec::new(),
            excludes_sub,
            charset: mask,
        };
        d.normalize();
        return Some(d);
    }

    None
}

fn parse_quantifier(s: &str) -> Option<(usize, Option<usize>)> {
    if s.is_empty() {
        return Some((1, Some(1)));
    }
    if s == "+" {
        return Some((1, None));
    }
    if s == "*" {
        return Some((0, None));
    }
    if s == "?" {
        return Some((0, Some(1)));
    }
    let body = s.strip_prefix('{')?.strip_suffix('}')?;
    if let Some((a, b)) = body.split_once(',') {
        let min_n = a.parse::<usize>().ok()?;
        let max_n = if b.is_empty() {
            None
        } else {
            Some(b.parse::<usize>().ok()?)
        };
        Some((min_n, max_n))
    } else {
        let n = body.parse::<usize>().ok()?;
        Some((n, Some(n)))
    }
}

fn parse_char_class(body: &str) -> Option<u8> {
    let mut mask = 0u8;
    let bytes = body.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if i + 2 < bytes.len() && bytes[i + 1] == b'-' {
            let lo = bytes[i];
            let hi = bytes[i + 2];
            if lo == b'a' && hi == b'z' {
                mask |= CHAR_LOWER;
            } else if lo == b'A' && hi == b'Z' {
                mask |= CHAR_UPPER;
            } else if lo == b'0' && hi == b'9' {
                mask |= CHAR_DIGIT;
            } else {
                return None;
            }
            i += 3;
        } else if bytes[i] == b'_' || bytes[i] == b'-' {
            mask |= CHAR_IDENT_EXTRA;
            i += 1;
        } else if bytes[i] == b'\\' && i + 1 < bytes.len() && bytes[i + 1] == b'd' {
            mask |= CHAR_DIGIT;
            i += 2;
        } else {
            return None;
        }
    }
    if mask == 0 { None } else { Some(mask) }
}
