use super::NumDomain;

pub(super) fn str_literal_to_number_domain(s: &str) -> NumDomain {
    let trimmed = s.trim_matches(is_js_whitespace);
    if trimmed.is_empty() {
        return NumDomain::singleton(0.0);
    }
    match parse_js_number_str(trimmed) {
        ParsedJsNum::Val(v) => NumDomain::singleton(v),
        ParsedJsNum::Overflow => NumDomain::top_explicit_nan(),
        ParsedJsNum::Invalid => NumDomain::explicit_nan(),
    }
}

enum ParsedJsNum {
    Val(f64),
    Overflow,
    Invalid,
}

fn is_js_whitespace(c: char) -> bool {
    c.is_ascii_whitespace()
        || matches!(
            c,
            '\u{00A0}'
                | '\u{FEFF}'
                | '\u{1680}'
                | '\u{2000}'..='\u{200A}'
                | '\u{2028}'
                | '\u{2029}'
                | '\u{202F}'
                | '\u{205F}'
                | '\u{3000}'
        )
}

fn parse_js_radix(digits: &str, radix: u32) -> ParsedJsNum {
    if digits.is_empty() {
        return ParsedJsNum::Invalid;
    }
    let mut acc = 0.0f64;
    let base = radix as f64;
    for ch in digits.chars() {
        let Some(d) = ch.to_digit(radix) else {
            return ParsedJsNum::Invalid;
        };
        acc = acc * base + d as f64;
    }
    if acc.is_finite() {
        ParsedJsNum::Val(acc)
    } else {
        ParsedJsNum::Overflow
    }
}

fn parse_js_number_str(s: &str) -> ParsedJsNum {
    match s {
        "Infinity" | "+Infinity" => return ParsedJsNum::Val(f64::INFINITY),
        "-Infinity" => return ParsedJsNum::Val(f64::NEG_INFINITY),
        _ => {}
    }
    if let Some(rest) = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")) {
        return parse_js_radix(rest, 16);
    }
    if let Some(rest) = s.strip_prefix("0b").or_else(|| s.strip_prefix("0B")) {
        return parse_js_radix(rest, 2);
    }
    if let Some(rest) = s.strip_prefix("0o").or_else(|| s.strip_prefix("0O")) {
        return parse_js_radix(rest, 8);
    }
    if !is_valid_js_decimal(s) {
        return ParsedJsNum::Invalid;
    }
    match s.parse::<f64>() {
        Ok(v) => ParsedJsNum::Val(v),
        Err(_) => ParsedJsNum::Invalid,
    }
}

fn is_valid_js_decimal(s: &str) -> bool {
    let bytes = s.as_bytes();
    let mut i = 0;
    if i < bytes.len() && matches!(bytes[i], b'+' | b'-') {
        i += 1;
    }
    let mut digits = 0usize;
    while i < bytes.len() && bytes[i].is_ascii_digit() {
        digits += 1;
        i += 1;
    }
    if i < bytes.len() && bytes[i] == b'.' {
        i += 1;
        while i < bytes.len() && bytes[i].is_ascii_digit() {
            digits += 1;
            i += 1;
        }
    }
    if digits == 0 {
        return false;
    }
    if i < bytes.len() && matches!(bytes[i], b'e' | b'E') {
        i += 1;
        if i < bytes.len() && matches!(bytes[i], b'+' | b'-') {
            i += 1;
        }
        let mut exp_digits = 0usize;
        while i < bytes.len() && bytes[i].is_ascii_digit() {
            exp_digits += 1;
            i += 1;
        }
        if exp_digits == 0 {
            return false;
        }
    }
    i == bytes.len()
}
