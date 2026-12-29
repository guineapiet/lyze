use std::collections::HashSet;

use crate::span::TextSpan;

const MAX_DEPTH: usize = 64;

type SpecifierEntries = Vec<(Box<str>, Box<str>)>;
type SpecifierSpans = Vec<(TextSpan, TextSpan)>;

#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct ImportMapData {
    pub imports: SpecifierEntries,
    pub scopes: Vec<(Box<str>, SpecifierEntries)>,
    pub integrity: SpecifierEntries,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ImportMapSourceMap {
    pub import_spans: SpecifierSpans,
    pub scope_spans: Vec<(TextSpan, SpecifierSpans)>,
    pub integrity_spans: SpecifierSpans,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum ImportMapDiagnosticSeverity {
    Error,
    Warning,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ImportMapDiagnostic {
    pub severity: ImportMapDiagnosticSeverity,
    pub message: String,
    pub span: TextSpan,
}

impl ImportMapDiagnostic {
    pub fn offset_by(&self, base: u32) -> Self {
        Self {
            severity: self.severity,
            message: self.message.clone(),
            span: self.span.offset_by(base),
        }
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ImportMapParseResult {
    pub data: ImportMapData,
    pub source_map: ImportMapSourceMap,
    pub diagnostics: Vec<ImportMapDiagnostic>,
}

pub fn parse_importmap(raw_json: &str) -> ImportMapParseResult {
    let mut parser = Parser::new(raw_json);
    parser.parse_root();
    parser.result
}

struct Parser<'a> {
    input: &'a str,
    bytes: &'a [u8],
    pos: usize,
    depth: usize,
    syntax_error: bool,
    result: ImportMapParseResult,
}

impl<'a> Parser<'a> {
    fn new(input: &'a str) -> Self {
        Self {
            input,
            bytes: input.as_bytes(),
            pos: 0,
            depth: 0,
            syntax_error: false,
            result: ImportMapParseResult::default(),
        }
    }

    #[inline]
    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    #[inline]
    fn span(&self, start: usize, end: usize) -> TextSpan {
        TextSpan::new(to_u32(start), to_u32(end))
    }

    fn error(&mut self, message: impl Into<String>, span: TextSpan) {
        self.syntax_error = true;
        self.result.diagnostics.push(ImportMapDiagnostic {
            severity: ImportMapDiagnosticSeverity::Error,
            message: message.into(),
            span,
        });
    }

    fn structural_error(&mut self, message: impl Into<String>, span: TextSpan) {
        self.result.diagnostics.push(ImportMapDiagnostic {
            severity: ImportMapDiagnosticSeverity::Error,
            message: message.into(),
            span,
        });
    }

    fn warn(&mut self, message: impl Into<String>, span: TextSpan) {
        self.result.diagnostics.push(ImportMapDiagnostic {
            severity: ImportMapDiagnosticSeverity::Warning,
            message: message.into(),
            span,
        });
    }

    fn skip_ws(&mut self) {
        while let Some(b) = self.peek() {
            if matches!(b, b' ' | b'\t' | b'\n' | b'\r') {
                self.pos += 1;
            } else {
                break;
            }
        }
    }

    fn parse_root(&mut self) {
        self.skip_ws();
        let Some(b) = self.peek() else {
            self.error("Import map JSON is empty", self.span(0, self.bytes.len()));
            return;
        };

        if b == b'{' {
            self.parse_root_object();
        } else if let Some(span) = self.skip_value() {
            self.structural_error("Import map top-level value must be a JSON object", span);
        }

        if !self.syntax_error {
            self.skip_ws();
            if self.pos < self.bytes.len() {
                self.error(
                    "Unexpected trailing content after import map JSON",
                    self.span(self.pos, self.bytes.len()),
                );
            }
        }
    }

    fn parse_root_object(&mut self) {
        self.parse_object(|this, key, key_span| match key.as_str() {
            "imports" => {
                if this.peek() == Some(b'{') {
                    let (entries, spans) = this.parse_specifier_map("imports");
                    this.result.data.imports.extend(entries);
                    this.result.source_map.import_spans.extend(spans);
                } else if let Some(val_span) = this.skip_value() {
                    this.structural_error("`imports` value must be a JSON object", val_span);
                }
            }
            "scopes" => {
                if this.peek() == Some(b'{') {
                    this.parse_scopes_object();
                } else if let Some(val_span) = this.skip_value() {
                    this.structural_error("`scopes` value must be a JSON object", val_span);
                }
            }
            "integrity" => {
                if this.peek() == Some(b'{') {
                    this.parse_integrity_object();
                } else if let Some(val_span) = this.skip_value() {
                    this.structural_error("`integrity` value must be a JSON object", val_span);
                }
            }
            other => {
                this.warn(
                    format!("Unknown import map top-level key `{other}`"),
                    key_span,
                );
                let _ = this.skip_value();
            }
        });
    }

    fn parse_specifier_map(&mut self, context: &str) -> (SpecifierEntries, SpecifierSpans) {
        let mut entries = Vec::new();
        let mut spans = Vec::new();

        self.parse_object(|this, key, key_span| {
            let empty_key = key.is_empty();
            if empty_key {
                this.warn(
                    format!("Empty specifier key in `{context}` is ignored"),
                    key_span,
                );
            }

            if this.peek() == Some(b'"') {
                let Some((val, val_span)) = this.parse_string() else {
                    return;
                };
                if empty_key {
                    return;
                }
                if key.ends_with('/') && !val.ends_with('/') {
                    this.warn(
                        format!(
                            "Specifier key `{key}` ends with `/` so its address must also end with `/`"
                        ),
                        val_span,
                    );
                    return;
                }
                entries.push((key.into_boxed_str(), val.into_boxed_str()));
                spans.push((key_span, val_span));
            } else if let Some(val_span) = this.skip_value() {
                this.warn(
                    format!("Entry value for `{key}` in `{context}` must be a string"),
                    val_span,
                );
            }
        });

        (entries, spans)
    }

    fn parse_scopes_object(&mut self) {
        self.parse_object(|this, scope_key, scope_key_span| {
            if scope_key.is_empty() {
                this.warn("Empty scope key in `scopes` is ignored", scope_key_span);
            } else if !looks_url_like(&scope_key) {
                this.warn(
                    format!("Scope key `{scope_key}` does not look like a valid URL prefix"),
                    scope_key_span,
                );
            }

            if this.peek() == Some(b'{') {
                let (entries, entry_spans) = this.parse_specifier_map("scopes");
                this.result
                    .data
                    .scopes
                    .push((scope_key.into_boxed_str(), entries));
                this.result
                    .source_map
                    .scope_spans
                    .push((scope_key_span, entry_spans));
            } else if let Some(val_span) = this.skip_value() {
                this.structural_error(
                    format!("Scope `{scope_key}` value must be a JSON object"),
                    val_span,
                );
            }
        });
    }

    fn parse_integrity_object(&mut self) {
        self.parse_object(|this, key, key_span| {
            if this.peek() == Some(b'"') {
                let Some((val, val_span)) = this.parse_string() else {
                    return;
                };
                this.result
                    .data
                    .integrity
                    .push((key.into_boxed_str(), val.into_boxed_str()));
                this.result
                    .source_map
                    .integrity_spans
                    .push((key_span, val_span));
            } else if let Some(val_span) = this.skip_value() {
                this.warn(
                    format!("Integrity value for `{key}` must be a string"),
                    val_span,
                );
            }
        });
    }

    fn parse_object(&mut self, mut on_entry: impl FnMut(&mut Self, String, TextSpan)) {
        if self.depth >= MAX_DEPTH {
            self.error(
                "Maximum JSON nesting depth exceeded",
                self.span(self.pos, self.pos.saturating_add(1).min(self.bytes.len())),
            );
            return;
        }
        self.depth += 1;
        let open_pos = self.pos;
        self.pos += 1;

        let mut seen: HashSet<String> = HashSet::new();

        loop {
            self.skip_ws();
            match self.peek() {
                Some(b'}') => {
                    self.pos += 1;
                    break;
                }
                None => {
                    self.error(
                        "Unterminated JSON object; expected `}`",
                        self.span(open_pos, self.bytes.len()),
                    );
                    break;
                }
                Some(b'"') => {}
                Some(_) => {
                    self.error(
                        "Expected string key in JSON object",
                        self.span(self.pos, self.pos.saturating_add(1).min(self.bytes.len())),
                    );
                    break;
                }
            }

            let Some((key, key_span)) = self.parse_string() else {
                break;
            };
            if !seen.insert(key.clone()) {
                self.warn(format!("Duplicate key `{key}` in JSON object"), key_span);
            }

            self.skip_ws();
            if self.peek() != Some(b':') {
                self.error(
                    "Expected `:` after object key",
                    self.span(self.pos, self.pos.saturating_add(1).min(self.bytes.len())),
                );
                break;
            }
            self.pos += 1;

            self.skip_ws();
            if self.peek().is_none() {
                self.error("Expected value after `:`", self.span(self.pos, self.pos));
                break;
            }

            on_entry(self, key, key_span);
            if self.syntax_error {
                break;
            }

            self.skip_ws();
            match self.peek() {
                Some(b',') => {
                    self.pos += 1;
                    self.skip_ws();
                    if self.peek() == Some(b'}') {
                        self.error(
                            "Trailing comma in JSON object",
                            self.span(self.pos.saturating_sub(1), self.pos),
                        );
                        self.pos += 1;
                        break;
                    }
                }
                Some(b'}') => {
                    self.pos += 1;
                    break;
                }
                None => {
                    self.error(
                        "Unterminated JSON object; expected `,` or `}`",
                        self.span(open_pos, self.bytes.len()),
                    );
                    break;
                }
                Some(_) => {
                    self.error(
                        "Expected `,` or `}` in JSON object",
                        self.span(self.pos, self.pos.saturating_add(1).min(self.bytes.len())),
                    );
                    break;
                }
            }
        }

        self.depth -= 1;
    }

    fn skip_value(&mut self) -> Option<TextSpan> {
        self.skip_ws();
        let start = self.pos;
        let Some(b) = self.peek() else {
            self.error("Expected JSON value", self.span(start, start));
            return None;
        };

        match b {
            b'"' => self.parse_string().map(|(_, s)| s),
            b'{' => {
                if self.depth >= MAX_DEPTH {
                    self.error(
                        "Maximum JSON nesting depth exceeded",
                        self.span(start, start.saturating_add(1).min(self.bytes.len())),
                    );
                    return None;
                }
                self.parse_object(|this, _, _| {
                    let _ = this.skip_value();
                });
                Some(self.span(start, self.pos))
            }
            b'[' => self.skip_array(),
            b't' => self.expect_keyword(b"true"),
            b'f' => self.expect_keyword(b"false"),
            b'n' => self.expect_keyword(b"null"),
            b'-' | b'0'..=b'9' => self.parse_number(),
            _ => {
                let end = self.next_char_end(start);
                self.error(
                    format!("Unexpected character `{}`", &self.input[start..end]),
                    self.span(start, end),
                );
                None
            }
        }
    }

    fn skip_array(&mut self) -> Option<TextSpan> {
        if self.depth >= MAX_DEPTH {
            self.error(
                "Maximum JSON nesting depth exceeded",
                self.span(self.pos, self.pos.saturating_add(1).min(self.bytes.len())),
            );
            return None;
        }
        self.depth += 1;
        let open_pos = self.pos;
        self.pos += 1;

        loop {
            self.skip_ws();
            match self.peek() {
                Some(b']') => {
                    self.pos += 1;
                    break;
                }
                None => {
                    self.error(
                        "Unterminated JSON array; expected `]`",
                        self.span(open_pos, self.bytes.len()),
                    );
                    self.depth -= 1;
                    return None;
                }
                Some(_) => {}
            }

            if self.skip_value().is_none() || self.syntax_error {
                self.depth -= 1;
                return None;
            }

            self.skip_ws();
            match self.peek() {
                Some(b',') => {
                    self.pos += 1;
                    self.skip_ws();
                    if self.peek() == Some(b']') {
                        self.error(
                            "Trailing comma in JSON array",
                            self.span(self.pos.saturating_sub(1), self.pos),
                        );
                        self.pos += 1;
                        self.depth -= 1;
                        return None;
                    }
                }
                Some(b']') => {
                    self.pos += 1;
                    break;
                }
                None => {
                    self.error(
                        "Unterminated JSON array; expected `,` or `]`",
                        self.span(open_pos, self.bytes.len()),
                    );
                    self.depth -= 1;
                    return None;
                }
                Some(_) => {
                    self.error(
                        "Expected `,` or `]` in JSON array",
                        self.span(self.pos, self.pos.saturating_add(1).min(self.bytes.len())),
                    );
                    self.depth -= 1;
                    return None;
                }
            }
        }

        self.depth -= 1;
        Some(self.span(open_pos, self.pos))
    }

    fn expect_keyword(&mut self, kw: &[u8]) -> Option<TextSpan> {
        let start = self.pos;
        if self.bytes.get(start..start + kw.len()) == Some(kw) {
            self.pos += kw.len();
            Some(self.span(start, self.pos))
        } else {
            let end = self.next_char_end(start);
            self.error(
                format!(
                    "Invalid JSON literal; expected `{}`",
                    String::from_utf8_lossy(kw)
                ),
                self.span(start, end),
            );
            None
        }
    }

    fn parse_number(&mut self) -> Option<TextSpan> {
        let start = self.pos;
        if self.peek() == Some(b'-') {
            self.pos += 1;
        }
        match self.peek() {
            Some(b'0') => {
                self.pos += 1;
            }
            Some(b'1'..=b'9') => {
                self.pos += 1;
                while matches!(self.peek(), Some(b'0'..=b'9')) {
                    self.pos += 1;
                }
            }
            _ => {
                self.error(
                    "Invalid JSON number",
                    self.span(start, self.pos.max(start + 1).min(self.bytes.len())),
                );
                return None;
            }
        }
        if self.peek() == Some(b'.') {
            self.pos += 1;
            let frac_start = self.pos;
            while matches!(self.peek(), Some(b'0'..=b'9')) {
                self.pos += 1;
            }
            if self.pos == frac_start {
                self.error("Invalid JSON number fraction", self.span(start, self.pos));
                return None;
            }
        }
        if matches!(self.peek(), Some(b'e' | b'E')) {
            self.pos += 1;
            if matches!(self.peek(), Some(b'+' | b'-')) {
                self.pos += 1;
            }
            let exp_start = self.pos;
            while matches!(self.peek(), Some(b'0'..=b'9')) {
                self.pos += 1;
            }
            if self.pos == exp_start {
                self.error("Invalid JSON number exponent", self.span(start, self.pos));
                return None;
            }
        }
        Some(self.span(start, self.pos))
    }

    fn parse_string(&mut self) -> Option<(String, TextSpan)> {
        let start = self.pos;
        if self.peek() != Some(b'"') {
            return None;
        }
        self.pos += 1;
        let mut out = String::new();

        while let Some(b) = self.peek() {
            match b {
                b'"' => {
                    self.pos += 1;
                    return Some((out, self.span(start, self.pos)));
                }
                b'\\' => {
                    let esc_start = self.pos;
                    self.pos += 1;
                    let Some(esc) = self.peek() else {
                        self.error(
                            "Unterminated escape sequence in JSON string",
                            self.span(esc_start, self.pos),
                        );
                        return None;
                    };
                    self.pos += 1;
                    match esc {
                        b'"' => out.push('"'),
                        b'\\' => out.push('\\'),
                        b'/' => out.push('/'),
                        b'b' => out.push('\u{0008}'),
                        b'f' => out.push('\u{000C}'),
                        b'n' => out.push('\n'),
                        b'r' => out.push('\r'),
                        b't' => out.push('\t'),
                        b'u' => {
                            let code = self.parse_hex4(esc_start)?;
                            if (0xD800..=0xDBFF).contains(&code) {
                                if self.bytes.get(self.pos..self.pos + 2) == Some(b"\\u") {
                                    let low_esc_start = self.pos;
                                    self.pos += 2;
                                    let low = self.parse_hex4(low_esc_start)?;
                                    if (0xDC00..=0xDFFF).contains(&low) {
                                        let combined = 0x10000
                                            + (((u32::from(code) - 0xD800) << 10)
                                                | (u32::from(low) - 0xDC00));
                                        out.push(
                                            char::from_u32(combined)
                                                .unwrap_or(char::REPLACEMENT_CHARACTER),
                                        );
                                    } else {
                                        out.push(char::REPLACEMENT_CHARACTER);
                                    }
                                } else {
                                    out.push(char::REPLACEMENT_CHARACTER);
                                }
                            } else if let Some(ch) = char::from_u32(u32::from(code)) {
                                out.push(ch);
                            } else {
                                out.push(char::REPLACEMENT_CHARACTER);
                            }
                        }
                        _ => {
                            self.error(
                                "Invalid escape sequence in JSON string",
                                self.span(esc_start, self.pos),
                            );
                            return None;
                        }
                    }
                }
                0x00..=0x1F => {
                    self.error(
                        "Unescaped control character in JSON string",
                        self.span(self.pos, self.pos + 1),
                    );
                    return None;
                }
                0x20..=0x7F => {
                    out.push(b as char);
                    self.pos += 1;
                }
                _ => {
                    let Some(ch) = self.input.get(self.pos..).and_then(|s| s.chars().next()) else {
                        self.error("Invalid UTF-8 in JSON string", self.span(start, self.pos));
                        return None;
                    };
                    out.push(ch);
                    self.pos += ch.len_utf8();
                }
            }
        }

        self.error(
            "Unterminated JSON string literal",
            self.span(start, self.bytes.len()),
        );
        None
    }

    fn parse_hex4(&mut self, esc_start: usize) -> Option<u16> {
        let end = self.pos.saturating_add(4);
        let Some(slice) = self.bytes.get(self.pos..end) else {
            self.error(
                "Incomplete Unicode escape sequence in JSON string",
                self.span(esc_start, self.bytes.len()),
            );
            return None;
        };
        let mut value: u16 = 0;
        for &b in slice {
            let digit = match b {
                b'0'..=b'9' => b - b'0',
                b'a'..=b'f' => b - b'a' + 10,
                b'A'..=b'F' => b - b'A' + 10,
                _ => {
                    self.error(
                        "Invalid hex digit in Unicode escape sequence",
                        self.span(esc_start, end),
                    );
                    return None;
                }
            };
            value = (value << 4) | u16::from(digit);
        }
        self.pos = end;
        Some(value)
    }

    fn next_char_end(&self, start: usize) -> usize {
        self.input
            .get(start..)
            .and_then(|s| s.chars().next())
            .map_or(self.bytes.len(), |c| start + c.len_utf8())
    }
}

fn looks_url_like(key: &str) -> bool {
    if key.starts_with('/') || key.starts_with("./") || key.starts_with("../") {
        return true;
    }
    if key.contains("://") {
        return true;
    }
    let Some((scheme, _)) = key.split_once(':') else {
        return false;
    };
    let mut bytes = scheme.bytes();
    let Some(first) = bytes.next() else {
        return false;
    };
    first.is_ascii_alphabetic()
        && bytes.all(|b| b.is_ascii_alphanumeric() || matches!(b, b'+' | b'-' | b'.'))
}

#[inline]
fn to_u32(v: usize) -> u32 {
    u32::try_from(v).unwrap_or(u32::MAX)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn slice(s: &str, span: TextSpan) -> &str {
        &s[span.start as usize..span.end as usize]
    }

    #[test]
    fn parses_valid_full_importmap_with_exact_spans() {
        let json = r#"{
  "imports": {
    "lit": "https://esm.sh/lit@3",
    "pkg/": "./vendor/pkg/"
  },
  "scopes": {
    "/app/": {
      "lit": "./local/lit.js"
    }
  },
  "integrity": {
    "./local/lit.js": "sha384-abc123"
  }
}"#;
        let result = parse_importmap(json);
        assert!(result.diagnostics.is_empty(), "{:?}", result.diagnostics);

        assert_eq!(result.data.imports.len(), 2);
        assert_eq!(&*result.data.imports[0].0, "lit");
        assert_eq!(&*result.data.imports[0].1, "https://esm.sh/lit@3");
        assert_eq!(&*result.data.imports[1].0, "pkg/");
        assert_eq!(&*result.data.imports[1].1, "./vendor/pkg/");

        assert_eq!(slice(json, result.source_map.import_spans[0].0), "\"lit\"");
        assert_eq!(
            slice(json, result.source_map.import_spans[0].1),
            "\"https://esm.sh/lit@3\""
        );
        assert_eq!(slice(json, result.source_map.import_spans[1].0), "\"pkg/\"");
        assert_eq!(
            slice(json, result.source_map.import_spans[1].1),
            "\"./vendor/pkg/\""
        );

        assert_eq!(result.data.scopes.len(), 1);
        assert_eq!(&*result.data.scopes[0].0, "/app/");
        assert_eq!(result.data.scopes[0].1.len(), 1);
        assert_eq!(&*result.data.scopes[0].1[0].0, "lit");
        assert_eq!(&*result.data.scopes[0].1[0].1, "./local/lit.js");

        assert_eq!(slice(json, result.source_map.scope_spans[0].0), "\"/app/\"");
        assert_eq!(
            slice(json, result.source_map.scope_spans[0].1[0].0),
            "\"lit\""
        );
        assert_eq!(
            slice(json, result.source_map.scope_spans[0].1[0].1),
            "\"./local/lit.js\""
        );

        assert_eq!(result.data.integrity.len(), 1);
        assert_eq!(&*result.data.integrity[0].0, "./local/lit.js");
        assert_eq!(&*result.data.integrity[0].1, "sha384-abc123");
        assert_eq!(
            slice(json, result.source_map.integrity_spans[0].0),
            "\"./local/lit.js\""
        );
        assert_eq!(
            slice(json, result.source_map.integrity_spans[0].1),
            "\"sha384-abc123\""
        );
    }

    #[test]
    fn decodes_json_escapes_and_surrogate_pairs() {
        let json = r#"{"imports":{"a\nb\/c\"d\\e\t\b\f":"./\u0061\uD83D\uDE00.js"}}"#;
        let result = parse_importmap(json);
        assert!(result.diagnostics.is_empty(), "{:?}", result.diagnostics);
        assert_eq!(&*result.data.imports[0].0, "a\nb/c\"d\\e\t\u{0008}\u{000C}");
        assert_eq!(&*result.data.imports[0].1, "./a\u{1F600}.js");
    }

    #[test]
    fn invalid_and_truncated_json_emit_errors_without_panicking() {
        let cases = [
            "",
            "{ \"imports\": { \"a\": \"./a.js",
            "{ \"imports\": { \"a\": \"./a.js\" \"b\": \"./b.js\" } }",
            "{ \"imports\": { \"a\": \"./a.js\", } }",
            "{ \"imports\": {} } trailing",
            "{\"imports\": {\"a\": \"\\u12\"}}",
            "{\"imports\": {\"a\": 01}}",
            "{\"imports\": true}",
        ];
        for input in cases {
            let result = parse_importmap(input);
            assert!(
                result
                    .diagnostics
                    .iter()
                    .any(|d| d.severity == ImportMapDiagnosticSeverity::Error),
                "expected error for input: {input:?}, got {:?}",
                result.diagnostics
            );
        }
    }

    #[test]
    fn deeply_nested_brackets_hit_depth_cap_gracefully() {
        let nested_arrays = "[".repeat(200) + &"]".repeat(200);
        let result = parse_importmap(&nested_arrays);
        assert!(
            result
                .diagnostics
                .iter()
                .any(|d| d.severity == ImportMapDiagnosticSeverity::Error)
        );

        let nested_objects = "{\"a\":".repeat(200) + "1" + &"}".repeat(200);
        let result_obj = parse_importmap(&nested_objects);
        assert!(
            result_obj
                .diagnostics
                .iter()
                .any(|d| d.severity == ImportMapDiagnosticSeverity::Error)
        );
    }

    #[test]
    fn rejects_non_object_root_and_top_level_sections() {
        for root in ["[]", "\"str\"", "42", "null", "true"] {
            let result = parse_importmap(root);
            assert_eq!(
                result.diagnostics.len(),
                1,
                "{root}: {:?}",
                result.diagnostics
            );
            assert_eq!(
                result.diagnostics[0].severity,
                ImportMapDiagnosticSeverity::Error
            );
            assert_eq!(slice(root, result.diagnostics[0].span), root);
        }

        let sections = r#"{"imports":[],"scopes":"bad","integrity":123}"#;
        let result = parse_importmap(sections);
        assert_eq!(result.diagnostics.len(), 3, "{:?}", result.diagnostics);
        assert!(
            result
                .diagnostics
                .iter()
                .all(|d| d.severity == ImportMapDiagnosticSeverity::Error)
        );
        assert_eq!(slice(sections, result.diagnostics[0].span), "[]");
        assert_eq!(slice(sections, result.diagnostics[1].span), "\"bad\"");
        assert_eq!(slice(sections, result.diagnostics[2].span), "123");
    }

    #[test]
    fn warns_and_skips_trailing_slash_mismatch_and_empty_key() {
        let json =
            r#"{"imports":{"pkg/":"./vendor/pkg","":"./empty.js","ok":"./ok.js","bad":123}}"#;
        let result = parse_importmap(json);

        assert_eq!(result.data.imports.len(), 1);
        assert_eq!(&*result.data.imports[0].0, "ok");
        assert_eq!(&*result.data.imports[0].1, "./ok.js");

        assert_eq!(result.diagnostics.len(), 3, "{:?}", result.diagnostics);
        assert!(
            result
                .diagnostics
                .iter()
                .all(|d| d.severity == ImportMapDiagnosticSeverity::Warning)
        );
        assert_eq!(slice(json, result.diagnostics[0].span), "\"./vendor/pkg\"");
        assert_eq!(slice(json, result.diagnostics[1].span), "\"\"");
        assert_eq!(slice(json, result.diagnostics[2].span), "123");
    }

    #[test]
    fn warns_on_non_url_like_scope_keys_and_accepts_valid_prefixes() {
        let json = r#"{"scopes":{"bare-scope":{},"./rel/":{},"../up/":{},"https://cdn.example/":{},"file:///x/":{}}}"#;
        let result = parse_importmap(json);
        assert_eq!(result.diagnostics.len(), 1, "{:?}", result.diagnostics);
        assert_eq!(
            result.diagnostics[0].severity,
            ImportMapDiagnosticSeverity::Warning
        );
        assert_eq!(slice(json, result.diagnostics[0].span), "\"bare-scope\"");
    }

    #[test]
    fn warns_on_duplicate_keys_and_unknown_top_level_keys() {
        let json = r#"{"imports":{"lit":"./a.js","lit":"./b.js"},"extra":{"nested":[1,2,3]}}"#;
        let result = parse_importmap(json);
        assert_eq!(result.diagnostics.len(), 2, "{:?}", result.diagnostics);
        assert!(
            result
                .diagnostics
                .iter()
                .all(|d| d.severity == ImportMapDiagnosticSeverity::Warning)
        );
        assert_eq!(slice(json, result.diagnostics[0].span), "\"lit\"");
        assert_eq!(result.diagnostics[0].span.start, 27);
        assert_eq!(slice(json, result.diagnostics[1].span), "\"extra\"");
    }

    #[test]
    fn diagnostic_offset_by_shifts_span() {
        let diag = ImportMapDiagnostic {
            severity: ImportMapDiagnosticSeverity::Warning,
            message: "msg".to_string(),
            span: TextSpan::new(2, 7),
        };
        let shifted = diag.offset_by(10);
        assert_eq!(shifted.span, TextSpan::new(12, 17));
        assert_eq!(shifted.severity, ImportMapDiagnosticSeverity::Warning);
        assert_eq!(shifted.message, "msg");
    }

    #[test]
    fn reformatting_whitespace_preserves_importmap_data_for_early_cutoff() {
        let compact = r#"{"imports":{"lit":"./lit.js","pkg/":"./pkg/"},"scopes":{"/app/":{"lit":"./app-lit.js"}},"integrity":{"./lit.js":"sha256-xyz"}}"#;
        let formatted = r#"{
    "imports": {
        "lit":   "./lit.js",
        "pkg/":  "./pkg/"
    },
    "scopes": {
        "/app/": {
            "lit": "./app-lit.js"
        }
    },
    "integrity": {
        "./lit.js": "sha256-xyz"
    }
}"#;
        let a = parse_importmap(compact);
        let b = parse_importmap(formatted);
        assert!(a.diagnostics.is_empty());
        assert!(b.diagnostics.is_empty());
        assert_eq!(a.data, b.data);
        assert_ne!(a.source_map, b.source_map);
    }
}
