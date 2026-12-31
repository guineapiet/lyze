use std::collections::HashSet;

use crate::span::TextSpan;

use super::{
    ImportMapDiagnostic, ImportMapDiagnosticSeverity, ImportMapParseResult, SpecifierEntries,
    SpecifierSpans,
};

pub(super) const MAX_DEPTH: usize = 64;

pub(super) struct Parser<'a> {
    pub(super) input: &'a str,
    pub(super) bytes: &'a [u8],
    pub(super) pos: usize,
    pub(super) depth: usize,
    pub(super) syntax_error: bool,
    pub(super) result: ImportMapParseResult,
}

impl<'a> Parser<'a> {
    pub(super) fn new(input: &'a str) -> Self {
        Self {
            input,
            bytes: input.as_bytes(),
            pos: 0,
            depth: 0,
            syntax_error: false,
            result: ImportMapParseResult::default(),
        }
    }

    pub(super) fn into_result(self) -> ImportMapParseResult {
        self.result
    }

    #[inline]
    pub(super) fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    #[inline]
    pub(super) fn span(&self, start: usize, end: usize) -> TextSpan {
        TextSpan::new(to_u32(start), to_u32(end))
    }

    pub(super) fn error(&mut self, message: impl Into<String>, span: TextSpan) {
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

    pub(super) fn skip_ws(&mut self) {
        while let Some(b) = self.peek() {
            if matches!(b, b' ' | b'\t' | b'\n' | b'\r') {
                self.pos += 1;
            } else {
                break;
            }
        }
    }

    pub(super) fn parse_root(&mut self) {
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
            } else if this.peek() == Some(b'n')
                && let Some(val_span) = this.skip_value()
                && &this.input[val_span.start as usize..val_span.end as usize] == "null"
            {
                entries.push((key.into_boxed_str(), "".into()));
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

    pub(super) fn parse_object(&mut self, mut on_entry: impl FnMut(&mut Self, String, TextSpan)) {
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
