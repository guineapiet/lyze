use crate::span::TextSpan;

use super::parser::{MAX_DEPTH, Parser};

impl Parser<'_> {
    pub(super) fn skip_value(&mut self) -> Option<TextSpan> {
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

    pub(super) fn parse_string(&mut self) -> Option<(String, TextSpan)> {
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
