#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CallScanContext {
    pub callee_text: String,
    pub callee_start: usize,
    pub open_paren_pos: usize,
    pub active_parameter: u32,
}

#[derive(Copy, Clone, PartialEq, Eq)]
enum DelimKind {
    Paren,
    Bracket,
    Brace,
    TemplateExpr,
}

struct OpenFrame {
    kind: DelimKind,
    pos: usize,
    commas: u32,
}

struct ScanResult {
    frames: Vec<OpenFrame>,
    paren_pairs: Vec<(usize, usize)>,
}

fn is_ident_start(b: u8) -> bool {
    b.is_ascii_alphabetic() || b == b'_' || b == b'$' || b >= 0x80
}

fn is_ident_continue(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_' || b == b'$' || b >= 0x80
}

fn snap_char_boundary(text: &str, idx: usize) -> usize {
    let mut i = idx.min(text.len());
    while i > 0 && !text.is_char_boundary(i) {
        i -= 1;
    }
    i
}

fn keyword_allows_regex(word: &str) -> bool {
    matches!(
        word,
        "return"
            | "case"
            | "throw"
            | "typeof"
            | "void"
            | "delete"
            | "in"
            | "instanceof"
            | "new"
            | "yield"
            | "await"
            | "of"
            | "else"
            | "do"
            | "export"
            | "default"
    )
}

fn skip_quoted(bytes: &[u8], mut i: usize, end: usize, quote: u8) -> usize {
    i += 1;
    while i < end {
        let b = bytes[i];
        if b == b'\\' {
            i = (i + 2).min(end);
        } else if b == quote {
            return i + 1;
        } else {
            i += 1;
        }
    }
    end
}

fn skip_regex(bytes: &[u8], mut i: usize, end: usize) -> Option<usize> {
    i += 1;
    let mut in_class = false;
    while i < end {
        let b = bytes[i];
        match b {
            b'\\' => {
                i = (i + 2).min(end);
            }
            b'[' => {
                in_class = true;
                i += 1;
            }
            b']' => {
                in_class = false;
                i += 1;
            }
            b'/' if !in_class => {
                i += 1;
                while i < end && bytes[i].is_ascii_alphabetic() {
                    i += 1;
                }
                return Some(i);
            }
            b'\n' | b'\r' => return None,
            _ => {
                i += 1;
            }
        }
    }
    Some(end)
}

fn skip_template_chunk(bytes: &[u8], mut i: usize, end: usize) -> (usize, bool) {
    while i < end {
        let b = bytes[i];
        if b == b'\\' {
            i = (i + 2).min(end);
        } else if b == b'`' {
            return (i + 1, false);
        } else if b == b'$' && i + 1 < end && bytes[i + 1] == b'{' {
            return (i + 2, true);
        } else {
            i += 1;
        }
    }
    (end, false)
}

fn scan_tokens(text: &str, start: usize, end: usize) -> ScanResult {
    let bytes = text.as_bytes();
    let end = snap_char_boundary(text, end);
    let mut i = snap_char_boundary(text, start);
    let mut frames: Vec<OpenFrame> = Vec::new();
    let mut paren_pairs: Vec<(usize, usize)> = Vec::new();
    let mut allow_regex = true;

    while i < end {
        let b = bytes[i];
        if b.is_ascii_whitespace() {
            i += 1;
            continue;
        }

        if b == b'/' && i + 1 < end && bytes[i + 1] == b'/' {
            i += 2;
            while i < end && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }

        if b == b'/' && i + 1 < end && bytes[i + 1] == b'*' {
            i += 2;
            while i + 1 < end && !(bytes[i] == b'*' && bytes[i + 1] == b'/') {
                i += 1;
            }
            i = (i + 2).min(end);
            continue;
        }

        if b == b'\'' || b == b'"' {
            i = skip_quoted(bytes, i, end, b);
            allow_regex = false;
            continue;
        }

        if b == b'`' {
            let (next, opened_expr) = skip_template_chunk(bytes, i + 1, end);
            if opened_expr {
                frames.push(OpenFrame {
                    kind: DelimKind::TemplateExpr,
                    pos: next - 1,
                    commas: 0,
                });
                allow_regex = true;
            } else {
                allow_regex = false;
            }
            i = next;
            continue;
        }

        if b == b'/' && allow_regex {
            if let Some(next) = skip_regex(bytes, i, end) {
                i = next;
                allow_regex = false;
                continue;
            }
            i += 1;
            allow_regex = true;
            continue;
        }

        if is_ident_start(b) {
            let word_start = i;
            i += 1;
            while i < end && is_ident_continue(bytes[i]) {
                i += 1;
            }
            let word = &text[word_start..i];
            allow_regex = keyword_allows_regex(word);
            continue;
        }

        if b.is_ascii_digit() {
            i += 1;
            while i < end
                && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_' || bytes[i] == b'.')
            {
                i += 1;
            }
            allow_regex = false;
            continue;
        }

        match b {
            b'(' => {
                frames.push(OpenFrame {
                    kind: DelimKind::Paren,
                    pos: i,
                    commas: 0,
                });
                allow_regex = true;
                i += 1;
            }
            b'[' => {
                frames.push(OpenFrame {
                    kind: DelimKind::Bracket,
                    pos: i,
                    commas: 0,
                });
                allow_regex = true;
                i += 1;
            }
            b'{' => {
                frames.push(OpenFrame {
                    kind: DelimKind::Brace,
                    pos: i,
                    commas: 0,
                });
                allow_regex = true;
                i += 1;
            }
            b')' => {
                if let Some(idx) = frames.iter().rposition(|f| f.kind == DelimKind::Paren) {
                    let open_pos = frames[idx].pos;
                    paren_pairs.push((open_pos, i));
                    frames.truncate(idx);
                }
                allow_regex = false;
                i += 1;
            }
            b']' => {
                if let Some(idx) = frames.iter().rposition(|f| f.kind == DelimKind::Bracket) {
                    frames.truncate(idx);
                }
                allow_regex = false;
                i += 1;
            }
            b'}' => {
                if let Some(idx) = frames
                    .iter()
                    .rposition(|f| matches!(f.kind, DelimKind::Brace | DelimKind::TemplateExpr))
                {
                    let kind = frames[idx].kind;
                    frames.truncate(idx);
                    if kind == DelimKind::TemplateExpr {
                        let (next, opened_expr) = skip_template_chunk(bytes, i + 1, end);
                        if opened_expr {
                            frames.push(OpenFrame {
                                kind: DelimKind::TemplateExpr,
                                pos: next - 1,
                                commas: 0,
                            });
                            allow_regex = true;
                        } else {
                            allow_regex = false;
                        }
                        i = next;
                        continue;
                    }
                }
                allow_regex = true;
                i += 1;
            }
            b',' => {
                if let Some(top) = frames.last_mut()
                    && top.kind == DelimKind::Paren
                {
                    top.commas = top.commas.saturating_add(1);
                }
                allow_regex = true;
                i += 1;
            }
            b'+' | b'-' if i + 1 < end && bytes[i + 1] == b => {
                i += 2;
                allow_regex = false;
            }
            b'.' => {
                i += 1;
                allow_regex = false;
            }
            _ => {
                allow_regex = true;
                i += 1;
            }
        }
    }

    ScanResult {
        frames,
        paren_pairs,
    }
}

pub fn scan_call_context(text: &str, offset: u32) -> Option<CallScanContext> {
    let end = snap_char_boundary(text, offset as usize);
    let scan = scan_tokens(text, 0, end);
    let frame = scan
        .frames
        .iter()
        .rev()
        .find(|f| f.kind == DelimKind::Paren)?;
    let bytes = text.as_bytes();
    let mut callee_end = frame.pos;
    while callee_end > 0 && bytes[callee_end - 1].is_ascii_whitespace() {
        callee_end -= 1;
    }
    let mut callee_start = callee_end;
    while callee_start > 0 {
        let ch = bytes[callee_start - 1];
        if is_ident_continue(ch) || ch == b'.' || ch == b'?' {
            callee_start -= 1;
        } else if ch.is_ascii_whitespace() && callee_start > 1 {
            let mut look = callee_start - 1;
            while look > 0 && bytes[look - 1].is_ascii_whitespace() {
                look -= 1;
            }
            if look > 0 && bytes[look - 1] == b'.' {
                callee_start = look;
            } else {
                break;
            }
        } else {
            break;
        }
    }
    let callee = text[callee_start..callee_end]
        .trim_start_matches(['.', '?'])
        .trim();
    if callee.is_empty() {
        return None;
    }
    let trimmed_start = callee_start + text[callee_start..callee_end].find(callee).unwrap_or(0);
    Some(CallScanContext {
        callee_text: callee.to_string(),
        callee_start: trimmed_start,
        open_paren_pos: frame.pos,
        active_parameter: frame.commas,
    })
}

pub fn repair_unclosed_calls(text: &str, offset: u32) -> Option<String> {
    let end = snap_char_boundary(text, offset as usize);
    let scan = scan_tokens(text, 0, end);
    if scan.frames.is_empty() {
        return None;
    }
    let mut repaired = String::with_capacity(end + scan.frames.len() + 1);
    repaired.push_str(&text[..end]);
    for frame in scan.frames.iter().rev() {
        repaired.push(match frame.kind {
            DelimKind::Paren => ')',
            DelimKind::Bracket => ']',
            DelimKind::Brace | DelimKind::TemplateExpr => '}',
        });
    }
    Some(repaired)
}

pub fn count_top_level_commas(text: &str, start: usize, end: usize) -> u32 {
    if start >= end || start >= text.len() {
        return 0;
    }
    let scan = scan_tokens(text, start, end);
    scan.frames
        .iter()
        .find(|f| f.kind == DelimKind::Paren)
        .map(|f| f.commas)
        .unwrap_or(0)
}

pub fn find_matching_open_paren(text: &str, close_paren: usize) -> Option<usize> {
    let end = close_paren.checked_add(1)?;
    let scan = scan_tokens(text, 0, end);
    scan.paren_pairs
        .into_iter()
        .rev()
        .find(|&(_, close)| close == close_paren)
        .map(|(open, _)| open)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn regex_with_quote_does_not_poison_call_scan() {
        let src = r#"
function escapeAttr(s) {
  return String(s).replace(/"/g, '&quot;');
}
class Chart {
  toSvg(spec) {
    return this.buildChartModel(spec, 2);
  }
}
"#;
        let call_pos = src.find("spec, 2)").unwrap() + 7;
        let ctx = scan_call_context(src, call_pos as u32).unwrap();
        assert_eq!(ctx.callee_text, "this.buildChartModel");
        assert_eq!(ctx.active_parameter, 1);
    }

    #[test]
    fn regex_with_single_quote_and_char_class() {
        let src = "const re = /can't[)\"]/; foo(a, b";
        let ctx = scan_call_context(src, src.len() as u32).unwrap();
        assert_eq!(ctx.callee_text, "foo");
        assert_eq!(ctx.active_parameter, 1);
    }

    #[test]
    fn division_is_not_treated_as_regex() {
        let src = "const x = a / b; foo(c / d, e)";
        let pos = src.find(", e)").unwrap() + 2;
        let ctx = scan_call_context(src, pos as u32).unwrap();
        assert_eq!(ctx.callee_text, "foo");
        assert_eq!(ctx.active_parameter, 1);
    }

    #[test]
    fn template_literal_with_nested_expr() {
        let src = "const s = `hi ${fn(1, 2)} bye`; bar(x, ";
        let ctx = scan_call_context(src, src.len() as u32).unwrap();
        assert_eq!(ctx.callee_text, "bar");
        assert_eq!(ctx.active_parameter, 1);

        let inner_pos = src.find("1, 2)").unwrap() + 3;
        let inner = scan_call_context(src, inner_pos as u32).unwrap();
        assert_eq!(inner.callee_text, "fn");
        assert_eq!(inner.active_parameter, 1);
    }

    #[test]
    fn find_matching_open_paren_skips_regex_and_strings() {
        let src = r#"foo(/"\)/, ")").bar"#;
        let close = src.rfind(')').unwrap();
        let open = find_matching_open_paren(src, close).unwrap();
        assert_eq!(open, 3);
    }

    #[test]
    fn repair_unclosed_calls_after_regex_quote() {
        let src = r#"const a = s.replace(/"/g, ''); server.register("#;
        let repaired = repair_unclosed_calls(src, src.len() as u32).unwrap();
        assert!(repaired.ends_with("server.register()"));
    }

    #[test]
    fn count_top_level_commas_ignores_nested() {
        let src = "(a, f(1, 2), [3, 4], { x: 1, y: 2 }, b";
        assert_eq!(count_top_level_commas(src, 0, src.len()), 4);
    }
}
