use std::path::PathBuf;
use std::sync::Arc;

use lyze_db::{FileKind, JsUnit, RootDatabase, SourceFile};
use lyze_hir::{HirSourceMap, HirUnit, unit_hir, unit_source_map};
use lyze_types::{EnvKind, InferOptions, UnitInferenceResult, infer_unit};

use crate::util::{is_ident_byte, snap_char_boundary};

pub(crate) enum CompletionReceiver<'a> {
    Chain(Vec<(&'a str, bool)>),
    Call {
        close_paren: usize,
        optional: bool,
        trailing: Vec<(&'a str, bool)>,
    },
}

fn find_matching_open_paren(bytes: &[u8], close_paren: usize) -> Option<usize> {
    let mut depth = 0usize;
    let mut i = close_paren;
    loop {
        let b = bytes[i];
        match b {
            b'\'' | b'"' | b'`' => {
                let quote = b;
                if i == 0 {
                    return None;
                }
                i -= 1;
                loop {
                    if bytes[i] == quote {
                        let mut slashes = 0usize;
                        let mut k = i;
                        while k > 0 && bytes[k - 1] == b'\\' {
                            slashes += 1;
                            k -= 1;
                        }
                        if slashes.is_multiple_of(2) {
                            break;
                        }
                    }
                    if i == 0 {
                        return None;
                    }
                    i -= 1;
                }
            }
            b')' => depth += 1,
            b'(' => {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    return Some(i);
                }
            }
            _ => {}
        }
        if i == 0 {
            return None;
        }
        i -= 1;
    }
}

pub(crate) fn scan_completion_context(
    text: &str,
    offset: u32,
) -> (&str, Option<CompletionReceiver<'_>>) {
    let bytes = text.as_bytes();
    let end = snap_char_boundary(text, offset as usize);

    let mut prefix_start = end;
    while prefix_start > 0 && is_ident_byte(bytes[prefix_start - 1]) {
        prefix_start -= 1;
    }
    let prefix = &text[prefix_start..end];

    let mut dot_pos = prefix_start;
    while dot_pos > 0 && bytes[dot_pos - 1].is_ascii_whitespace() {
        dot_pos -= 1;
    }

    if dot_pos == 0 || bytes[dot_pos - 1] != b'.' {
        return (prefix, None);
    }

    let mut trailing: Vec<(&str, bool)> = Vec::new();
    let mut cur_dot = dot_pos;

    loop {
        let mut recv_end = cur_dot - 1;
        let optional = recv_end > 0 && bytes[recv_end - 1] == b'?';
        if optional {
            recv_end -= 1;
        }
        while recv_end > 0 && bytes[recv_end - 1].is_ascii_whitespace() {
            recv_end -= 1;
        }
        if recv_end == 0 {
            break;
        }
        if bytes[recv_end - 1] == b')' {
            let close_paren = recv_end - 1;
            if find_matching_open_paren(bytes, close_paren).is_some() {
                trailing.reverse();
                return (
                    prefix,
                    Some(CompletionReceiver::Call {
                        close_paren,
                        optional,
                        trailing,
                    }),
                );
            }
            break;
        }
        let mut recv_start = recv_end;
        while recv_start > 0 && is_ident_byte(bytes[recv_start - 1]) {
            recv_start -= 1;
        }
        if recv_start == recv_end {
            break;
        }
        trailing.push((&text[recv_start..recv_end], optional));

        let mut prev_dot = recv_start;
        while prev_dot > 0 && bytes[prev_dot - 1].is_ascii_whitespace() {
            prev_dot -= 1;
        }
        if prev_dot > 0 && bytes[prev_dot - 1] == b'.' {
            cur_dot = prev_dot;
            continue;
        }
        trailing.reverse();
        return (prefix, Some(CompletionReceiver::Chain(trailing)));
    }

    if !trailing.is_empty() {
        trailing.reverse();
        return (prefix, Some(CompletionReceiver::Chain(trailing)));
    }

    (prefix, None)
}

fn repair_trailing_dot(raw_text: &str, local_offset: u32) -> Option<String> {
    let bytes = raw_text.as_bytes();
    let end = snap_char_boundary(raw_text, local_offset as usize);
    let mut prefix_start = end;
    while prefix_start > 0 && is_ident_byte(bytes[prefix_start - 1]) {
        prefix_start -= 1;
    }
    if prefix_start == end {
        let mut dot_pos = prefix_start;
        while dot_pos > 0 && bytes[dot_pos - 1].is_ascii_whitespace() {
            dot_pos -= 1;
        }
        if dot_pos > 0 && bytes[dot_pos - 1] == b'.' {
            let mut repaired = String::with_capacity(raw_text.len() + 8);
            repaired.push_str(&raw_text[..dot_pos]);
            repaired.push_str("__lyze_c");
            repaired.push_str(&raw_text[dot_pos..]);
            return Some(repaired);
        }
    }
    None
}

fn blank_line_containing(text: &mut [u8], pos: usize) -> bool {
    if text.is_empty() {
        return false;
    }
    let idx = pos.min(text.len() - 1);
    let mut start = idx;
    while start > 0 && text[start - 1] != b'\n' {
        start -= 1;
    }
    let mut end = idx;
    while end < text.len() && text[end] != b'\n' {
        end += 1;
    }
    let mut changed = false;
    for b in &mut text[start..end] {
        if *b != b' ' && *b != b'\r' {
            *b = b' ';
            changed = true;
        }
    }
    changed
}

pub(crate) fn infer_repaired_completion_unit(
    raw_text: &str,
    local_offset: u32,
    env: EnvKind,
) -> Option<(Arc<HirUnit>, Arc<HirSourceMap>, UnitInferenceResult)> {
    let mut candidate =
        repair_trailing_dot(raw_text, local_offset).unwrap_or_else(|| raw_text.to_string());
    let cursor_line_start = raw_text
        .as_bytes()
        .get(..snap_char_boundary(raw_text, local_offset as usize))
        .and_then(|prefix| prefix.iter().rposition(|&b| b == b'\n').map(|i| i + 1))
        .unwrap_or(0);

    let mut best_result = None;
    for _ in 0..4 {
        let tmp_db = RootDatabase::new();
        let tmp_file = SourceFile::new(
            &tmp_db,
            PathBuf::from("/__lyze_completion__.js"),
            FileKind::Js,
            candidate.as_str().into(),
        );
        let tmp_unit = JsUnit::Standalone(tmp_file);
        let hir = unit_hir(&tmp_db, tmp_unit);
        let source_map = unit_source_map(&tmp_db, tmp_unit);
        let inference = infer_unit(
            &hir,
            &InferOptions {
                env,
                ..InferOptions::default()
            },
        );
        let has_errors = hir.has_syntax_errors;
        best_result = Some((hir, source_map, inference));
        if !has_errors {
            break;
        }
        let diags = lyze_hir::unit_syntax_diagnostics(&tmp_db, tmp_unit);
        let mut bytes = candidate.into_bytes();
        let mut changed = false;
        for diag in diags.iter() {
            let pos = diag.span.start as usize;
            if pos < cursor_line_start {
                changed |= blank_line_containing(&mut bytes, pos);
            }
        }
        candidate = String::from_utf8(bytes).ok()?;
        if !changed {
            break;
        }
    }

    best_result
}
