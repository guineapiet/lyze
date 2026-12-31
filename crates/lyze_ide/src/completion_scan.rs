use std::path::PathBuf;
use std::sync::Arc;

use lyze_check::CheckOptions;
use lyze_db::{Db, Durability, FileKind, JsUnit, RootDatabase, SourceFile};
use lyze_hir::{HirSourceMap, HirUnit, TextSpan, unit_hir, unit_source_map};
use lyze_types::{EnvKind, InferOptions, UnitInferenceResult, infer_unit};

use lyze_syntax::find_matching_open_paren;

use crate::util::{is_ident_byte, snap_char_boundary};

pub(crate) enum CompletionReceiver<'a> {
    Chain(Vec<(&'a str, bool)>),
    Call {
        close_paren: usize,
        optional: bool,
        trailing: Vec<(&'a str, bool)>,
    },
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
            if find_matching_open_paren(text, close_paren).is_some() {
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
    db: &dyn Db,
    file: SourceFile,
    body_span: Option<TextSpan>,
    raw_text: &str,
    local_offset: u32,
    env: EnvKind,
) -> Option<(Arc<HirUnit>, Arc<HirSourceMap>, UnitInferenceResult)> {
    let repaired_body = repair_trailing_dot(raw_text, local_offset);
    if let Some(ref body) = repaired_body
        && db.all_files().len() <= 64
    {
        let mut tmp_db = RootDatabase::new();
        let target_path = file.path(db).to_path_buf();
        let target_kind = file.kind(db);
        let patched_full: Arc<str> = if let Some(span) = body_span {
            let full = file.text(db);
            let mut s = String::with_capacity(full.len() + 8);
            let start = (span.start as usize).min(full.len());
            let end = (span.end as usize).min(full.len());
            s.push_str(&full[..start]);
            s.push_str(body);
            s.push_str(&full[end..]);
            s.into()
        } else {
            body.as_str().into()
        };
        let mut tmp_target = None;
        for f in db.all_files() {
            if f == file {
                tmp_target = Some(tmp_db.set_file(
                    target_path.clone(),
                    target_kind,
                    patched_full.as_ref(),
                    Durability::LOW,
                ));
            } else {
                tmp_db.set_file(
                    f.path(db).to_path_buf(),
                    f.kind(db),
                    f.text(db).as_ref(),
                    Durability::LOW,
                );
            }
        }
        let tmp_file = tmp_target.unwrap_or_else(|| {
            tmp_db.set_file(
                target_path,
                target_kind,
                patched_full.as_ref(),
                Durability::LOW,
            )
        });
        let base_offset = body_span.map(|s| s.start).unwrap_or(0);
        let units = lyze_check::infer_file_units(&tmp_db, tmp_file, CheckOptions::default());
        if let Some(u) = units.into_iter().find(|u| u.base_offset == base_offset)
            && !u.hir.exprs.is_empty()
        {
            return Some((u.hir, u.source_map, u.inference));
        }
    }

    let mut candidate = repaired_body.unwrap_or_else(|| raw_text.to_string());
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
