use lyze_check::InferredUnit;
use lyze_db::{Db, SourceFile};
use lyze_hir::{Expr, FunctionData, Stmt, TextSpan};

use crate::stdlib_ide;
use crate::suggested_narrow::{is_open_structural_object, match_structural_candidates};
use crate::util::env_kind_for_file;
use crate::{CodeAction, CodeActionKind, TextEdit};

fn spans_overlap(a: TextSpan, b: TextSpan) -> bool {
    a.start <= b.end && b.start <= a.end
}

pub(crate) fn find_decl_line_start(text: &str, offset: u32) -> usize {
    let bytes = text.as_bytes();
    let mut pos = (offset as usize).min(bytes.len());
    while pos > 0 && bytes[pos - 1] != b'\n' {
        pos -= 1;
    }
    pos
}

pub(crate) fn has_leading_jsdoc(text: &str, decl_line_start: usize) -> bool {
    let prefix = text[..decl_line_start].trim_end();
    if !prefix.ends_with("*/") {
        return false;
    }
    let Some(open) = prefix.rfind("/**") else {
        return false;
    };
    !prefix[open..].contains("/*\n")
}

fn find_leading_jsdoc_range(text: &str, decl_line_start: usize) -> Option<(usize, usize)> {
    let prefix = text[..decl_line_start].trim_end();
    if !prefix.ends_with("*/") {
        return None;
    }
    let open = prefix.rfind("/**")?;
    if prefix[open..].contains("/*\n") {
        return None;
    }
    Some((open, prefix.len()))
}

fn jsdoc_has_param(jsdoc: &str, param_name: &str) -> bool {
    let mut search = 0usize;
    while let Some(rel) = jsdoc[search..].find("@param") {
        let after = &jsdoc[search + rel + "@param".len()..];
        search += rel + "@param".len();
        let trimmed = after.trim_start();
        let rest = if let Some(b) = trimmed.strip_prefix('{') {
            let Some(close) = b.find('}') else {
                continue;
            };
            b[close + 1..].trim_start()
        } else {
            trimmed
        };
        let rest = rest.strip_prefix('[').unwrap_or(rest);
        let ident_end = rest
            .find(|c: char| !c.is_ascii_alphanumeric() && c != '_' && c != '$')
            .unwrap_or(rest.len());
        if &rest[..ident_end] == param_name {
            return true;
        }
    }
    false
}

pub(crate) fn collect_suggested_param_actions(
    db: &dyn Db,
    file: SourceFile,
    text: &str,
    unit: &InferredUnit,
    range: TextSpan,
    out: &mut Vec<CodeAction>,
) {
    let local_range = TextSpan::new(
        range.start.saturating_sub(unit.base_offset),
        range.end.saturating_sub(unit.base_offset),
    );
    let include_dom = stdlib_ide::include_dom_for_env(env_kind_for_file(db, file));

    for (idx, stmt) in unit.hir.stmts.iter().enumerate() {
        let Some(&stmt_span) = unit.source_map.stmt_spans.get(idx) else {
            continue;
        };
        if !spans_overlap(stmt_span, local_range) {
            continue;
        }
        let funcs: Vec<&FunctionData> = match stmt {
            Stmt::FunctionDecl(func) => vec![func],
            Stmt::VarDecl { declarators, .. } => declarators
                .iter()
                .filter_map(|d| d.init)
                .filter_map(|init_id| match unit.hir.exprs.get(init_id.0 as usize) {
                    Some(Expr::Function(func)) => Some(func),
                    _ => None,
                })
                .collect(),
            Stmt::ExportNamed {
                decl: Some(inner), ..
            } => match unit.hir.stmts.get(inner.0 as usize) {
                Some(Stmt::FunctionDecl(func)) => vec![func],
                Some(Stmt::VarDecl { declarators, .. }) => declarators
                    .iter()
                    .filter_map(|d| d.init)
                    .filter_map(|init_id| match unit.hir.exprs.get(init_id.0 as usize) {
                        Some(Expr::Function(func)) => Some(func),
                        _ => None,
                    })
                    .collect(),
                _ => continue,
            },
            _ => continue,
        };
        if funcs.is_empty() {
            continue;
        }
        let host_start = stmt_span.start.saturating_add(unit.base_offset);
        let decl_line_start = find_decl_line_start(text, host_start);
        let existing_jsdoc = find_leading_jsdoc_range(text, decl_line_start);

        for func in funcs {
            for param in &func.params {
                let Some(bid) = param.binding else {
                    continue;
                };
                let Some(&param_span) = unit.source_map.binding_spans.get(bid.0 as usize) else {
                    continue;
                };
                if !spans_overlap(param_span, local_range) {
                    continue;
                }
                let Some(binding) = unit.hir.bindings.get(bid.0 as usize) else {
                    continue;
                };
                let param_name = binding.name.as_ref();
                if let Some((j_start, j_end)) = existing_jsdoc
                    && jsdoc_has_param(&text[j_start..j_end], param_name)
                {
                    continue;
                }
                let Some(&param_ty) = unit.inference.binding_types.get(bid.0 as usize) else {
                    continue;
                };
                let mut store = unit.inference.store.clone();
                if !is_open_structural_object(&store, param_ty) {
                    continue;
                }
                let cands = match_structural_candidates(&mut store, param_ty, include_dom);
                if cands.len() != 1 {
                    continue;
                }
                let label = &cands[0].label;
                let edit = build_param_jsdoc_edit(
                    text,
                    decl_line_start,
                    existing_jsdoc,
                    param_name,
                    label,
                );
                out.push(CodeAction {
                    title: format!(
                        "Constrain parameter `{param_name}` to `{label}` (`@param {{{label}}}`)"
                    ),
                    kind: CodeActionKind::Refactor,
                    edits: vec![edit],
                    is_preferred: false,
                    diagnostic_code: None,
                });
                return;
            }
        }
    }
}

fn build_param_jsdoc_edit(
    text: &str,
    decl_line_start: usize,
    existing_jsdoc: Option<(usize, usize)>,
    param_name: &str,
    label: &str,
) -> TextEdit {
    let line_slice = &text[decl_line_start..];
    let indent_len = line_slice
        .bytes()
        .take_while(|&b| b == b' ' || b == b'\t')
        .count();
    let indent = &line_slice[..indent_len];

    if let Some((j_start, j_end)) = existing_jsdoc {
        let block = &text[j_start..j_end];
        if block.contains('\n') {
            let close_pos = j_end.saturating_sub(2);
            let before_close = &text[j_start..close_pos];
            let insert_pos = before_close
                .rfind('\n')
                .map(|rel| j_start + rel + 1)
                .unwrap_or(close_pos);
            return TextEdit {
                span: TextSpan::new(insert_pos as u32, insert_pos as u32),
                new_text: format!("{indent} * @param {{{label}}} {param_name}\n"),
            };
        }
        let inner = block
            .strip_prefix("/**")
            .and_then(|s| s.strip_suffix("*/"))
            .unwrap_or("")
            .trim();
        let new_block = if inner.is_empty() {
            format!("/** @param {{{label}}} {param_name} */")
        } else {
            format!("/** {inner} @param {{{label}}} {param_name} */")
        };
        return TextEdit {
            span: TextSpan::new(j_start as u32, j_end as u32),
            new_text: new_block,
        };
    }

    TextEdit {
        span: TextSpan::new(decl_line_start as u32, decl_line_start as u32),
        new_text: format!("{indent}/** @param {{{label}}} {param_name} */\n"),
    }
}
