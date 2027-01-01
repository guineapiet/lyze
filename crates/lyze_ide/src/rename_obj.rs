use std::collections::{BTreeMap, HashSet};
use std::path::PathBuf;

use lyze_hir::{
    BindingId, Expr, ExprId, HirSourceMap, HirUnit, ObjectProp, Pattern, Stmt, TextSpan,
};

use crate::TextEdit;
use crate::util::span_contains;

pub(crate) struct LocalObjPropTarget {
    pub(crate) obj_binding: BindingId,
    pub(crate) obj_expr: ExprId,
    pub(crate) prop_name: Box<str>,
    pub(crate) hit_span: TextSpan,
}

fn find_obj_binding_inits(hir: &HirUnit) -> Vec<(BindingId, ExprId)> {
    let mut out = Vec::new();
    for stmt in &hir.stmts {
        if let Stmt::VarDecl { declarators, .. } = stmt {
            for d in declarators {
                if let Pattern::Ident(bid) = d.pattern
                    && let Some(init) = d.init
                    && matches!(hir.exprs.get(init.0 as usize), Some(Expr::Object(_)))
                {
                    out.push((bid, init));
                }
            }
        }
    }
    out
}

fn find_prop_key_span_in_object(
    raw_text: &str,
    source_map: &HirSourceMap,
    obj_expr: ExprId,
    val_expr: ExprId,
    key: &str,
) -> Option<TextSpan> {
    let obj_span = *source_map.expr_spans.get(obj_expr.0 as usize)?;
    let val_span = *source_map.expr_spans.get(val_expr.0 as usize)?;
    let start = obj_span.start as usize;
    let end = val_span.start.min(obj_span.end) as usize;
    if start >= end || end > raw_text.len() {
        return None;
    }
    let prefix = &raw_text[start..end];
    if let Some(pos) = prefix.rfind(key) {
        let ks = (start + pos) as u32;
        let ke = ks + key.len() as u32;
        return Some(TextSpan { start: ks, end: ke });
    }
    None
}

fn find_method_key_span_in_object(
    raw_text: &str,
    source_map: &HirSourceMap,
    obj_expr: ExprId,
    val_expr: ExprId,
    key: &str,
) -> Option<TextSpan> {
    let obj_span = *source_map.expr_spans.get(obj_expr.0 as usize)?;
    let val_span = *source_map.expr_spans.get(val_expr.0 as usize)?;
    let s = val_span.start as usize;
    let e = val_span.end.min(obj_span.end) as usize;
    if s < e && e <= raw_text.len() {
        let slice = &raw_text[s..e];
        if let Some(pos) = slice.find(key) {
            let ks = (s + pos) as u32;
            let ke = ks + key.len() as u32;
            let before_ok = pos == 0
                || !raw_text.as_bytes()[s + pos - 1].is_ascii_alphanumeric()
                    && raw_text.as_bytes()[s + pos - 1] != b'_';
            let after_idx = s + pos + key.len();
            let after_slice = raw_text.get(after_idx..e).unwrap_or("");
            if before_ok && after_slice.trim_start().starts_with('(') {
                return Some(TextSpan { start: ks, end: ke });
            }
        }
    }
    find_prop_key_span_in_object(raw_text, source_map, obj_expr, val_expr, key)
}

fn prop_key_span_in_object(
    raw_text: &str,
    source_map: &HirSourceMap,
    obj_expr: ExprId,
    val_expr: ExprId,
    key: &str,
) -> Option<TextSpan> {
    if let Some(span) =
        find_method_key_span_in_object(raw_text, source_map, obj_expr, val_expr, key)
    {
        return Some(span);
    }
    find_prop_key_span_in_object(raw_text, source_map, obj_expr, val_expr, key)
}

fn find_member_prop_span(
    raw_text: &str,
    source_map: &HirSourceMap,
    mem_expr: ExprId,
    obj_expr: ExprId,
    prop: &str,
) -> Option<TextSpan> {
    let mem_span = *source_map.expr_spans.get(mem_expr.0 as usize)?;
    let obj_span = *source_map.expr_spans.get(obj_expr.0 as usize)?;
    let s = obj_span.end as usize;
    let e = mem_span.end as usize;
    if s >= e || e > raw_text.len() {
        return None;
    }
    let tail = &raw_text[s..e];
    let pos = tail.find(prop)?;
    let ps = (s + pos) as u32;
    let pe = ps + prop.len() as u32;
    Some(TextSpan { start: ps, end: pe })
}

pub(crate) fn find_local_obj_prop_target(
    hir: &HirUnit,
    source_map: &HirSourceMap,
    raw_text: &str,
    local_offset: u32,
) -> Option<LocalObjPropTarget> {
    let inits = find_obj_binding_inits(hir);
    if inits.is_empty() {
        return None;
    }

    for &(bid, obj_expr) in &inits {
        if let Some(Expr::Object(props)) = hir.exprs.get(obj_expr.0 as usize) {
            for p in props {
                if let ObjectProp::Prop { key, value } = p
                    && let Some(kspan) =
                        prop_key_span_in_object(raw_text, source_map, obj_expr, *value, key)
                    && span_contains(kspan, local_offset)
                {
                    return Some(LocalObjPropTarget {
                        obj_binding: bid,
                        obj_expr,
                        prop_name: key.clone(),
                        hit_span: kspan,
                    });
                }
            }
        }
    }

    for (idx, expr) in hir.exprs.iter().enumerate() {
        if let Expr::Member { object, prop, .. } = expr
            && let Some(Expr::Ident { ref_id }) = hir.exprs.get(object.0 as usize)
            && let Some(bid) = hir
                .references
                .get(ref_id.0 as usize)
                .and_then(|r| r.resolved)
            && let Some(&(_, obj_expr)) = inits.iter().find(|(b, _)| *b == bid)
            && let Some(pspan) =
                find_member_prop_span(raw_text, source_map, ExprId(idx as u32), *object, prop)
            && span_contains(pspan, local_offset)
        {
            return Some(LocalObjPropTarget {
                obj_binding: bid,
                obj_expr,
                prop_name: prop.clone(),
                hit_span: pspan,
            });
        }
    }
    None
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn collect_local_obj_prop_edits(
    hir: &HirUnit,
    source_map: &HirSourceMap,
    raw_text: &str,
    base_offset: u32,
    file_path: PathBuf,
    target: &LocalObjPropTarget,
    new_name: &str,
    edits: &mut BTreeMap<PathBuf, Vec<TextEdit>>,
) -> bool {
    let mut seen: HashSet<(u32, u32)> = HashSet::new();
    let mut out = Vec::new();
    let mut push_edit = |span: TextSpan, new_text: String| {
        if seen.insert((span.start, span.end)) {
            out.push(TextEdit {
                span: span.offset_by(base_offset),
                new_text,
            });
        }
    };

    if let Some(Expr::Object(props)) = hir.exprs.get(target.obj_expr.0 as usize) {
        for p in props {
            if let ObjectProp::Prop { key, value } = p
                && key.as_ref() == target.prop_name.as_ref()
                && let Some(kspan) =
                    prop_key_span_in_object(raw_text, source_map, target.obj_expr, *value, key)
            {
                let vspan = source_map.expr_spans.get(value.0 as usize).copied();
                let is_shorthand = vspan.is_some_and(|vs| {
                    vs.start == kspan.start
                        && vs.end == kspan.end
                        && matches!(hir.exprs.get(value.0 as usize), Some(Expr::Ident { .. }))
                });
                if is_shorthand {
                    push_edit(kspan, format!("{new_name}: {}", target.prop_name));
                } else {
                    push_edit(kspan, new_name.to_string());
                }
            }
        }
    }

    for (idx, expr) in hir.exprs.iter().enumerate() {
        if let Expr::Member { object, prop, .. } = expr
            && prop.as_ref() == target.prop_name.as_ref()
            && let Some(Expr::Ident { ref_id }) = hir.exprs.get(object.0 as usize)
            && hir
                .references
                .get(ref_id.0 as usize)
                .and_then(|r| r.resolved)
                == Some(target.obj_binding)
            && let Some(pspan) =
                find_member_prop_span(raw_text, source_map, ExprId(idx as u32), *object, prop)
        {
            push_edit(pspan, new_name.to_string());
        }
    }

    if out.is_empty() {
        return false;
    }
    edits.entry(file_path).or_default().extend(out);
    true
}
