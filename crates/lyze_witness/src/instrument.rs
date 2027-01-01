use lyze_hir::{Expr, ExprId, HirSourceMap, HirUnit, UnaryOp};
use lyze_types::UnitInferenceResult;

pub struct InstrumentedSource {
    pub code: String,
    pub wrapped_expr_count: usize,
}

#[derive(Clone, Debug)]
struct WrapSpan {
    expr_id: u32,
    start: usize,
    end: usize,
}

pub fn instrument_source(
    unit_id: u32,
    src: &str,
    hir: &HirUnit,
    sm: &HirSourceMap,
    res: &UnitInferenceResult,
) -> InstrumentedSource {
    let forbidden = collect_forbidden_exprs(hir, sm, src);
    let mut candidates = Vec::new();

    for (idx, expr) in hir.exprs.iter().enumerate() {
        if idx >= forbidden.len() || forbidden[idx] {
            continue;
        }
        if idx >= res.expr_types.len() {
            continue;
        }
        let Some(&span) = sm.expr_spans.get(idx) else {
            continue;
        };
        let start = span.start as usize;
        let end = span.end as usize;
        if !is_safe_expr_kind(expr) || !is_safe_source_slice(src, start, end, expr) {
            continue;
        }
        candidates.push(WrapSpan {
            expr_id: idx as u32,
            start,
            end,
        });
    }

    candidates.sort_by(|a, b| {
        a.start
            .cmp(&b.start)
            .then_with(|| b.end.cmp(&a.end))
            .then_with(|| b.expr_id.cmp(&a.expr_id))
    });

    let mut accepted: Vec<WrapSpan> = Vec::with_capacity(candidates.len());
    let mut stack: Vec<usize> = Vec::new();
    for cand in candidates {
        while let Some(&top_end) = stack.last() {
            if cand.start >= top_end {
                stack.pop();
            } else {
                break;
            }
        }
        if let Some(&top_end) = stack.last()
            && cand.end > top_end
        {
            continue;
        }
        stack.push(cand.end);
        accepted.push(cand);
    }

    let wrapped_expr_count = accepted.len();
    let code = apply_wrappers(unit_id, src, &accepted);
    InstrumentedSource {
        code,
        wrapped_expr_count,
    }
}

fn collect_forbidden_exprs(hir: &HirUnit, sm: &HirSourceMap, src: &str) -> Vec<bool> {
    let mut forbidden = vec![false; hir.exprs.len()];
    let mark = |forb: &mut [bool], id: ExprId| {
        if let Some(slot) = forb.get_mut(id.0 as usize) {
            *slot = true;
        }
    };

    for (idx, expr) in hir.exprs.iter().enumerate() {
        match expr {
            Expr::Super | Expr::Other | Expr::JsxElement | Expr::ImportMeta => {
                forbidden[idx] = true;
            }
            Expr::Member {
                object, optional, ..
            } => {
                if matches!(hir.exprs.get(object.0 as usize), Some(Expr::Super)) {
                    forbidden[idx] = true;
                }
                if *optional {
                    mark_opt_chain_spine(hir, *object, &mut forbidden);
                } else if is_opt_chain_expr(hir, *object) {
                    mark(&mut forbidden, *object);
                    mark_opt_chain_spine(hir, *object, &mut forbidden);
                }
            }
            Expr::Index {
                object, optional, ..
            } => {
                if matches!(hir.exprs.get(object.0 as usize), Some(Expr::Super)) {
                    forbidden[idx] = true;
                }
                if *optional {
                    mark_opt_chain_spine(hir, *object, &mut forbidden);
                } else if is_opt_chain_expr(hir, *object) {
                    mark(&mut forbidden, *object);
                    mark_opt_chain_spine(hir, *object, &mut forbidden);
                }
            }
            Expr::Call {
                callee, optional, ..
            } => {
                match hir.exprs.get(callee.0 as usize) {
                    Some(Expr::Member { .. } | Expr::Index { .. } | Expr::Super) => {
                        mark(&mut forbidden, *callee);
                    }
                    Some(Expr::Ident { ref_id }) => {
                        if let Some(r) = hir.references.get(ref_id.0 as usize)
                            && r.name.as_ref() == "eval"
                        {
                            mark(&mut forbidden, *callee);
                        }
                    }
                    _ => {}
                }
                if *optional {
                    mark_opt_chain_spine(hir, *callee, &mut forbidden);
                } else if is_opt_chain_expr(hir, *callee) {
                    mark(&mut forbidden, *callee);
                    mark_opt_chain_spine(hir, *callee, &mut forbidden);
                }
            }
            Expr::New { callee, .. } => {
                if matches!(
                    hir.exprs.get(callee.0 as usize),
                    Some(Expr::Member { .. } | Expr::Index { .. } | Expr::Super)
                ) {
                    mark(&mut forbidden, *callee);
                }
                mark(&mut forbidden, *callee);
            }
            Expr::Unary {
                op: UnaryOp::Typeof,
                arg,
            } => {
                if matches!(hir.exprs.get(arg.0 as usize), Some(Expr::Ident { .. })) {
                    mark(&mut forbidden, *arg);
                }
            }
            Expr::Unary {
                op: UnaryOp::Delete,
                arg,
            } => {
                mark(&mut forbidden, *arg);
            }
            Expr::Update {
                member: Some((obj, _)),
                ..
            } => {
                mark(&mut forbidden, *obj);
            }
            Expr::Object(props) => {
                for prop in props {
                    if let lyze_hir::ObjectProp::Prop { key, value } = prop
                        && let Some(&vspan) = sm.expr_spans.get(value.0 as usize)
                    {
                        let vs = vspan.start as usize;
                        let ve = vspan.end as usize;
                        if vs < ve
                            && ve <= src.len()
                            && src.is_char_boundary(vs)
                            && src.is_char_boundary(ve)
                            && src[vs..ve].trim() == key.as_ref()
                        {
                            let before = src[..vs].trim_end();
                            if !before.ends_with(':') {
                                mark(&mut forbidden, *value);
                            }
                        }
                    }
                }
            }
            _ => {}
        }
    }

    forbidden
}

fn is_opt_chain_expr(hir: &HirUnit, id: ExprId) -> bool {
    let mut cur = id;
    let mut steps = 0usize;
    while steps < 64 {
        steps += 1;
        match hir.exprs.get(cur.0 as usize) {
            Some(Expr::Member { optional: true, .. })
            | Some(Expr::Index { optional: true, .. })
            | Some(Expr::Call { optional: true, .. }) => return true,
            Some(Expr::Member { object, .. }) | Some(Expr::Index { object, .. }) => {
                cur = *object;
            }
            Some(Expr::Call { callee, .. }) => {
                cur = *callee;
            }
            _ => return false,
        }
    }
    false
}

fn mark_opt_chain_spine(hir: &HirUnit, start: ExprId, forbidden: &mut [bool]) {
    let mut cur = start;
    let mut steps = 0usize;
    while steps < 64 {
        steps += 1;
        match hir.exprs.get(cur.0 as usize) {
            Some(Expr::Member {
                object, optional, ..
            })
            | Some(Expr::Index {
                object, optional, ..
            }) => {
                if *optional || is_opt_chain_expr(hir, *object) {
                    if let Some(slot) = forbidden.get_mut(cur.0 as usize) {
                        *slot = true;
                    }
                    cur = *object;
                } else {
                    break;
                }
            }
            Some(Expr::Call {
                callee, optional, ..
            }) => {
                if *optional || is_opt_chain_expr(hir, *callee) {
                    if let Some(slot) = forbidden.get_mut(cur.0 as usize) {
                        *slot = true;
                    }
                    cur = *callee;
                } else {
                    break;
                }
            }
            _ => break,
        }
    }
}

fn is_safe_expr_kind(expr: &Expr) -> bool {
    !matches!(
        expr,
        Expr::Super
            | Expr::Other
            | Expr::JsxElement
            | Expr::ImportMeta
            | Expr::Function(_)
            | Expr::Class(_)
    )
}

fn is_safe_source_slice(src: &str, start: usize, end: usize, expr: &Expr) -> bool {
    if start >= end || end > src.len() || !src.is_char_boundary(start) || !src.is_char_boundary(end)
    {
        return false;
    }
    let slice = &src[start..end];
    let trimmed = slice.trim();
    if trimmed.is_empty() {
        return false;
    }
    if trimmed == "super"
        || trimmed.starts_with("super.")
        || trimmed.starts_with("super[")
        || trimmed.starts_with("super(")
    {
        return false;
    }
    if matches!(expr, Expr::Member { .. } | Expr::Index { .. }) && trimmed.starts_with('#') {
        return false;
    }
    if slice.contains("new.target") || slice.contains("import.meta") {
        return false;
    }
    let after = src[end..].trim_start();
    if after.starts_with("++") || after.starts_with("--") {
        return false;
    }
    if starts_with_single_assign(after) {
        return false;
    }
    let before = src[..start].trim_end();
    !(before.ends_with("typeof")
        && !matches!(expr, Expr::Unary { .. })
        && is_ident_boundary(src, before.len().saturating_sub(6)))
}

fn starts_with_single_assign(s: &str) -> bool {
    let bytes = s.as_bytes();
    if bytes.is_empty() {
        return false;
    }
    if bytes[0] == b'=' {
        return !matches!(bytes.get(1), Some(b'=' | b'>'));
    }
    if bytes.len() >= 2
        && bytes[1] == b'='
        && matches!(
            bytes[0],
            b'+' | b'-' | b'*' | b'/' | b'%' | b'&' | b'|' | b'^'
        )
    {
        return true;
    }
    false
}

fn is_ident_boundary(src: &str, idx: usize) -> bool {
    if idx == 0 {
        return true;
    }
    !matches!(
        src.as_bytes().get(idx - 1),
        Some(b'a'..=b'z' | b'A'..=b'Z' | b'0'..=b'9' | b'_' | b'$')
    )
}

enum Event {
    Open {
        pos: usize,
        expr_id: u32,
        order: usize,
    },
    Close {
        pos: usize,
        order: usize,
    },
}

fn apply_wrappers(unit_id: u32, src: &str, spans: &[WrapSpan]) -> String {
    if spans.is_empty() {
        return src.to_string();
    }
    let mut events = Vec::with_capacity(spans.len() * 2);
    for (order, s) in spans.iter().enumerate() {
        events.push(Event::Open {
            pos: s.start,
            expr_id: s.expr_id,
            order,
        });
        events.push(Event::Close { pos: s.end, order });
    }
    events.sort_by(|a, b| {
        let (pa, ka, oa) = match a {
            Event::Close { pos, order } => (*pos, 0u8, *order),
            Event::Open { pos, order, .. } => (*pos, 1u8, *order),
        };
        let (pb, kb, ob) = match b {
            Event::Close { pos, order } => (*pos, 0u8, *order),
            Event::Open { pos, order, .. } => (*pos, 1u8, *order),
        };
        pa.cmp(&pb)
            .then_with(|| ka.cmp(&kb))
            .then_with(|| if ka == 0 { ob.cmp(&oa) } else { oa.cmp(&ob) })
    });

    let mut out = String::with_capacity(src.len() + spans.len() * 28);
    let mut cursor = 0usize;
    for ev in events {
        let pos = match &ev {
            Event::Open { pos, .. } | Event::Close { pos, .. } => *pos,
        };
        if pos > cursor {
            out.push_str(&src[cursor..pos]);
            cursor = pos;
        }
        match ev {
            Event::Open { expr_id, .. } => {
                out.push_str(&format!("globalThis.__lyzeW({unit_id},{expr_id},("));
            }
            Event::Close { .. } => {
                out.push_str("))");
            }
        }
    }
    if cursor < src.len() {
        out.push_str(&src[cursor..]);
    }
    out
}
