use std::collections::HashSet;

use lyze_check::InferredUnit;
use lyze_hir::{BindingId, CallArg, Expr, ExprId, HirSourceMap, HirUnit, Pattern, Stmt};
use lyze_types::{Ty, TypeId, TypeStore, list_properties, lookup_member_on_type};

use crate::completion_scan::CompletionReceiver;
use crate::suggested_pool::{
    HOF_ELEMENT_METHODS, MAX_SUGGESTED_CANDIDATES, UNIVERSAL_OBJECT_PROPS,
    candidate_satisfies_structural, has_distinguishing_members,
};
pub(crate) use crate::suggested_pool::{
    SuggestedCandidate, format_suggested_hover_note, is_candidate_eligible_ty,
    is_open_structural_object, is_placeholder_structural_sig, match_structural_candidates,
};

const MAX_PROPAGATION_DEPTH: usize = 6;

const ARRAY_PRESERVING_METHODS: &[&str] = &[
    "filter",
    "slice",
    "toSorted",
    "sort",
    "reverse",
    "toReversed",
    "concat",
    "splice",
    "toSpliced",
];

fn friendly_label(store: &TypeStore, ty: TypeId) -> String {
    match store.get(ty) {
        Ty::String | Ty::StringLiteral(_) | Ty::RefinedString(_) => "string".to_string(),
        Ty::Number | Ty::NumberLiteral(_) | Ty::RefinedNumber(_) => "number".to_string(),
        Ty::Boolean | Ty::BoolLiteral(_) => "boolean".to_string(),
        Ty::BigInt | Ty::RefinedBigInt(_) => "bigint".to_string(),
        Ty::Array(_) => store.display_concise(ty),
        Ty::Map(_, _) => "Map".to_string(),
        Ty::Set(_) => "Set".to_string(),
        Ty::Promise(_) => "Promise".to_string(),
        Ty::Object(o) => {
            if let Some(nom) = o.nominal {
                store.nominal_name(nom).to_string()
            } else {
                store.display_concise(ty)
            }
        }
        _ => store.display_concise(ty),
    }
}

fn dedup_and_cap(cands: Vec<SuggestedCandidate>) -> Vec<SuggestedCandidate> {
    let mut seen = HashSet::new();
    let mut out = Vec::new();
    for c in cands {
        if seen.insert(c.label.clone()) {
            out.push(c);
        }
    }
    if out.is_empty() || out.len() > MAX_SUGGESTED_CANDIDATES {
        Vec::new()
    } else {
        out
    }
}

fn extract_element_type(store: &mut TypeStore, container_ty: TypeId) -> Option<TypeId> {
    match store.get(container_ty).clone() {
        Ty::Array(elem) | Ty::Set(elem) => Some(elem),
        Ty::Tuple(items) if !items.is_empty() => Some(store.union(items)),
        Ty::String | Ty::StringLiteral(_) | Ty::RefinedString(_) => Some(TypeStore::STRING),
        _ => {
            let next_ty = lookup_member_on_type(store, container_ty, "next")?;
            let Ty::Callable(c) = store.get(next_ty).clone() else {
                return None;
            };
            let ret = c.call_sigs.first()?.ret;
            lookup_member_on_type(store, ret, "value")
        }
    }
}

fn find_var_decl_init(hir: &HirUnit, bid: BindingId) -> Option<ExprId> {
    for stmt in &hir.stmts {
        let Stmt::VarDecl { declarators, .. } = stmt else {
            continue;
        };
        for decl in declarators {
            if let Pattern::Ident(decl_bid) = decl.pattern
                && decl_bid == bid
            {
                return decl.init;
            }
        }
    }
    None
}

fn find_hof_callback_info(hir: &HirUnit, bid: BindingId) -> Option<(ExprId, String)> {
    for expr in &hir.exprs {
        let Expr::Call { callee, args, .. } = expr else {
            continue;
        };
        let Some(Expr::Member { object, prop, .. }) = hir.exprs.get(callee.0 as usize) else {
            continue;
        };
        if !HOF_ELEMENT_METHODS.contains(&prop.as_ref()) {
            continue;
        }
        let Some(CallArg::Expr(cb_expr_id)) = args.first() else {
            continue;
        };
        let Some(Expr::Function(func)) = hir.exprs.get(cb_expr_id.0 as usize) else {
            continue;
        };
        let matches_param = match prop.as_ref() {
            "reduce" | "reduceRight" => func.params.get(1).is_some_and(|p| p.binding == Some(bid)),
            "toSorted" | "sort" => {
                func.params.first().is_some_and(|p| p.binding == Some(bid))
                    || func.params.get(1).is_some_and(|p| p.binding == Some(bid))
            }
            _ => func.params.first().is_some_and(|p| p.binding == Some(bid)),
        };
        if matches_param {
            return Some((*object, prop.to_string()));
        }
    }
    None
}

fn collect_hir_demanded_props(hir: &HirUnit, bid: BindingId) -> Vec<(String, bool)> {
    let mut props: Vec<(String, bool)> = Vec::new();
    for (idx, expr) in hir.exprs.iter().enumerate() {
        let Expr::Member { object, prop, .. } = expr else {
            continue;
        };
        if UNIVERSAL_OBJECT_PROPS.contains(&prop.as_ref()) {
            continue;
        }
        let Some(Expr::Ident { ref_id }) = hir.exprs.get(object.0 as usize) else {
            continue;
        };
        let Some(r) = hir.references.get(ref_id.0 as usize) else {
            continue;
        };
        if r.resolved != Some(bid) {
            continue;
        }
        let is_call = hir
            .exprs
            .iter()
            .any(|e| matches!(e, Expr::Call { callee, .. } if callee.0 as usize == idx));
        if !props.iter().any(|(n, _)| n == prop.as_ref()) {
            props.push((prop.to_string(), is_call));
        }
    }
    props
}

pub(crate) fn collect_demanded_member_names(hir: &HirUnit, bid: BindingId) -> Vec<(String, bool)> {
    collect_hir_demanded_props(hir, bid)
}

fn filter_by_hir_demands(
    store: &mut TypeStore,
    cands: Vec<SuggestedCandidate>,
    hir: &HirUnit,
    bid: BindingId,
) -> Vec<SuggestedCandidate> {
    let demanded = collect_hir_demanded_props(hir, bid);
    if demanded.is_empty() {
        return cands;
    }
    let filtered: Vec<SuggestedCandidate> = cands
        .into_iter()
        .filter(|c| {
            demanded.iter().all(|(prop, is_call)| {
                let Some(mty) = lookup_member_on_type(store, c.ty, prop) else {
                    return false;
                };
                if *is_call {
                    matches!(store.get(mty), Ty::Callable(_))
                } else {
                    true
                }
            })
        })
        .collect();
    dedup_and_cap(filtered)
}

fn filter_by_structural(
    store: &mut TypeStore,
    cands: Vec<SuggestedCandidate>,
    structural_ty: TypeId,
) -> Vec<SuggestedCandidate> {
    if !has_distinguishing_members(store, structural_ty) {
        return cands;
    }
    let filtered: Vec<SuggestedCandidate> = cands
        .into_iter()
        .filter(|c| candidate_satisfies_structural(store, c.ty, structural_ty))
        .collect();
    dedup_and_cap(filtered)
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn suggest_for_binding(
    hir: &HirUnit,
    source_map: &HirSourceMap,
    store: &mut TypeStore,
    binding_types: &[TypeId],
    expr_types: &[TypeId],
    bid: BindingId,
    include_dom: bool,
    depth: usize,
) -> Vec<SuggestedCandidate> {
    if depth >= MAX_PROPAGATION_DEPTH {
        return Vec::new();
    }
    let bty = binding_types
        .get(bid.0 as usize)
        .copied()
        .unwrap_or(TypeStore::UNKNOWN);
    if !is_candidate_eligible_ty(store, bty) {
        return Vec::new();
    }

    if let Some((recv_expr, _method)) = find_hof_callback_info(hir, bid) {
        let recv_cands = suggest_for_expr(
            hir,
            source_map,
            store,
            binding_types,
            expr_types,
            recv_expr,
            include_dom,
            depth + 1,
        );
        if !recv_cands.is_empty() {
            let mut elem_cands = Vec::new();
            for rc in recv_cands {
                if let Some(elem_ty) = extract_element_type(store, rc.ty)
                    && !matches!(store.get(elem_ty), Ty::Unknown | Ty::Dynamic(_) | Ty::Never)
                {
                    let label = friendly_label(store, elem_ty);
                    elem_cands.push(SuggestedCandidate { label, ty: elem_ty });
                }
            }
            let deduped = filter_by_structural(store, dedup_and_cap(elem_cands), bty);
            if !deduped.is_empty() {
                return filter_by_hir_demands(store, deduped, hir, bid);
            }
        }
    }

    if let Some(init_expr) = find_var_decl_init(hir, bid) {
        let init_cands = suggest_for_expr(
            hir,
            source_map,
            store,
            binding_types,
            expr_types,
            init_expr,
            include_dom,
            depth + 1,
        );
        if !init_cands.is_empty() {
            let narrowed = filter_by_structural(store, init_cands, bty);
            return filter_by_hir_demands(store, narrowed, hir, bid);
        }
    }

    let cands = match_structural_candidates(store, bty, include_dom);
    filter_by_hir_demands(store, cands, hir, bid)
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn suggest_for_expr(
    hir: &HirUnit,
    source_map: &HirSourceMap,
    store: &mut TypeStore,
    binding_types: &[TypeId],
    expr_types: &[TypeId],
    expr_id: ExprId,
    include_dom: bool,
    depth: usize,
) -> Vec<SuggestedCandidate> {
    if depth >= MAX_PROPAGATION_DEPTH {
        return Vec::new();
    }
    let expr_ty = expr_types
        .get(expr_id.0 as usize)
        .copied()
        .unwrap_or(TypeStore::UNKNOWN);
    if !is_candidate_eligible_ty(store, expr_ty) {
        return Vec::new();
    }

    match hir.exprs.get(expr_id.0 as usize) {
        Some(Expr::Ident { ref_id }) => {
            if let Some(bid) = hir
                .references
                .get(ref_id.0 as usize)
                .and_then(|r| r.resolved)
            {
                return suggest_for_binding(
                    hir,
                    source_map,
                    store,
                    binding_types,
                    expr_types,
                    bid,
                    include_dom,
                    depth + 1,
                );
            }
        }
        Some(Expr::Call { callee, args, .. }) => {
            if let Some(Expr::Member { object, prop, .. }) = hir.exprs.get(callee.0 as usize) {
                let recv_cands = suggest_for_expr(
                    hir,
                    source_map,
                    store,
                    binding_types,
                    expr_types,
                    *object,
                    include_dom,
                    depth + 1,
                );
                if !recv_cands.is_empty() {
                    let mut out = Vec::new();
                    for rc in recv_cands {
                        if let Some(next_cand) =
                            propagate_method_call(store, expr_types, &rc, prop, args)
                        {
                            out.push(next_cand);
                        }
                    }
                    return filter_by_structural(store, dedup_and_cap(out), expr_ty);
                }
            }
        }
        _ => {}
    }

    match_structural_candidates(store, expr_ty, include_dom)
}

fn propagate_method_call(
    store: &mut TypeStore,
    expr_types: &[TypeId],
    recv: &SuggestedCandidate,
    prop: &str,
    args: &[CallArg],
) -> Option<SuggestedCandidate> {
    if let Ty::Array(elem_ty) = store.get(recv.ty).clone() {
        if ARRAY_PRESERVING_METHODS.contains(&prop) {
            let label = friendly_label(store, recv.ty);
            return Some(SuggestedCandidate {
                label,
                ty: store.array(elem_ty),
            });
        }
        if prop == "map" {
            let ret_elem = args
                .first()
                .and_then(|arg| match arg {
                    CallArg::Expr(id) => expr_types.get(id.0 as usize).copied(),
                    CallArg::Spread(_) => None,
                })
                .and_then(|cb_ty| match store.get(cb_ty) {
                    Ty::Callable(c) => c.call_sigs.first().map(|s| s.ret),
                    _ => None,
                })
                .filter(|&t| {
                    !matches!(
                        store.get(t),
                        Ty::Unknown | Ty::Dynamic(_) | Ty::Never | Ty::TypeParam(_)
                    )
                })
                .unwrap_or(TypeStore::UNKNOWN);
            let arr_ty = store.array(ret_elem);
            let label = if ret_elem == TypeStore::UNKNOWN {
                "Array".to_string()
            } else {
                store.display_concise(arr_ty)
            };
            return Some(SuggestedCandidate { label, ty: arr_ty });
        }
    }

    let member_ty = lookup_member_on_type(store, recv.ty, prop)?;
    let Ty::Callable(c) = store.get(member_ty).clone() else {
        return None;
    };
    let ret_ty = c.call_sigs.first()?.ret;
    if matches!(
        store.get(ret_ty),
        Ty::Unknown | Ty::Dynamic(_) | Ty::Never | Ty::Undefined | Ty::TypeParam(_)
    ) {
        return None;
    }
    let label = friendly_label(store, ret_ty);
    Some(SuggestedCandidate { label, ty: ret_ty })
}

pub(crate) fn suggest_for_unit_binding(
    unit: &InferredUnit,
    bid: BindingId,
    include_dom: bool,
) -> Vec<SuggestedCandidate> {
    let mut store = unit.inference.store.clone();
    suggest_for_binding(
        &unit.hir,
        &unit.source_map,
        &mut store,
        &unit.inference.binding_types,
        &unit.inference.expr_types,
        bid,
        include_dom,
        0,
    )
}

pub(crate) fn suggest_for_unit_expr(
    unit: &InferredUnit,
    expr_id: ExprId,
    include_dom: bool,
) -> Vec<SuggestedCandidate> {
    let mut store = unit.inference.store.clone();
    suggest_for_expr(
        &unit.hir,
        &unit.source_map,
        &mut store,
        &unit.inference.binding_types,
        &unit.inference.expr_types,
        expr_id,
        include_dom,
        0,
    )
}

pub(crate) fn suggest_for_completion_receiver(
    hir: &HirUnit,
    source_map: &HirSourceMap,
    store: &mut TypeStore,
    binding_types: &[TypeId],
    expr_types: &[TypeId],
    recv: &CompletionReceiver<'_>,
    include_dom: bool,
) -> Vec<SuggestedCandidate> {
    let (mut cands, trailing): (Vec<SuggestedCandidate>, &[(&str, bool)]) = match recv {
        CompletionReceiver::Chain(segments) => {
            let Some(&(root_name, _)) = segments.first() else {
                return Vec::new();
            };
            let Some(bidx) = hir
                .bindings
                .iter()
                .rposition(|b| b.name.as_ref() == root_name)
            else {
                return Vec::new();
            };
            let cands = suggest_for_binding(
                hir,
                source_map,
                store,
                binding_types,
                expr_types,
                BindingId(bidx as u32),
                include_dom,
                0,
            );
            (cands, &segments[1..])
        }
        CompletionReceiver::Call {
            close_paren,
            trailing,
            ..
        } => {
            let target_end = (*close_paren + 1) as u32;
            let Some(expr_id) = hir.exprs.iter().enumerate().find_map(|(idx, expr)| {
                if !matches!(expr, Expr::Call { .. }) {
                    return None;
                }
                let span = source_map.expr_spans.get(idx)?;
                (span.end == target_end).then_some(ExprId(idx as u32))
            }) else {
                return Vec::new();
            };
            let cands = suggest_for_expr(
                hir,
                source_map,
                store,
                binding_types,
                expr_types,
                expr_id,
                include_dom,
                0,
            );
            (cands, trailing)
        }
    };

    for &(seg_name, _) in trailing {
        let mut next = Vec::new();
        for c in cands {
            if let Some(prop_ty) = lookup_member_on_type(store, c.ty, seg_name)
                && !matches!(store.get(prop_ty), Ty::Unknown | Ty::Dynamic(_) | Ty::Never)
            {
                let label = friendly_label(store, prop_ty);
                next.push(SuggestedCandidate { label, ty: prop_ty });
            }
        }
        cands = dedup_and_cap(next);
        if cands.is_empty() {
            return Vec::new();
        }
    }
    cands
}

pub(crate) fn collect_suggested_prop_providers(
    store: &mut TypeStore,
    candidates: &[SuggestedCandidate],
) -> Vec<(String, TypeId, Vec<String>)> {
    let mut order: Vec<String> = Vec::new();
    let mut tys: Vec<TypeId> = Vec::new();
    let mut providers: Vec<Vec<String>> = Vec::new();

    for cand in candidates {
        for (name, prop_ty) in list_properties(store, cand.ty) {
            let name_s = name.to_string();
            if let Some(pos) = order.iter().position(|n| n == &name_s) {
                if !providers[pos].iter().any(|p| p == &cand.label) {
                    providers[pos].push(cand.label.clone());
                }
            } else {
                order.push(name_s);
                tys.push(prop_ty);
                providers.push(vec![cand.label.clone()]);
            }
        }
    }

    order
        .into_iter()
        .zip(tys)
        .zip(providers)
        .map(|((n, t), p)| (n, t, p))
        .collect()
}
