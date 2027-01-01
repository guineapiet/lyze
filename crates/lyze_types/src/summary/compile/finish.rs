use std::collections::{HashMap, HashSet};

use crate::domain::{NanState, NumDomain};
use crate::ty::{ExportedTy, TypeId};

use super::super::ir::{
    BddArena, GuardAtom, GuardId, GuardedThrow, MAX_SYM_NODES, SymId, SymNode, ThrowKind,
};
use super::{CompiledSummary, SummaryCompiler};

impl<'a> SummaryCompiler<'a> {
    pub(super) fn finish(mut self, jsdoc_throws: &[TypeId]) -> CompiledSummary {
        self.merge_throws();
        let pred_corr = self.compute_pred_corr();
        let post_guard = self.can_return;

        let mut roots: Vec<GuardId> = vec![self.can_return, post_guard];
        for &(g, _, _) in &self.returns {
            roots.push(g);
        }
        for &(g, _) in &self.effects {
            roots.push(g);
        }
        for gt in &self.throws {
            roots.push(gt.guard);
        }
        if let Some((wt, wf)) = pred_corr {
            roots.push(wt);
            roots.push(wf);
        }

        let mut reachable: HashSet<SymId> = HashSet::new();
        let mut worklist: Vec<SymId> = Vec::new();
        for &(_, s, _) in &self.returns {
            if reachable.insert(s) {
                worklist.push(s);
            }
        }
        for &(_, s) in &self.effects {
            if reachable.insert(s) {
                worklist.push(s);
            }
        }
        for w in &self.param_elem_writes {
            match w {
                super::super::ir::ParamElemWrite::Elem { sym: Some(s), .. }
                | super::super::ir::ParamElemWrite::SpreadElem { sym: Some(s), .. } => {
                    if reachable.insert(*s) {
                        worklist.push(*s);
                    }
                }
                super::super::ir::ParamElemWrite::MapEntry {
                    key_sym, val_sym, ..
                } => {
                    if let Some(s) = key_sym
                        && reachable.insert(*s)
                    {
                        worklist.push(*s);
                    }
                    if let Some(s) = val_sym
                        && reachable.insert(*s)
                    {
                        worklist.push(*s);
                    }
                }
                _ => {}
            }
        }
        for &r in &roots {
            self.bdd.collect_syms(r, &mut |s| {
                if reachable.insert(s) {
                    worklist.push(s);
                }
            });
        }

        while let Some(s) = worklist.pop() {
            if let Some(node) = self.nodes.get(s.0 as usize) {
                match node {
                    SymNode::Prop { base, .. } => {
                        if reachable.insert(*base) {
                            worklist.push(*base);
                        }
                    }
                    SymNode::Unary { arg, .. } => {
                        if reachable.insert(*arg) {
                            worklist.push(*arg);
                        }
                    }
                    SymNode::Binary { lhs, rhs, .. } => {
                        if reachable.insert(*lhs) {
                            worklist.push(*lhs);
                        }
                        if reachable.insert(*rhs) {
                            worklist.push(*rhs);
                        }
                    }
                    SymNode::CallMethod { receiver, args, .. } => {
                        if reachable.insert(*receiver) {
                            worklist.push(*receiver);
                        }
                        for &a in args {
                            if reachable.insert(a) {
                                worklist.push(a);
                            }
                        }
                    }
                    SymNode::CallCallee { args, .. } => {
                        for &a in args {
                            if reachable.insert(a) {
                                worklist.push(a);
                            }
                        }
                    }
                    SymNode::Object(fields) => {
                        for (_, s) in fields {
                            if reachable.insert(*s) {
                                worklist.push(*s);
                            }
                        }
                    }
                    SymNode::Tuple(elems) => {
                        for &s in elems {
                            if reachable.insert(s) {
                                worklist.push(s);
                            }
                        }
                    }
                    SymNode::Phi(arms) => {
                        for &(g, sym) in arms {
                            if !roots.contains(&g) {
                                roots.push(g);
                            }
                            self.bdd.collect_syms(g, &mut |gs| {
                                if reachable.insert(gs) {
                                    worklist.push(gs);
                                }
                            });
                            if reachable.insert(sym) {
                                worklist.push(sym);
                            }
                        }
                    }
                    SymNode::Const(_) | SymNode::Param(_) | SymNode::This => {}
                }
            }
        }

        let mut kept: Vec<SymId> = reachable.into_iter().collect();
        kept.sort_by_key(|s| s.0);
        let was_truncated = kept.len() > MAX_SYM_NODES;
        if was_truncated {
            kept.truncate(MAX_SYM_NODES);
        }

        let mut sym_map: HashMap<SymId, SymId> = HashMap::new();
        let mut new_nodes: Vec<SymNode> =
            Vec::with_capacity(kept.len() + usize::from(was_truncated || self.capped));
        for old_id in kept {
            let new_id = SymId(new_nodes.len() as u16);
            sym_map.insert(old_id, new_id);
            new_nodes.push(self.nodes[old_id.0 as usize].clone());
        }

        let fallback_sym = if was_truncated || self.capped {
            let id = SymId(new_nodes.len() as u16);
            new_nodes.push(SymNode::Const(ExportedTy::Unknown));
            id
        } else {
            SymId(0)
        };

        let remap_sym = |s: SymId| sym_map.get(&s).copied().unwrap_or(fallback_sym);

        let (new_bdd, guard_map) = self.bdd.rebuild_canonical(&roots, remap_sym);
        let remap_g = |g: GuardId| guard_map.get(&g).copied().unwrap_or(GuardId::TRUE);

        for node in &mut new_nodes {
            match node {
                SymNode::Prop { base, .. } => *base = remap_sym(*base),
                SymNode::Unary { arg, .. } => *arg = remap_sym(*arg),
                SymNode::Binary { lhs, rhs, .. } => {
                    *lhs = remap_sym(*lhs);
                    *rhs = remap_sym(*rhs);
                }
                SymNode::CallMethod { receiver, args, .. } => {
                    *receiver = remap_sym(*receiver);
                    for a in args {
                        *a = remap_sym(*a);
                    }
                }
                SymNode::CallCallee { args, .. } => {
                    for a in args {
                        *a = remap_sym(*a);
                    }
                }
                SymNode::Object(fields) => {
                    for (_, s) in fields {
                        *s = remap_sym(*s);
                    }
                }
                SymNode::Tuple(elems) => {
                    for s in elems {
                        *s = remap_sym(*s);
                    }
                }
                SymNode::Phi(arms) => {
                    for (g, s) in arms {
                        *g = remap_g(*g);
                        *s = remap_sym(*s);
                    }
                }
                SymNode::Const(_) | SymNode::Param(_) | SymNode::This => {}
            }
        }

        let mut returns: Vec<(GuardId, SymId, _)> = self
            .returns
            .into_iter()
            .map(|(g, s, delta)| (remap_g(g), remap_sym(s), delta))
            .collect();
        let effects: Vec<(GuardId, SymId)> = self
            .effects
            .into_iter()
            .map(|(g, s)| (remap_g(g), remap_sym(s)))
            .collect();
        let can_return = remap_g(self.can_return);
        if (was_truncated || self.capped) && self.can_return != GuardId::FALSE {
            returns.push((GuardId::TRUE, fallback_sym, Vec::new()));
        }
        let post_guard = remap_g(post_guard);
        let throws: Vec<GuardedThrow> = self
            .throws
            .into_iter()
            .map(|gt| GuardedThrow {
                guard: remap_g(gt.guard),
                err_shape: gt.err_shape,
                kind: gt.kind,
            })
            .collect();
        let param_elem_writes: Vec<super::super::ir::ParamElemWrite> = self
            .param_elem_writes
            .into_iter()
            .map(|w| match w {
                super::super::ir::ParamElemWrite::Elem {
                    param,
                    sym,
                    fallback,
                } => super::super::ir::ParamElemWrite::Elem {
                    param,
                    sym: sym.map(remap_sym),
                    fallback,
                },
                super::super::ir::ParamElemWrite::SpreadElem {
                    param,
                    sym,
                    fallback,
                } => super::super::ir::ParamElemWrite::SpreadElem {
                    param,
                    sym: sym.map(remap_sym),
                    fallback,
                },
                super::super::ir::ParamElemWrite::MapEntry {
                    param,
                    key_sym,
                    val_sym,
                    key_fallback,
                    val_fallback,
                } => super::super::ir::ParamElemWrite::MapEntry {
                    param,
                    key_sym: key_sym.map(remap_sym),
                    val_sym: val_sym.map(remap_sym),
                    key_fallback,
                    val_fallback,
                },
            })
            .collect();
        let pred_corr = pred_corr.map(|(wt, wf)| (remap_g(wt), remap_g(wf)));

        let mut declared_throws: Vec<Box<str>> = throws
            .iter()
            .filter(|gt| matches!(gt.kind, ThrowKind::DomainFailure))
            .map(|gt| gt.err_shape.display_name().into())
            .collect();
        for &tid in jsdoc_throws {
            let exp = crate::ty::export_ty_nominal_ref(self.store, tid);
            match exp {
                ExportedTy::Object(obj) => {
                    if let Some(key) = obj.nominal {
                        declared_throws.push(key.name);
                    }
                }
                ExportedTy::Nominal(key) => {
                    declared_throws.push(key.name);
                }
                _ => {}
            }
        }
        declared_throws.sort();
        declared_throws.dedup();

        let inferred_params =
            compute_inferred_params(self.contracts.len(), &new_nodes, &new_bdd, post_guard);

        let _ = NanState::Absent;

        let mut guard_syms = HashSet::new();
        for &(g, _, _) in &returns {
            new_bdd.collect_syms(g, &mut |s| {
                guard_syms.insert(s);
            });
        }
        let guarded_this_fields: HashSet<Box<str>> = guard_syms
            .iter()
            .filter_map(|s| match new_nodes.get(s.0 as usize) {
                Some(SymNode::Prop { base, key })
                    if matches!(new_nodes.get(base.0 as usize), Some(SymNode::This)) =>
                {
                    Some(key.clone())
                }
                _ => None,
            })
            .collect();
        let ret_uses_guarded_or_mutated_this = returns.iter().any(|&(_, s, _)| {
            sym_uses_this_field(
                s,
                &new_nodes,
                &self.mutated_this_fields,
                &guarded_this_fields,
                0,
            )
        });
        let has_opaque_return = self.has_opaque_return
            || was_truncated
            || self.capped
            || ret_uses_guarded_or_mutated_this;
        if ret_uses_guarded_or_mutated_this {
            returns.clear();
        }

        let common_this_field_deltas: super::super::ir::HeapDelta =
            if let Some((_, _, first_deltas)) = returns.first() {
                let mut out = Vec::new();
                for (k, first_ty) in first_deltas {
                    let mut merged = first_ty.clone();
                    let mut in_all = true;
                    for (_, _, other_deltas) in &returns[1..] {
                        if let Some((_, other_ty)) = other_deltas.iter().find(|(ok, _)| ok == k) {
                            merged = union_exported_ty(merged, other_ty.clone());
                        } else {
                            in_all = false;
                            break;
                        }
                    }
                    if in_all {
                        out.push((k.clone(), merged));
                    }
                }
                out
            } else {
                Vec::new()
            };

        CompiledSummary {
            summary: super::super::ir::ExportedFnSummary {
                nodes: new_nodes,
                bdd: new_bdd,
                returns,
                effects,
                can_return,
                throws,
                post_guard,
                pred_corr,
                params: self.contracts,
                inferred_params,
                param_field_deltas: self.param_field_deltas,
                param_elem_writes,
                this_field_deltas: common_this_field_deltas,
                is_async: self.is_async,
                has_opaque_return,
            },
            throw_messages: self.throw_messages,
            declared_throws,
        }
    }
}

pub(super) fn union_exported_ty(a: ExportedTy, b: ExportedTy) -> ExportedTy {
    if a == b {
        return a;
    }
    let mut members = Vec::new();
    match a {
        ExportedTy::Union(ms) => members.extend(ms),
        other => members.push(other),
    }
    match b {
        ExportedTy::Union(ms) => {
            for m in ms {
                if !members.contains(&m) {
                    members.push(m);
                }
            }
        }
        other => {
            if !members.contains(&other) {
                members.push(other);
            }
        }
    }
    if members.len() == 1 {
        members.pop().unwrap_or(ExportedTy::Unknown)
    } else {
        ExportedTy::Union(members)
    }
}

fn compute_inferred_params(
    param_count: usize,
    nodes: &[SymNode],
    bdd: &BddArena,
    post_guard: GuardId,
) -> Vec<Option<ExportedTy>> {
    let mut out: Vec<Option<ExportedTy>> = vec![None; param_count];
    if post_guard.0 < 2 {
        return out;
    }
    for (atom, negated) in bdd.extract_signed_conjuncts(post_guard) {
        let Some(SymNode::Param(pidx)) = nodes.get(atom.primary_sym().0 as usize) else {
            continue;
        };
        let i = *pidx as usize;
        if i >= out.len() {
            continue;
        }
        match atom {
            GuardAtom::TypeOf { tag, .. } if !negated => {
                let ty = match tag.as_ref() {
                    "string" => Some(ExportedTy::String),
                    "number" => Some(ExportedTy::Number),
                    "boolean" => Some(ExportedTy::Boolean),
                    "bigint" => Some(ExportedTy::BigInt),
                    "symbol" => Some(ExportedTy::Symbol),
                    "undefined" => Some(ExportedTy::Undefined),
                    _ => None,
                };
                if let Some(t) = ty {
                    out[i] = Some(t);
                }
            }
            GuardAtom::RelCmp { mask, rhs, .. } => {
                if let Some(SymNode::Const(ExportedTy::NumberLiteral(bits))) =
                    nodes.get(rhs.0 as usize)
                {
                    let eff_mask = if negated { mask.complement() } else { mask };
                    let base = match out[i].take() {
                        Some(ExportedTy::RefinedNumber(nd)) => nd,
                        _ => NumDomain::top(),
                    };
                    let narrowed = base.narrow_cmp(eff_mask, f64::from_bits(*bits));
                    if !narrowed.is_bottom() {
                        out[i] = Some(ExportedTy::RefinedNumber(narrowed));
                    }
                }
            }
            GuardAtom::InNumDomain { domain, .. } if !negated => {
                let base = match out[i].take() {
                    Some(ExportedTy::RefinedNumber(nd)) => nd,
                    _ => NumDomain::top(),
                };
                let narrowed = base.intersect(&domain);
                if !narrowed.is_bottom() {
                    out[i] = Some(ExportedTy::RefinedNumber(narrowed));
                }
            }
            GuardAtom::InStrDomain { domain, .. } if !negated => {
                out[i] = Some(ExportedTy::RefinedString(domain));
            }
            GuardAtom::InBigIntDomain { domain, .. } if !negated => {
                out[i] = Some(ExportedTy::RefinedBigInt(domain));
            }
            _ => {}
        }
    }
    out
}

fn sym_uses_this_field(
    sym: SymId,
    nodes: &[SymNode],
    mutated: &HashSet<Box<str>>,
    guarded: &HashSet<Box<str>>,
    depth: usize,
) -> bool {
    if depth > 16 {
        return false;
    }
    match nodes.get(sym.0 as usize) {
        Some(SymNode::Prop { base, key }) => {
            if matches!(nodes.get(base.0 as usize), Some(SymNode::This))
                && (mutated.contains(key) || guarded.contains(key))
            {
                return true;
            }
            sym_uses_this_field(*base, nodes, mutated, guarded, depth + 1)
        }
        Some(SymNode::Phi(arms)) => arms
            .iter()
            .any(|&(_, s)| sym_uses_this_field(s, nodes, mutated, guarded, depth + 1)),
        Some(SymNode::Unary { arg, .. }) => {
            sym_uses_this_field(*arg, nodes, mutated, guarded, depth + 1)
        }
        _ => false,
    }
}
