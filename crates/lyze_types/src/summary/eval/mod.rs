mod calls;
mod guard;
mod ops;

use std::collections::{HashMap, HashSet};

use guard::{eval_guard_memo, eval_guard_with_union_split, refine_sym_under_guard};
use ops::eval_binary;
pub(crate) use ops::is_null_proto_no_prim;
pub use ops::{eval_inline_add_throw, eval_inline_bigint_op_throw, eval_inline_template_throw};

use crate::ty::{Ty, TypeId, TypeStore, import_ty};

use super::ir::{
    ErrShape, ExportedFnSummary, GuardAtom, GuardId, HeapDelta, MAX_INSTANTIATION_DEPTH, SymId,
    SymNode, SymUnaryOp, ThrowKind, ThrowState,
};

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum Truth3 {
    True,
    False,
    Maybe,
}

impl Truth3 {
    pub fn or(self, other: Self) -> Self {
        match (self, other) {
            (Self::True, _) | (_, Self::True) => Self::True,
            (Self::False, Self::False) => Self::False,
            _ => Self::Maybe,
        }
    }

    pub fn and(self, other: Self) -> Self {
        match (self, other) {
            (Self::False, _) | (_, Self::False) => Self::False,
            (Self::True, Self::True) => Self::True,
            _ => Self::Maybe,
        }
    }
}

impl std::ops::Not for Truth3 {
    type Output = Self;

    fn not(self) -> Self {
        match self {
            Self::True => Self::False,
            Self::False => Self::True,
            Self::Maybe => Self::Maybe,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SummaryContractViolation {
    ArgMismatch {
        actual: TypeId,
        expected: TypeId,
        param_name: Box<str>,
    },
    NanArith {
        op_str: Box<str>,
        lhs: TypeId,
        rhs: TypeId,
    },
}

type NodeEvalEffects = (
    Vec<ErrShape>,
    Vec<ErrShape>,
    Vec<SummaryContractViolation>,
    bool,
);

pub struct CallEvalResult {
    pub ret: TypeId,
    pub throw_state: ThrowState,
    pub domain_throws: Vec<ErrShape>,
    pub post_narrowings: Vec<(usize, GuardAtom)>,
    pub heap_delta: HeapDelta,
    pub return_arm_deltas: Vec<(TypeId, HeapDelta)>,
    pub violations: Vec<SummaryContractViolation>,
}

pub fn eval_fn_summary(
    store: &mut TypeStore,
    summary: &ExportedFnSummary,
    args: &[TypeId],
    depth: u8,
) -> CallEvalResult {
    eval_fn_summary_with_this(store, summary, args, None, depth)
}

pub(crate) fn eval_summary_sym(
    store: &mut TypeStore,
    summary: &ExportedFnSummary,
    sym: SymId,
    args: &[TypeId],
) -> TypeId {
    let target = sym.0 as usize;
    if target >= summary.nodes.len() {
        return TypeStore::UNKNOWN;
    }
    let mut vals = Vec::with_capacity(target + 1);
    let mut implicit_throws = Vec::new();
    let mut implicit_domain_throws = Vec::new();
    let mut violations = Vec::new();
    let mut implicit_always = false;
    for node in &summary.nodes[..=target] {
        let v = eval_node(
            store,
            summary,
            node,
            &vals,
            args,
            None,
            0,
            &mut implicit_throws,
            &mut implicit_domain_throws,
            &mut violations,
            &mut implicit_always,
        );
        vals.push(v);
    }
    vals.get(target).copied().unwrap_or(TypeStore::UNKNOWN)
}

pub fn eval_fn_summary_with_this(
    store: &mut TypeStore,
    summary: &ExportedFnSummary,
    args: &[TypeId],
    this_ty: Option<TypeId>,
    depth: u8,
) -> CallEvalResult {
    if depth >= MAX_INSTANTIATION_DEPTH {
        return CallEvalResult {
            ret: TypeStore::UNKNOWN,
            throw_state: ThrowState::May(Vec::new()),
            domain_throws: Vec::new(),
            post_narrowings: Vec::new(),
            heap_delta: Vec::new(),
            return_arm_deltas: Vec::new(),
            violations: Vec::new(),
        };
    }

    let mut node_implicit_throws: Vec<NodeEvalEffects> = Vec::with_capacity(summary.nodes.len());

    let mut vals: Vec<TypeId> = Vec::with_capacity(summary.nodes.len());
    for node in &summary.nodes {
        let mut node_throws = Vec::new();
        let mut node_domain_throws = Vec::new();
        let mut node_violations = Vec::new();
        let mut node_always = false;
        let ty = eval_node(
            store,
            summary,
            node,
            &vals,
            args,
            this_ty,
            depth,
            &mut node_throws,
            &mut node_domain_throws,
            &mut node_violations,
            &mut node_always,
        );
        vals.push(ty);
        node_implicit_throws.push((
            node_throws,
            node_domain_throws,
            node_violations,
            node_always,
        ));
    }

    let mut guard_memo = HashMap::new();
    let can_ret_truth =
        eval_guard_with_union_split(store, summary, summary.can_return, &vals, &mut guard_memo);
    let mut active_throws: Vec<ErrShape> = Vec::new();
    let mut active_domain_throws: Vec<ErrShape> = Vec::new();
    for gt in &summary.throws {
        let t = eval_guard_with_union_split(store, summary, gt.guard, &vals, &mut guard_memo);
        if t != Truth3::False {
            active_throws.push(gt.err_shape.clone());
            if matches!(gt.kind, ThrowKind::DomainFailure) {
                active_domain_throws.push(gt.err_shape.clone());
            }
        }
    }

    let mut reachable_arms = 0usize;
    let mut all_reachable_arms_throw = true;
    let mut active_violations: Vec<SummaryContractViolation> = Vec::new();
    let mut arm_info: Vec<(GuardId, SymId, &HeapDelta, bool)> = Vec::new();
    for (g, s, delta) in &summary.returns {
        if eval_guard_memo(store, summary, *g, &vals, &mut guard_memo) != Truth3::False {
            reachable_arms += 1;
            let mut visited = HashSet::new();
            let arm_always = collect_sym_implicit_throws(
                store,
                summary,
                *s,
                &vals,
                &node_implicit_throws,
                &mut guard_memo,
                &mut visited,
                &mut active_throws,
                &mut active_domain_throws,
                &mut active_violations,
            );
            if !arm_always {
                all_reachable_arms_throw = false;
            }
            arm_info.push((*g, *s, delta, arm_always));
        }
    }

    let mut effect_always_throw = false;
    if depth < 2 {
        for (g, s) in &summary.effects {
            let g_truth = eval_guard_memo(store, summary, *g, &vals, &mut guard_memo);
            if g_truth != Truth3::False {
                let mut visited = HashSet::new();
                let eff_always = collect_sym_implicit_throws(
                    store,
                    summary,
                    *s,
                    &vals,
                    &node_implicit_throws,
                    &mut guard_memo,
                    &mut visited,
                    &mut active_throws,
                    &mut active_domain_throws,
                    &mut active_violations,
                );
                if g_truth == Truth3::True && eff_always {
                    effect_always_throw = true;
                }
            }
        }
    }

    let implicit_all_throw =
        (reachable_arms > 0 && all_reachable_arms_throw) || effect_always_throw;

    let throw_state = if active_throws.is_empty() {
        ThrowState::Never
    } else if can_ret_truth == Truth3::False || implicit_all_throw {
        ThrowState::Always(active_throws)
    } else {
        ThrowState::May(active_throws)
    };

    let mut return_arm_deltas: Vec<(TypeId, HeapDelta)> = Vec::new();
    let mut active_deltas: Vec<&HeapDelta> = Vec::new();
    let ret = if matches!(throw_state, ThrowState::Always(_)) {
        TypeStore::NEVER
    } else if summary.returns.is_empty() {
        TypeStore::VOID
    } else {
        let mut ret_tys = Vec::new();
        for (g, s, delta, arm_always) in arm_info {
            if !arm_always && let Some(&v) = vals.get(s.0 as usize) {
                let refined = refine_sym_under_guard(store, summary, g, s, v);
                ret_tys.push(refined);
                active_deltas.push(delta);
                if !delta.is_empty() {
                    return_arm_deltas.push((refined, delta.clone()));
                }
            }
        }
        if ret_tys.is_empty() {
            TypeStore::VOID
        } else {
            let u = store.union(ret_tys);
            if summary.is_async {
                let inner = store.awaited(u);
                store.promise(inner)
            } else {
                u
            }
        }
    };

    let heap_delta = if active_deltas.len() == 1 {
        active_deltas[0].clone()
    } else if active_deltas.len() > 1 {
        let mut keys: Vec<Box<str>> = Vec::new();
        for delta in &active_deltas {
            for (k, _) in *delta {
                if !keys.contains(k) {
                    keys.push(k.clone());
                }
            }
        }
        let mut merged = Vec::with_capacity(keys.len());
        for k in keys {
            let mut tys: Vec<TypeId> = Vec::new();
            let mut missing_branch = false;
            for delta in &active_deltas {
                if let Some((_, exp_ty)) = delta.iter().find(|(dk, _)| dk == &k) {
                    tys.push(import_ty(store, exp_ty));
                } else {
                    missing_branch = true;
                }
            }
            if missing_branch {
                if let Some(tt) = this_ty
                    && let Ty::Object(obj) = store.get(tt)
                    && let Some(prop) = obj.properties.iter().find(|p| p.name == k)
                {
                    tys.push(prop.ty);
                } else {
                    tys.push(TypeStore::UNKNOWN);
                }
            }
            let joined = store.union(tys);
            merged.push((k, crate::ty::export_ty_nominal_ref(store, joined)));
        }
        merged
    } else {
        Vec::new()
    };

    let mut post_narrowings = Vec::new();
    if !matches!(throw_state, ThrowState::Always(_)) && summary.post_guard.0 >= 2 {
        for atom in summary.bdd.extract_conjuncts(summary.post_guard) {
            if let Some(SymNode::Param(pidx)) = summary.nodes.get(atom.primary_sym().0 as usize) {
                post_narrowings.push((*pidx as usize, atom));
            }
        }
    }

    CallEvalResult {
        ret,
        throw_state,
        domain_throws: active_domain_throws,
        post_narrowings,
        heap_delta,
        return_arm_deltas,
        violations: active_violations,
    }
}

#[allow(clippy::too_many_arguments)]
fn collect_sym_implicit_throws(
    store: &TypeStore,
    summary: &ExportedFnSummary,
    s: SymId,
    vals: &[TypeId],
    node_implicit_throws: &[NodeEvalEffects],
    guard_memo: &mut HashMap<GuardId, Truth3>,
    visited: &mut HashSet<SymId>,
    out: &mut Vec<ErrShape>,
    domain_out: &mut Vec<ErrShape>,
    viol_out: &mut Vec<SummaryContractViolation>,
) -> bool {
    if !visited.insert(s) {
        return false;
    }
    let Some(node) = summary.nodes.get(s.0 as usize) else {
        return false;
    };
    let mut always = false;
    if let Some((errs, d_errs, viols, node_always)) = node_implicit_throws.get(s.0 as usize) {
        out.extend(errs.iter().cloned());
        domain_out.extend(d_errs.iter().cloned());
        viol_out.extend(viols.iter().cloned());
        if *node_always {
            always = true;
        }
    }
    match node {
        SymNode::Prop { base, .. } => {
            always |= collect_sym_implicit_throws(
                store,
                summary,
                *base,
                vals,
                node_implicit_throws,
                guard_memo,
                visited,
                out,
                domain_out,
                viol_out,
            );
        }
        SymNode::Unary { arg, .. } => {
            always |= collect_sym_implicit_throws(
                store,
                summary,
                *arg,
                vals,
                node_implicit_throws,
                guard_memo,
                visited,
                out,
                domain_out,
                viol_out,
            );
        }
        SymNode::Binary { lhs, rhs, .. } => {
            always |= collect_sym_implicit_throws(
                store,
                summary,
                *lhs,
                vals,
                node_implicit_throws,
                guard_memo,
                visited,
                out,
                domain_out,
                viol_out,
            );
            always |= collect_sym_implicit_throws(
                store,
                summary,
                *rhs,
                vals,
                node_implicit_throws,
                guard_memo,
                visited,
                out,
                domain_out,
                viol_out,
            );
        }
        SymNode::CallMethod { receiver, args, .. } => {
            always |= collect_sym_implicit_throws(
                store,
                summary,
                *receiver,
                vals,
                node_implicit_throws,
                guard_memo,
                visited,
                out,
                domain_out,
                viol_out,
            );
            for &a in args {
                always |= collect_sym_implicit_throws(
                    store,
                    summary,
                    a,
                    vals,
                    node_implicit_throws,
                    guard_memo,
                    visited,
                    out,
                    domain_out,
                    viol_out,
                );
            }
        }
        SymNode::CallCallee { args, .. } => {
            for &a in args {
                always |= collect_sym_implicit_throws(
                    store,
                    summary,
                    a,
                    vals,
                    node_implicit_throws,
                    guard_memo,
                    visited,
                    out,
                    domain_out,
                    viol_out,
                );
            }
        }
        SymNode::Object(fields) => {
            for &(_, s) in fields {
                always |= collect_sym_implicit_throws(
                    store,
                    summary,
                    s,
                    vals,
                    node_implicit_throws,
                    guard_memo,
                    visited,
                    out,
                    domain_out,
                    viol_out,
                );
            }
        }
        SymNode::Tuple(elems) => {
            for &s in elems {
                always |= collect_sym_implicit_throws(
                    store,
                    summary,
                    s,
                    vals,
                    node_implicit_throws,
                    guard_memo,
                    visited,
                    out,
                    domain_out,
                    viol_out,
                );
            }
        }
        SymNode::Phi(arms) => {
            let mut reachable = 0usize;
            let mut all_throw = true;
            for &(g, sym) in arms {
                if eval_guard_memo(store, summary, g, vals, guard_memo) != Truth3::False {
                    reachable += 1;
                    let arm_throws = collect_sym_implicit_throws(
                        store,
                        summary,
                        sym,
                        vals,
                        node_implicit_throws,
                        guard_memo,
                        visited,
                        out,
                        domain_out,
                        viol_out,
                    );
                    if !arm_throws {
                        all_throw = false;
                    }
                }
            }
            if reachable > 0 && all_throw {
                always = true;
            }
        }
        SymNode::Const(_) | SymNode::Param(_) | SymNode::This => {}
    }
    always
}

#[allow(clippy::too_many_arguments)]
fn eval_node(
    store: &mut TypeStore,
    summary: &ExportedFnSummary,
    node: &SymNode,
    vals: &[TypeId],
    args: &[TypeId],
    this_ty: Option<TypeId>,
    depth: u8,
    implicit_throws: &mut Vec<ErrShape>,
    implicit_domain_throws: &mut Vec<ErrShape>,
    violations: &mut Vec<SummaryContractViolation>,
    implicit_always: &mut bool,
) -> TypeId {
    match node {
        SymNode::Const(exp) => import_ty(store, exp),
        SymNode::Param(i) => args
            .get(*i as usize)
            .copied()
            .unwrap_or(TypeStore::UNDEFINED),
        SymNode::This => this_ty.unwrap_or(TypeStore::UNKNOWN),
        SymNode::Prop { base, key } => {
            let b_ty = vals
                .get(base.0 as usize)
                .copied()
                .unwrap_or(TypeStore::UNKNOWN);
            if is_guaranteed_nullish(store, b_ty) {
                implicit_throws.push(ErrShape::Nominal("TypeError".into()));
                *implicit_always = true;
                return TypeStore::NEVER;
            }
            if key.as_ref() == "length"
                && let crate::ty::Ty::StringLiteral(s) = store.get(b_ty)
            {
                return store.number_lit((s.encode_utf16().count() as f64).to_bits());
            }
            let lookup_ty = if store.is_nullable(b_ty) {
                store.remove_nullish(b_ty)
            } else {
                b_ty
            };
            crate::builtins::lookup_member_on_type(store, lookup_ty, key)
                .unwrap_or(TypeStore::UNKNOWN)
        }
        SymNode::Unary { op, arg } => {
            let a_ty = vals
                .get(arg.0 as usize)
                .copied()
                .unwrap_or(TypeStore::UNKNOWN);
            match op {
                SymUnaryOp::Typeof => calls::eval_typeof_ty(store, a_ty),
                SymUnaryOp::Not => TypeStore::BOOLEAN,
                SymUnaryOp::Neg => {
                    if ops::is_symbol_like(store, a_ty) || is_null_proto_no_prim(store, a_ty) {
                        implicit_throws.push(ErrShape::Nominal("TypeError".into()));
                        *implicit_always = true;
                        return TypeStore::NEVER;
                    }
                    if let Some(nd) = store.as_num_domain(a_ty) {
                        store.refined_number(nd.neg())
                    } else if let Some(bd) = store.as_bigint_domain(a_ty) {
                        store.refined_bigint(bd.neg())
                    } else if store.is_gradual(a_ty) || matches!(store.get(a_ty), Ty::Unknown) {
                        TypeStore::UNKNOWN
                    } else {
                        TypeStore::NUMBER
                    }
                }
                SymUnaryOp::Plus => {
                    if ops::is_symbol_like(store, a_ty)
                        || ops::is_bigint_like(store, a_ty)
                        || is_null_proto_no_prim(store, a_ty)
                    {
                        implicit_throws.push(ErrShape::Nominal("TypeError".into()));
                        *implicit_always = true;
                        return TypeStore::NEVER;
                    }
                    TypeStore::NUMBER
                }
                SymUnaryOp::Await => store.awaited(a_ty),
                SymUnaryOp::BitNot => {
                    if ops::is_symbol_like(store, a_ty) || is_null_proto_no_prim(store, a_ty) {
                        implicit_throws.push(ErrShape::Nominal("TypeError".into()));
                        *implicit_always = true;
                        return TypeStore::NEVER;
                    }
                    if let Some(bd) = store.as_bigint_domain(a_ty) {
                        store.refined_bigint(bd.bit_not())
                    } else if ops::is_bigint_like(store, a_ty) {
                        TypeStore::BIGINT
                    } else if store.is_gradual(a_ty) || matches!(store.get(a_ty), Ty::Unknown) {
                        TypeStore::UNKNOWN
                    } else {
                        TypeStore::NUMBER
                    }
                }
            }
        }
        SymNode::Binary { op, lhs, rhs } => {
            let l = vals
                .get(lhs.0 as usize)
                .copied()
                .unwrap_or(TypeStore::UNKNOWN);
            let r = vals
                .get(rhs.0 as usize)
                .copied()
                .unwrap_or(TypeStore::UNKNOWN);
            eval_binary(
                store,
                *op,
                l,
                r,
                implicit_throws,
                implicit_always,
                violations,
            )
        }
        SymNode::CallMethod {
            receiver,
            method,
            args: m_args,
        } => {
            let recv = vals
                .get(receiver.0 as usize)
                .copied()
                .unwrap_or(TypeStore::UNKNOWN);
            calls::eval_call_method(
                store,
                recv,
                method,
                m_args,
                vals,
                implicit_throws,
                implicit_always,
            )
        }
        SymNode::CallCallee {
            summary_ref: None,
            callee_param: Some(pidx),
            args: c_args,
        } => calls::eval_callee_param(
            store,
            *pidx,
            c_args,
            vals,
            args,
            depth,
            implicit_throws,
            implicit_domain_throws,
            violations,
            implicit_always,
        ),
        SymNode::CallCallee {
            summary_ref: Some(sub),
            args: c_args,
            ..
        } => {
            let sub_args: Vec<TypeId> = c_args
                .iter()
                .map(|a| {
                    vals.get(a.0 as usize)
                        .copied()
                        .unwrap_or(TypeStore::UNKNOWN)
                })
                .collect();
            let res = eval_fn_summary(store, sub, &sub_args, depth + 1);
            violations.extend(res.violations);
            match res.throw_state {
                ThrowState::Always(errs) => {
                    implicit_throws.extend(errs);
                    implicit_domain_throws.extend(res.domain_throws);
                    *implicit_always = true;
                }
                ThrowState::May(errs) => {
                    implicit_throws.extend(errs);
                    implicit_domain_throws.extend(res.domain_throws);
                }
                ThrowState::Never => {}
            }
            res.ret
        }
        SymNode::CallCallee { .. } => TypeStore::UNKNOWN,
        SymNode::Object(fields) => {
            let props: Vec<crate::ty::PropTy> = fields
                .iter()
                .map(|(k, s)| crate::ty::PropTy {
                    name: k.clone(),
                    ty: vals
                        .get(s.0 as usize)
                        .copied()
                        .unwrap_or(TypeStore::UNKNOWN),
                    optional: false,
                    readonly: false,
                    visibility: crate::ty::PropVisibility::Public,
                })
                .collect();
            store.object(props)
        }
        SymNode::Tuple(elems) => {
            let tys: Vec<TypeId> = elems
                .iter()
                .map(|s| {
                    vals.get(s.0 as usize)
                        .copied()
                        .unwrap_or(TypeStore::UNKNOWN)
                })
                .collect();
            store.intern(Ty::Tuple(tys))
        }
        SymNode::Phi(arms) => {
            let mut tys = Vec::new();
            for &(g, s) in arms {
                if eval_guard(store, summary, g, vals) != Truth3::False
                    && let Some(&v) = vals.get(s.0 as usize)
                {
                    let narrowed = calls::narrow_phi_arm_by_guard(store, summary, g, s, v);
                    if !matches!(store.get(narrowed), Ty::Never) {
                        tys.push(narrowed);
                    }
                }
            }
            if tys.is_empty() {
                TypeStore::UNKNOWN
            } else {
                store.union(tys)
            }
        }
    }
}

pub fn eval_guard(
    store: &TypeStore,
    summary: &ExportedFnSummary,
    g: GuardId,
    vals: &[TypeId],
) -> Truth3 {
    let mut memo = HashMap::new();
    eval_guard_memo(store, summary, g, vals, &mut memo)
}

fn is_guaranteed_nullish(store: &TypeStore, ty: TypeId) -> bool {
    match store.get(ty) {
        Ty::Null | Ty::Undefined => true,
        Ty::Union(members) => {
            !members.is_empty()
                && members
                    .iter()
                    .all(|&m| matches!(store.get(m), Ty::Null | Ty::Undefined))
        }
        _ => false,
    }
}
