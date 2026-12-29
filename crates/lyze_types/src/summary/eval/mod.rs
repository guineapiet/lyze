mod ops;

use ops::eval_binary;
pub use ops::{eval_inline_add_throw, eval_inline_bigint_op_throw, eval_inline_template_throw};

use crate::domain::{CmpMask, NanState, NumDomain};
use crate::ty::{Ty, TypeId, TypeStore, import_ty};

use super::ir::{
    ErrShape, ExportedFnSummary, GuardAtom, GuardId, HeapDelta, MAX_INSTANTIATION_DEPTH, SymId,
    SymNode, SymUnaryOp, ThrowState,
};

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum Truth3 {
    True,
    False,
    Maybe,
}

impl Truth3 {
    fn or(self, other: Self) -> Self {
        match (self, other) {
            (Self::True, _) | (_, Self::True) => Self::True,
            (Self::False, Self::False) => Self::False,
            _ => Self::Maybe,
        }
    }
}

pub struct CallEvalResult {
    pub ret: TypeId,
    pub throw_state: ThrowState,
    pub post_narrowings: Vec<(usize, GuardAtom)>,
    pub heap_delta: HeapDelta,
    pub return_arm_deltas: Vec<(TypeId, HeapDelta)>,
}

pub fn eval_fn_summary(
    store: &mut TypeStore,
    summary: &ExportedFnSummary,
    args: &[TypeId],
    depth: u8,
) -> CallEvalResult {
    eval_fn_summary_with_this(store, summary, args, None, depth)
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
            throw_state: ThrowState::Never,
            post_narrowings: Vec::new(),
            heap_delta: Vec::new(),
            return_arm_deltas: Vec::new(),
        };
    }

    let mut implicit_throws: Vec<ErrShape> = Vec::new();
    let mut implicit_always = false;

    let mut vals: Vec<TypeId> = Vec::with_capacity(summary.nodes.len());
    for node in &summary.nodes {
        let ty = eval_node(
            store,
            summary,
            node,
            &vals,
            args,
            this_ty,
            depth,
            &mut implicit_throws,
            &mut implicit_always,
        );
        vals.push(ty);
    }

    let can_ret_truth = eval_guard(store, summary, summary.can_return, &vals);
    let mut active_throws: Vec<ErrShape> = Vec::new();
    for gt in &summary.throws {
        let t = eval_guard(store, summary, gt.guard, &vals);
        if t != Truth3::False {
            active_throws.push(gt.err_shape.clone());
        }
    }
    active_throws.extend(implicit_throws);

    let throw_state = if active_throws.is_empty() {
        ThrowState::Never
    } else if can_ret_truth == Truth3::False || implicit_always {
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
        for (g, s, delta) in &summary.returns {
            if eval_guard(store, summary, *g, &vals) != Truth3::False
                && let Some(&v) = vals.get(s.0 as usize)
            {
                let refined = refine_sym_under_guard(store, summary, *g, *s, v);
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
        let mut common = active_deltas[0].clone();
        common.retain(|d| active_deltas[1..].iter().all(|other| other.contains(d)));
        common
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
        post_narrowings,
        heap_delta,
        return_arm_deltas,
    }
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
            crate::builtins::lookup_member_on_type(store, b_ty, key).unwrap_or(TypeStore::UNKNOWN)
        }
        SymNode::Unary { op, arg } => {
            let a_ty = vals
                .get(arg.0 as usize)
                .copied()
                .unwrap_or(TypeStore::UNKNOWN);
            match op {
                SymUnaryOp::Typeof => TypeStore::STRING,
                SymUnaryOp::Not => TypeStore::BOOLEAN,
                SymUnaryOp::Neg => {
                    if let Some(nd) = store.as_num_domain(a_ty) {
                        store.refined_number(nd.neg())
                    } else if let Some(bd) = store.as_bigint_domain(a_ty) {
                        store.refined_bigint(bd.neg())
                    } else {
                        TypeStore::NUMBER
                    }
                }
                SymUnaryOp::Plus | SymUnaryOp::BitNot => TypeStore::NUMBER,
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
            eval_binary(store, *op, l, r, implicit_throws, implicit_always)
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
            if method.as_ref() == "trim"
                && let Some(sd) = store.as_str_domain(recv)
            {
                return store.refined_string(sd.trim());
            }
            let _ = m_args;
            TypeStore::BOOLEAN
        }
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
            res.ret
        }
        SymNode::CallCallee { .. } => TypeStore::UNKNOWN,
        SymNode::Phi(arms) => {
            let mut tys = Vec::new();
            for &(g, s) in arms {
                if eval_guard(store, summary, g, vals) != Truth3::False
                    && let Some(&v) = vals.get(s.0 as usize)
                {
                    tys.push(v);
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
    if g == GuardId::FALSE {
        return Truth3::False;
    }
    if g == GuardId::TRUE {
        return Truth3::True;
    }
    let Some(node) = summary.bdd.node(g) else {
        return Truth3::Maybe;
    };
    let Some(atom) = summary.bdd.atoms.get(node.atom_idx as usize) else {
        return Truth3::Maybe;
    };
    let a = eval_atom(store, atom, vals);
    match a {
        Truth3::True => eval_guard(store, summary, node.high, vals),
        Truth3::False => eval_guard(store, summary, node.low, vals),
        Truth3::Maybe => {
            let hi = eval_guard(store, summary, node.high, vals);
            let lo = eval_guard(store, summary, node.low, vals);
            hi.or(lo)
        }
    }
}

fn eval_atom(store: &TypeStore, atom: &GuardAtom, vals: &[TypeId]) -> Truth3 {
    match atom {
        GuardAtom::TypeOf { sym, tag } => {
            let ty = vals
                .get(sym.0 as usize)
                .copied()
                .unwrap_or(TypeStore::UNKNOWN);
            eval_typeof(store, ty, tag)
        }
        GuardAtom::Nullish(sym) => {
            let ty = vals
                .get(sym.0 as usize)
                .copied()
                .unwrap_or(TypeStore::UNKNOWN);
            if matches!(store.get(ty), Ty::Null | Ty::Undefined) {
                Truth3::True
            } else if store.is_nullable(ty)
                || matches!(store.get(ty), Ty::Unknown | Ty::Any | Ty::Dynamic(_))
            {
                Truth3::Maybe
            } else {
                Truth3::False
            }
        }
        GuardAtom::Truthy(sym) => {
            let ty = vals
                .get(sym.0 as usize)
                .copied()
                .unwrap_or(TypeStore::UNKNOWN);
            match store.get(ty) {
                Ty::Null | Ty::Undefined | Ty::BoolLiteral(false) => Truth3::False,
                Ty::NumberLiteral(bits) if f64::from_bits(*bits) == 0.0 => Truth3::False,
                Ty::StringLiteral(s) if s.is_empty() => Truth3::False,
                Ty::BoolLiteral(true) => Truth3::True,
                Ty::StringLiteral(_) => Truth3::True,
                Ty::NumberLiteral(bits) if f64::from_bits(*bits).is_nan() => Truth3::False,
                Ty::NumberLiteral(_) => Truth3::True,
                _ => Truth3::Maybe,
            }
        }
        GuardAtom::InstanceOf { sym, nominal_name } => {
            let ty = vals
                .get(sym.0 as usize)
                .copied()
                .unwrap_or(TypeStore::UNKNOWN);
            if matches!(store.get(ty), Ty::Unknown | Ty::Any | Ty::Dynamic(_)) {
                return Truth3::Maybe;
            }
            if let Some(target_nom) = store.nominal_by_name(nominal_name)
                && let Ty::Object(obj) = store.get(ty)
                && let Some(actual_nom) = obj.nominal
            {
                if store.is_nominal_subtype(actual_nom, target_nom) {
                    return Truth3::True;
                }
                return Truth3::False;
            }
            if nominal_name.as_ref() == "Array" {
                return match store.get(ty) {
                    Ty::Array(_) | Ty::Tuple(_) => Truth3::True,
                    Ty::Union(_) => Truth3::Maybe,
                    _ => Truth3::False,
                };
            }
            Truth3::Maybe
        }
        GuardAtom::InNumDomain { sym, domain } => {
            let ty = vals
                .get(sym.0 as usize)
                .copied()
                .unwrap_or(TypeStore::UNKNOWN);
            let Some(actual) = store.as_num_domain(ty) else {
                return Truth3::Maybe;
            };
            if actual.is_subset(domain) {
                Truth3::True
            } else if actual.is_disjoint(domain) {
                Truth3::False
            } else {
                Truth3::Maybe
            }
        }
        GuardAtom::InStrDomain { sym, domain } => {
            let ty = vals
                .get(sym.0 as usize)
                .copied()
                .unwrap_or(TypeStore::UNKNOWN);
            let Some(actual) = store.as_str_domain(ty) else {
                return Truth3::Maybe;
            };
            if actual.is_subset(domain) {
                Truth3::True
            } else if actual.is_disjoint(domain) {
                Truth3::False
            } else {
                Truth3::Maybe
            }
        }
        GuardAtom::InBigIntDomain { sym, domain } => {
            let ty = vals
                .get(sym.0 as usize)
                .copied()
                .unwrap_or(TypeStore::UNKNOWN);
            let Some(actual) = store.as_bigint_domain(ty) else {
                return Truth3::Maybe;
            };
            if actual.is_subset(domain) {
                Truth3::True
            } else if actual.is_disjoint(domain) {
                Truth3::False
            } else {
                Truth3::Maybe
            }
        }
        GuardAtom::RelCmp { mask, lhs, rhs } => {
            let l = vals
                .get(lhs.0 as usize)
                .copied()
                .unwrap_or(TypeStore::UNKNOWN);
            let r = vals
                .get(rhs.0 as usize)
                .copied()
                .unwrap_or(TypeStore::UNKNOWN);
            eval_rel_cmp(store, *mask, l, r)
        }
    }
}

fn eval_typeof(store: &TypeStore, ty: TypeId, tag: &str) -> Truth3 {
    match store.get(ty) {
        Ty::Unknown | Ty::Any | Ty::Dynamic(_) => Truth3::Maybe,
        Ty::Union(members) => {
            let mut has_t = false;
            let mut has_f = false;
            for &m in members {
                match eval_typeof(store, m, tag) {
                    Truth3::True => has_t = true,
                    Truth3::False => has_f = true,
                    Truth3::Maybe => return Truth3::Maybe,
                }
            }
            match (has_t, has_f) {
                (true, false) => Truth3::True,
                (false, true) => Truth3::False,
                _ => Truth3::Maybe,
            }
        }
        Ty::Number | Ty::NumberLiteral(_) | Ty::RefinedNumber(_) => {
            if tag == "number" {
                Truth3::True
            } else {
                Truth3::False
            }
        }
        Ty::String | Ty::StringLiteral(_) | Ty::RefinedString(_) => {
            if tag == "string" {
                Truth3::True
            } else {
                Truth3::False
            }
        }
        Ty::Boolean | Ty::BoolLiteral(_) => {
            if tag == "boolean" {
                Truth3::True
            } else {
                Truth3::False
            }
        }
        Ty::BigInt | Ty::RefinedBigInt(_) => {
            if tag == "bigint" {
                Truth3::True
            } else {
                Truth3::False
            }
        }
        Ty::Symbol | Ty::RefinedSymbol(_) => {
            if tag == "symbol" {
                Truth3::True
            } else {
                Truth3::False
            }
        }
        Ty::Undefined | Ty::Void => {
            if tag == "undefined" {
                Truth3::True
            } else {
                Truth3::False
            }
        }
        Ty::Null
        | Ty::Object(_)
        | Ty::Array(_)
        | Ty::Tuple(_)
        | Ty::Promise(_)
        | Ty::Map(_, _)
        | Ty::Set(_) => {
            if tag == "object" {
                Truth3::True
            } else {
                Truth3::False
            }
        }
        Ty::Function(_) | Ty::Overloaded(_) => {
            if tag == "function" {
                Truth3::True
            } else {
                Truth3::False
            }
        }
        Ty::Never | Ty::Error => Truth3::Maybe,
    }
}

fn eval_num_rel_cmp(mask: CmpMask, ln: &NumDomain, rn: &NumDomain) -> Truth3 {
    if ln.is_bottom() || rn.is_bottom() {
        return Truth3::False;
    }
    let has_nan = ln.nan == NanState::Explicit || rn.nan == NanState::Explicit;
    let can_lt = match (ln.min_bound(), rn.max_bound()) {
        (Some(lo), Some(hi)) => match lo.val.cmp_val(hi.val) {
            std::cmp::Ordering::Less => true,
            std::cmp::Ordering::Equal => false,
            std::cmp::Ordering::Greater => false,
        },
        _ => false,
    };
    let can_gt = match (ln.max_bound(), rn.min_bound()) {
        (Some(hi), Some(lo)) => match hi.val.cmp_val(lo.val) {
            std::cmp::Ordering::Greater => true,
            std::cmp::Ordering::Equal => false,
            std::cmp::Ordering::Less => false,
        },
        _ => false,
    };
    let can_eq = !ln.is_disjoint(rn);
    let mut possible = 0u8;
    if can_lt {
        possible |= CmpMask::LT;
    }
    if can_gt {
        possible |= CmpMask::GT;
    }
    if can_eq {
        possible |= CmpMask::EQ;
    }
    if has_nan {
        possible |= CmpMask::UNORD;
    }
    let matches_true = (possible & mask.0) != 0;
    let matches_false = (possible & mask.complement().0) != 0;
    match (matches_true, matches_false) {
        (true, false) => Truth3::True,
        (false, true) => Truth3::False,
        _ => Truth3::Maybe,
    }
}

fn eval_rel_cmp(store: &TypeStore, mask: CmpMask, l: TypeId, r: TypeId) -> Truth3 {
    if let (Some(ln), Some(rn)) = (store.as_num_domain(l), store.as_num_domain(r)) {
        if let (Some(lb), Some(rb)) = (ln.singleton_f64(), rn.singleton_f64()) {
            let lv = f64::from_bits(lb);
            let rv = f64::from_bits(rb);
            let actual = if lv.is_nan() || rv.is_nan() {
                CmpMask(CmpMask::UNORD)
            } else if lv < rv {
                CmpMask::lt()
            } else if lv > rv {
                CmpMask::gt()
            } else {
                CmpMask::eq()
            };
            return if (mask.0 & actual.0) != 0 {
                Truth3::True
            } else {
                Truth3::False
            };
        }
        return eval_num_rel_cmp(mask, &ln, &rn);
    }
    if let (Some(lb), Some(rb)) = (store.as_bigint_domain(l), store.as_bigint_domain(r))
        && let Some(rc) = rb.singleton_value()
    {
        let sat_pos = lb.narrow_cmp(mask, rc);
        let sat_neg = lb.narrow_cmp(mask.complement(), rc);
        return match (!sat_pos.is_bottom(), !sat_neg.is_bottom()) {
            (true, false) => Truth3::True,
            (false, true) => Truth3::False,
            _ => Truth3::Maybe,
        };
    }
    if mask == CmpMask::eq() || mask == CmpMask::eq().complement() {
        let want_eq = mask == CmpMask::eq();
        if let (Some(ls), Some(rs)) = (store.as_str_domain(l), store.as_str_domain(r))
            && let (Some(l_lit), Some(r_lit)) = (ls.singleton_str(), rs.singleton_str())
        {
            let is_eq = l_lit == r_lit;
            return if is_eq == want_eq {
                Truth3::True
            } else {
                Truth3::False
            };
        }
        if store.is_disjoint(l, r) {
            return if want_eq { Truth3::False } else { Truth3::True };
        }
    }
    Truth3::Maybe
}

fn refine_sym_under_guard(
    store: &mut TypeStore,
    summary: &ExportedFnSummary,
    g: GuardId,
    s: SymId,
    ty: TypeId,
) -> TypeId {
    if g.0 < 2 {
        return ty;
    }
    let Some(mut nd) = store.as_num_domain(ty) else {
        return ty;
    };
    let mut changed = false;
    let mut cur = g;
    let mut seen = Vec::new();
    while let Some(node) = summary.bdd.node(cur) {
        if seen.contains(&cur) {
            break;
        }
        seen.push(cur);
        if node.low == GuardId::FALSE
            && let Some(GuardAtom::RelCmp { mask, lhs, rhs }) =
                summary.bdd.atoms.get(node.atom_idx as usize)
            && *lhs == s
            && let Some(SymNode::Const(crate::ty::ExportedTy::NumberLiteral(bits))) =
                summary.nodes.get(rhs.0 as usize)
        {
            nd = nd.narrow_cmp(*mask, f64::from_bits(*bits));
            changed = true;
            cur = node.high;
            continue;
        }
        break;
    }
    if changed {
        store.refined_number(nd)
    } else {
        ty
    }
}
