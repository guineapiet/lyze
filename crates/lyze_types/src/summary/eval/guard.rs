use std::collections::HashMap;

use crate::domain::{CmpMask, NanState, NumDomain};
use crate::ty::{Ty, TypeId, TypeStore};

use super::super::ir::{ExportedFnSummary, GuardAtom, GuardId, SymId, SymNode};
use super::Truth3;

pub(super) fn eval_guard_with_union_split(
    store: &TypeStore,
    summary: &ExportedFnSummary,
    g: GuardId,
    vals: &[TypeId],
    memo: &mut HashMap<GuardId, Truth3>,
) -> Truth3 {
    if g.0 < 3 {
        return eval_guard_memo(store, summary, g, vals, memo);
    }
    let mut split_idx: Option<usize> = None;
    for (idx, node) in summary.nodes.iter().enumerate() {
        if matches!(node, SymNode::Param(_))
            && let Some(&ty) = vals.get(idx)
            && let Ty::Union(members) = store.get(ty)
            && (2..=8).contains(&members.len())
            && guard_mentions_sym(summary, g, SymId(idx as u16))
        {
            split_idx = Some(idx);
            break;
        }
    }
    let Some(idx) = split_idx else {
        return eval_guard_memo(store, summary, g, vals, memo);
    };
    let Ty::Union(members) = store.get(vals[idx]) else {
        return eval_guard_memo(store, summary, g, vals, memo);
    };
    let mut branch_vals = vals.to_vec();
    let mut acc = Truth3::False;
    for &m in members {
        branch_vals[idx] = m;
        let mut branch_memo = HashMap::new();
        let res = eval_guard_memo(store, summary, g, &branch_vals, &mut branch_memo);
        acc = acc.or(res);
        if acc == Truth3::True {
            return Truth3::True;
        }
    }
    acc
}

fn guard_mentions_sym(summary: &ExportedFnSummary, g: GuardId, target: SymId) -> bool {
    let mut stack = vec![g];
    let mut seen = Vec::new();
    while let Some(cur) = stack.pop() {
        if cur.0 < 3 || seen.contains(&cur) {
            continue;
        }
        seen.push(cur);
        let Some(node) = summary.bdd.node(cur) else {
            continue;
        };
        if let Some(atom) = summary.bdd.atoms.get(node.atom_idx as usize) {
            let mut found = false;
            atom.for_each_sym(&mut |s| {
                if s == target {
                    found = true;
                }
            });
            if found {
                return true;
            }
        }
        stack.push(node.low);
        stack.push(node.high);
    }
    false
}

pub(super) fn eval_guard_memo(
    store: &TypeStore,
    summary: &ExportedFnSummary,
    g: GuardId,
    vals: &[TypeId],
    memo: &mut HashMap<GuardId, Truth3>,
) -> Truth3 {
    if g == GuardId::FALSE {
        return Truth3::False;
    }
    if g == GuardId::TRUE {
        return Truth3::True;
    }
    if g == GuardId::UNKNOWN {
        return Truth3::Maybe;
    }
    if let Some(&cached) = memo.get(&g) {
        return cached;
    }
    let Some(node) = summary.bdd.node(g) else {
        return Truth3::Maybe;
    };
    let Some(atom) = summary.bdd.atoms.get(node.atom_idx as usize) else {
        return Truth3::Maybe;
    };
    let a = eval_atom(store, atom, vals);
    let res = match a {
        Truth3::True => eval_guard_memo(store, summary, node.high, vals, memo),
        Truth3::False => eval_guard_memo(store, summary, node.low, vals, memo),
        Truth3::Maybe => {
            let hi = eval_guard_memo(store, summary, node.high, vals, memo);
            let lo = eval_guard_memo(store, summary, node.low, vals, memo);
            hi.or(lo)
        }
    };
    memo.insert(g, res);
    res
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
                Ty::RefinedNumber(n) => {
                    if !n.contains_finite(0.0)
                        && n.nan == NanState::Absent
                        && !n.intervals.is_empty()
                    {
                        Truth3::True
                    } else if (n.intervals.is_empty() && n.nan != NanState::Absent)
                        || n.singleton_f64().is_some_and(|b| f64::from_bits(b) == 0.0)
                    {
                        Truth3::False
                    } else {
                        Truth3::Maybe
                    }
                }
                Ty::RefinedString(s) => {
                    if s.len
                        .min_bound()
                        .is_some_and(|b| b.val.as_f64() >= 1.0 && b.inclusive)
                    {
                        Truth3::True
                    } else if s.len.max_bound().is_some_and(|b| b.val.as_f64() == 0.0) {
                        Truth3::False
                    } else {
                        Truth3::Maybe
                    }
                }
                Ty::RefinedBigInt(b) => {
                    if !b.contains(0) && !b.is_bottom() {
                        Truth3::True
                    } else if b.singleton_value() == Some(0) {
                        Truth3::False
                    } else {
                        Truth3::Maybe
                    }
                }
                _ => Truth3::Maybe,
            }
        }
        GuardAtom::InstanceOf { sym, nominal_name } => {
            let ty = vals
                .get(sym.0 as usize)
                .copied()
                .unwrap_or(TypeStore::UNKNOWN);
            eval_instanceof(store, ty, nominal_name)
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
        GuardAtom::InStringSet { sym, allowed } => {
            let ty = vals
                .get(sym.0 as usize)
                .copied()
                .unwrap_or(TypeStore::UNKNOWN);
            eval_in_string_set(store, ty, allowed)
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

fn eval_instanceof(store: &TypeStore, ty: TypeId, nominal_name: &str) -> Truth3 {
    match store.get(ty) {
        Ty::Unknown | Ty::Any | Ty::Dynamic(_) | Ty::Never | Ty::Error | Ty::TypeParam(_) => {
            Truth3::Maybe
        }
        Ty::Union(members) => {
            let mut has_t = false;
            let mut has_f = false;
            for &m in members {
                match eval_instanceof(store, m, nominal_name) {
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
        Ty::Number
        | Ty::NumberLiteral(_)
        | Ty::RefinedNumber(_)
        | Ty::String
        | Ty::StringLiteral(_)
        | Ty::RefinedString(_)
        | Ty::Boolean
        | Ty::BoolLiteral(_)
        | Ty::BigInt
        | Ty::RefinedBigInt(_)
        | Ty::Symbol
        | Ty::RefinedSymbol(_)
        | Ty::Null
        | Ty::Undefined
        | Ty::Void => Truth3::False,
        Ty::Array(_) | Ty::Tuple(_) => {
            if matches!(nominal_name, "Array" | "Object") {
                Truth3::True
            } else {
                Truth3::False
            }
        }
        Ty::Callable(_) => {
            if matches!(nominal_name, "Function" | "Object") {
                Truth3::True
            } else {
                Truth3::False
            }
        }
        Ty::Object(obj) => {
            if let Some(actual_nom) = obj.nominal {
                if let Some(target_nom) = store.stdlib_nominal_by_name(nominal_name) {
                    return if store.is_nominal_subtype(actual_nom, target_nom) {
                        Truth3::True
                    } else {
                        Truth3::False
                    };
                }
                if store.nominal_is_instance_of_name(actual_nom, nominal_name) {
                    return Truth3::True;
                }
                if store.is_nominal_strict_closed(actual_nom) || store.is_stdlib_nominal(actual_nom)
                {
                    return Truth3::False;
                }
            }
            Truth3::Maybe
        }
        _ => Truth3::Maybe,
    }
}

fn eval_in_string_set(store: &TypeStore, ty: TypeId, allowed: &[Box<str>]) -> Truth3 {
    if let Ty::Union(members) = store.get(ty) {
        let mut has_t = false;
        let mut has_f = false;
        for &m in members {
            match eval_in_string_set(store, m, allowed) {
                Truth3::True => has_t = true,
                Truth3::False => has_f = true,
                Truth3::Maybe => return Truth3::Maybe,
            }
        }
        return match (has_t, has_f) {
            (true, false) => Truth3::True,
            (false, true) => Truth3::False,
            _ => Truth3::Maybe,
        };
    }
    let Some(actual) = store.as_str_domain(ty) else {
        return Truth3::Maybe;
    };
    if let Some(lit) = actual.singleton_str() {
        if allowed.iter().any(|a| a.as_ref() == lit) {
            Truth3::True
        } else {
            Truth3::False
        }
    } else {
        Truth3::Maybe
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
        Ty::Callable(_) => {
            if tag == "function" {
                Truth3::True
            } else {
                Truth3::False
            }
        }
        Ty::Never | Ty::Error | Ty::TypeParam(_) => Truth3::Maybe,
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
    let can_eq = !ln.intersect(rn).intervals.is_empty();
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
        if (matches!(store.get(l), Ty::Undefined | Ty::Void)
            && matches!(store.get(r), Ty::Undefined | Ty::Void))
            || (matches!(store.get(l), Ty::Null) && matches!(store.get(r), Ty::Null))
        {
            return if want_eq { Truth3::True } else { Truth3::False };
        }
        if let (Ty::BoolLiteral(lb), Ty::BoolLiteral(rb)) = (store.get(l), store.get(r)) {
            return if (lb == rb) == want_eq {
                Truth3::True
            } else {
                Truth3::False
            };
        }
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

pub(super) fn refine_sym_under_guard(
    store: &mut TypeStore,
    summary: &ExportedFnSummary,
    g: GuardId,
    s: SymId,
    ty: TypeId,
) -> TypeId {
    if g.0 < 3 {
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
