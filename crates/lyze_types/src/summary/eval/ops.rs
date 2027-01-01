use crate::domain::{BigIntDomain, NanState, NumDomain, StrDomain};
use crate::ty::{Ty, TypeId, TypeStore};

use super::super::ir::{ErrShape, SymBinOp, ThrowState};
use super::SummaryContractViolation;

pub fn eval_inline_add_throw(store: &TypeStore, lhs: TypeId, rhs: TypeId) -> Option<ErrShape> {
    if (is_bigint_like(store, lhs) && is_non_str_non_bigint_prim(store, rhs))
        || (is_non_str_non_bigint_prim(store, lhs) && is_bigint_like(store, rhs))
    {
        return Some(ErrShape::Nominal("TypeError".into()));
    }
    if is_symbol_like(store, lhs) || is_symbol_like(store, rhs) {
        return Some(ErrShape::Nominal("TypeError".into()));
    }
    if is_null_proto_no_prim(store, lhs) || is_null_proto_no_prim(store, rhs) {
        return Some(ErrShape::Nominal("TypeError".into()));
    }
    None
}

pub fn eval_inline_bigint_op_throw(
    store: &TypeStore,
    op: SymBinOp,
    lhs: TypeId,
    rhs: TypeId,
) -> Option<ThrowState> {
    if matches!(
        op,
        SymBinOp::Sub | SymBinOp::Mul | SymBinOp::Div | SymBinOp::Mod | SymBinOp::Pow
    ) && ((is_bigint_like(store, lhs) && is_concrete_non_bigint(store, rhs))
        || (is_concrete_non_bigint(store, lhs) && is_bigint_like(store, rhs)))
    {
        return Some(ThrowState::Always(vec![ErrShape::Nominal(
            "TypeError".into(),
        )]));
    }
    if !is_bigint_like(store, lhs) || !is_bigint_like(store, rhs) {
        return None;
    }
    let rb = store.as_bigint_domain(rhs)?;
    match op {
        SymBinOp::Div | SymBinOp::Mod => {
            if rb.singleton_value() == Some(0) {
                Some(ThrowState::Always(vec![ErrShape::Nominal(
                    "RangeError".into(),
                )]))
            } else if rb.contains(0) {
                Some(ThrowState::May(vec![ErrShape::Nominal(
                    "RangeError".into(),
                )]))
            } else {
                None
            }
        }
        SymBinOp::Pow => {
            let neg = BigIntDomain::range(None, Some(-1));
            if rb.is_subset(&neg) {
                Some(ThrowState::Always(vec![ErrShape::Nominal(
                    "RangeError".into(),
                )]))
            } else if !rb.is_disjoint(&neg) {
                Some(ThrowState::May(vec![ErrShape::Nominal(
                    "RangeError".into(),
                )]))
            } else {
                None
            }
        }
        _ => None,
    }
}

pub fn eval_inline_template_throw(store: &TypeStore, arg: TypeId) -> Option<ErrShape> {
    if is_symbol_like(store, arg) || is_null_proto_no_prim(store, arg) {
        Some(ErrShape::Nominal("TypeError".into()))
    } else {
        None
    }
}

pub(crate) fn is_null_proto_no_prim(store: &TypeStore, id: TypeId) -> bool {
    match store.get(id) {
        Ty::Object(obj) => {
            obj.null_proto
                && !obj
                    .properties
                    .iter()
                    .any(|p| matches!(p.name.as_ref(), "toString" | "valueOf"))
        }
        Ty::Union(members) => {
            !members.is_empty() && members.iter().all(|&m| is_null_proto_no_prim(store, m))
        }
        _ => false,
    }
}

pub(super) fn eval_binary(
    store: &mut TypeStore,
    op: SymBinOp,
    l: TypeId,
    r: TypeId,
    implicit_throws: &mut Vec<ErrShape>,
    implicit_always: &mut bool,
    violations: &mut Vec<SummaryContractViolation>,
) -> TypeId {
    if matches!(
        op,
        SymBinOp::Sub
            | SymBinOp::Mul
            | SymBinOp::Div
            | SymBinOp::Mod
            | SymBinOp::Pow
            | SymBinOp::BitOr
            | SymBinOp::BitAnd
            | SymBinOp::BitXor
            | SymBinOp::Shl
            | SymBinOp::Shr
            | SymBinOp::Ushr
            | SymBinOp::Lt
            | SymBinOp::Lte
            | SymBinOp::Gt
            | SymBinOp::Gte
    ) && (is_symbol_like(store, l)
        || is_symbol_like(store, r)
        || is_null_proto_no_prim(store, l)
        || is_null_proto_no_prim(store, r))
    {
        implicit_throws.push(ErrShape::Nominal("TypeError".into()));
        *implicit_always = true;
        return TypeStore::NEVER;
    }
    if matches!(
        op,
        SymBinOp::Sub
            | SymBinOp::Mul
            | SymBinOp::BitOr
            | SymBinOp::BitAnd
            | SymBinOp::BitXor
            | SymBinOp::Shl
            | SymBinOp::Shr
    ) && ((is_bigint_like(store, l) && is_concrete_non_bigint(store, r))
        || (is_concrete_non_bigint(store, l) && is_bigint_like(store, r)))
    {
        implicit_throws.push(ErrShape::Nominal("TypeError".into()));
        *implicit_always = true;
        return TypeStore::NEVER;
    }
    if matches!(op, SymBinOp::Ushr) && (is_bigint_like(store, l) || is_bigint_like(store, r)) {
        implicit_throws.push(ErrShape::Nominal("TypeError".into()));
        *implicit_always = true;
        return TypeStore::NEVER;
    }
    if matches!(
        op,
        SymBinOp::Sub | SymBinOp::Mul | SymBinOp::Div | SymBinOp::Mod | SymBinOp::Pow
    ) && (is_definitely_nan_arith_operand(store, l) || is_definitely_nan_arith_operand(store, r))
    {
        let op_str = match op {
            SymBinOp::Sub => "-",
            SymBinOp::Mul => "*",
            SymBinOp::Div => "/",
            SymBinOp::Mod => "%",
            SymBinOp::Pow => "**",
            _ => "op",
        };
        violations.push(SummaryContractViolation::NanArith {
            op_str: Box::from(op_str),
            lhs: l,
            rhs: r,
        });
    }
    match op {
        SymBinOp::JsAdd => {
            if let Some(err) = eval_inline_add_throw(store, l, r) {
                implicit_throws.push(err);
                *implicit_always = true;
                return TypeStore::NEVER;
            }
            if is_str_like(store, l) || is_str_like(store, r) {
                let ls = to_str_domain(store, l);
                let rs = to_str_domain(store, r);
                return store.refined_string(ls.concat(&rs));
            }
            if let (Some(lb), Some(rb)) = (store.as_bigint_domain(l), store.as_bigint_domain(r)) {
                return store.refined_bigint(lb.add(&rb));
            }
            if let (Some(ln), Some(rn)) = (store.as_num_domain(l), store.as_num_domain(r)) {
                return store.refined_number(ln.add(&rn));
            }
            TypeStore::UNKNOWN
        }
        SymBinOp::Sub => {
            if let (Some(lb), Some(rb)) = (store.as_bigint_domain(l), store.as_bigint_domain(r)) {
                store.refined_bigint(lb.sub(&rb))
            } else if let (Some(ln), Some(rn)) = (store.as_num_domain(l), store.as_num_domain(r)) {
                store.refined_number(ln.sub(&rn))
            } else {
                bigint_or_number_fallback(store, l, r)
            }
        }
        SymBinOp::Mul => {
            if let (Some(lb), Some(rb)) = (store.as_bigint_domain(l), store.as_bigint_domain(r)) {
                store.refined_bigint(lb.mul(&rb))
            } else if let (Some(ln), Some(rn)) = (store.as_num_domain(l), store.as_num_domain(r)) {
                store.refined_number(ln.mul(&rn))
            } else {
                bigint_or_number_fallback(store, l, r)
            }
        }
        SymBinOp::Div => {
            if let Some(ts) = eval_inline_bigint_op_throw(store, op, l, r) {
                match ts {
                    ThrowState::Always(errs) => {
                        implicit_throws.extend(errs);
                        *implicit_always = true;
                        return TypeStore::NEVER;
                    }
                    ThrowState::May(errs) => implicit_throws.extend(errs),
                    ThrowState::Never => {}
                }
            }
            if let (Some(lb), Some(rb)) = (store.as_bigint_domain(l), store.as_bigint_domain(r)) {
                store.refined_bigint(lb.div(&rb))
            } else if let (Some(ln), Some(rn)) = (store.as_num_domain(l), store.as_num_domain(r)) {
                store.refined_number(ln.div(&rn))
            } else {
                bigint_or_number_fallback(store, l, r)
            }
        }
        SymBinOp::Mod => {
            if let Some(ts) = eval_inline_bigint_op_throw(store, op, l, r) {
                match ts {
                    ThrowState::Always(errs) => {
                        implicit_throws.extend(errs);
                        *implicit_always = true;
                        return TypeStore::NEVER;
                    }
                    ThrowState::May(errs) => implicit_throws.extend(errs),
                    ThrowState::Never => {}
                }
            }
            if let (Some(ln), Some(rn)) = (store.as_num_domain(l), store.as_num_domain(r)) {
                store.refined_number(ln.rem(&rn))
            } else {
                bigint_or_number_fallback(store, l, r)
            }
        }
        SymBinOp::Pow => {
            if let Some(ts) = eval_inline_bigint_op_throw(store, op, l, r) {
                match ts {
                    ThrowState::Always(errs) => {
                        implicit_throws.extend(errs);
                        *implicit_always = true;
                        return TypeStore::NEVER;
                    }
                    ThrowState::May(errs) => implicit_throws.extend(errs),
                    ThrowState::Never => {}
                }
            }
            if let (Some(ln), Some(rn)) = (store.as_num_domain(l), store.as_num_domain(r)) {
                store.refined_number(ln.pow(&rn))
            } else {
                bigint_or_number_fallback(store, l, r)
            }
        }
        SymBinOp::BitOr | SymBinOp::BitAnd | SymBinOp::BitXor | SymBinOp::Shl | SymBinOp::Shr => {
            let l_bigint = is_bigint_like(store, l);
            let r_bigint = is_bigint_like(store, r);
            let l_open = store.is_gradual(l) || matches!(store.get(l), Ty::Unknown);
            let r_open = store.is_gradual(r) || matches!(store.get(r), Ty::Unknown);
            if (l_bigint && (r_bigint || r_open)) || (r_bigint && l_open) {
                TypeStore::BIGINT
            } else if l_open && r_open {
                TypeStore::UNKNOWN
            } else {
                store.refined_number(NumDomain::int32())
            }
        }
        SymBinOp::Ushr => store.refined_number(NumDomain::uint32()),
        SymBinOp::StrictEq
        | SymBinOp::StrictNeq
        | SymBinOp::Eq
        | SymBinOp::Neq
        | SymBinOp::Lt
        | SymBinOp::Lte
        | SymBinOp::Gt
        | SymBinOp::Gte
        | SymBinOp::Instanceof => TypeStore::BOOLEAN,
    }
}

fn bigint_or_number_fallback(store: &TypeStore, l: TypeId, r: TypeId) -> TypeId {
    let l_bigint = is_bigint_like(store, l);
    let r_bigint = is_bigint_like(store, r);
    let l_open = store.is_gradual(l) || matches!(store.get(l), Ty::Unknown);
    let r_open = store.is_gradual(r) || matches!(store.get(r), Ty::Unknown);
    if (l_bigint && (r_bigint || r_open)) || (r_bigint && l_open) {
        TypeStore::BIGINT
    } else if l_open && r_open {
        TypeStore::UNKNOWN
    } else {
        TypeStore::NUMBER
    }
}

fn is_non_str_non_bigint_prim(store: &TypeStore, id: TypeId) -> bool {
    match store.get(id) {
        Ty::Number
        | Ty::NumberLiteral(_)
        | Ty::RefinedNumber(_)
        | Ty::Boolean
        | Ty::BoolLiteral(_)
        | Ty::Null
        | Ty::Undefined
        | Ty::Void
        | Ty::Symbol
        | Ty::RefinedSymbol(_) => true,
        Ty::Union(members) => {
            !members.is_empty()
                && members
                    .iter()
                    .all(|&m| is_non_str_non_bigint_prim(store, m))
        }
        _ => false,
    }
}

pub(super) fn is_symbol_like(store: &TypeStore, id: TypeId) -> bool {
    match store.get(id) {
        Ty::Symbol | Ty::RefinedSymbol(_) => true,
        Ty::Union(members) => {
            !members.is_empty() && members.iter().all(|&m| is_symbol_like(store, m))
        }
        _ => false,
    }
}

pub(super) fn is_bigint_like(store: &TypeStore, id: TypeId) -> bool {
    match store.get(id) {
        Ty::BigInt | Ty::RefinedBigInt(_) => true,
        Ty::Union(members) => {
            !members.is_empty() && members.iter().all(|&m| is_bigint_like(store, m))
        }
        _ => false,
    }
}

fn is_definitely_nan_arith_operand(store: &TypeStore, id: TypeId) -> bool {
    match store.get(id) {
        Ty::Undefined | Ty::Void => true,
        Ty::StringLiteral(s) => {
            let trimmed = s.trim();
            !trimmed.is_empty() && trimmed.parse::<f64>().is_err()
        }
        Ty::Object(obj) => {
            !obj.open
                && obj.nominal.is_none()
                && !obj
                    .properties
                    .iter()
                    .any(|p| matches!(p.name.as_ref(), "valueOf" | "toString"))
        }
        Ty::Union(members) => {
            !members.is_empty()
                && members
                    .iter()
                    .all(|&m| is_definitely_nan_arith_operand(store, m))
        }
        _ => false,
    }
}

fn is_concrete_non_bigint(store: &TypeStore, id: TypeId) -> bool {
    match store.get(id) {
        Ty::Number
        | Ty::NumberLiteral(_)
        | Ty::RefinedNumber(_)
        | Ty::Boolean
        | Ty::BoolLiteral(_)
        | Ty::String
        | Ty::StringLiteral(_)
        | Ty::RefinedString(_)
        | Ty::Null
        | Ty::Undefined
        | Ty::Void
        | Ty::Symbol
        | Ty::RefinedSymbol(_) => true,
        Ty::Union(members) => {
            !members.is_empty() && members.iter().all(|&m| is_concrete_non_bigint(store, m))
        }
        _ => false,
    }
}

fn is_str_like(store: &TypeStore, id: TypeId) -> bool {
    matches!(
        store.get(id),
        Ty::String | Ty::StringLiteral(_) | Ty::RefinedString(_)
    )
}

fn to_str_domain(store: &TypeStore, id: TypeId) -> StrDomain {
    if let Some(sd) = store.as_str_domain(id) {
        return sd;
    }
    if let Some(nd) = store.as_num_domain(id) {
        if let Some(bits) = nd.singleton_f64() {
            return StrDomain::from_literal(&crate::domain::num::format_num(f64::from_bits(bits)));
        }
        return StrDomain::non_empty();
    }
    if let Some(bd) = store.as_bigint_domain(id) {
        if let Some(v) = bd.singleton_value() {
            return StrDomain::from_literal(&v.to_string());
        }
        return StrDomain::non_empty();
    }
    let _ = NanState::Absent;
    StrDomain::top()
}
