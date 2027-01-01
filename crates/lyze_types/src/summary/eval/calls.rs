use crate::ty::{Ty, TypeId, TypeStore};

use super::super::ir::{ErrShape, SymId, ThrowState};
use super::{SummaryContractViolation, eval_fn_summary};

#[allow(clippy::too_many_arguments)]
pub(super) fn eval_callee_param(
    store: &mut TypeStore,
    pidx: u16,
    c_args: &[SymId],
    vals: &[TypeId],
    args: &[TypeId],
    depth: u8,
    implicit_throws: &mut Vec<ErrShape>,
    implicit_domain_throws: &mut Vec<ErrShape>,
    violations: &mut Vec<SummaryContractViolation>,
    implicit_always: &mut bool,
) -> TypeId {
    let sub_args: Vec<TypeId> = c_args
        .iter()
        .map(|a| {
            vals.get(a.0 as usize)
                .copied()
                .unwrap_or(TypeStore::UNKNOWN)
        })
        .collect();
    let f_ty = args
        .get(pidx as usize)
        .copied()
        .unwrap_or(TypeStore::UNDEFINED);
    if store.is_gradual(f_ty) || matches!(store.get(f_ty), Ty::Unknown) {
        return TypeStore::UNKNOWN;
    }
    let Ty::Callable(c) = store.get(f_ty).clone() else {
        let func_nom = crate::stdlib_bridge::ensure_stdlib_nominal(store, "Function");
        if !store.is_assignable(f_ty, func_nom) {
            implicit_throws.push(ErrShape::Nominal("TypeError".into()));
            *implicit_always = true;
            return TypeStore::NEVER;
        }
        return TypeStore::UNKNOWN;
    };
    if c.call_sigs.is_empty() {
        return TypeStore::UNKNOWN;
    }
    let first_mismatch = sig_accepts(store, &c.call_sigs[0], &sub_args);
    let any_matches = first_mismatch.is_none()
        || c.call_sigs[1..]
            .iter()
            .any(|s| sig_accepts(store, s, &sub_args).is_none());
    if !any_matches && let Some((actual, expected, param_name)) = first_mismatch {
        violations.push(SummaryContractViolation::ArgMismatch {
            actual,
            expected,
            param_name,
        });
    }
    if c.call_sigs.len() == 1 {
        let sig = &c.call_sigs[0];
        if let Some(sub_sum) = sig.summary.as_deref() {
            let res = eval_fn_summary(store, sub_sum, &sub_args, depth + 1);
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
            if !matches!(store.get(res.ret), Ty::Unknown) {
                return res.ret;
            }
        }
        return sig.ret;
    }
    TypeStore::UNKNOWN
}

fn sig_accepts(
    store: &mut TypeStore,
    sig: &crate::ty::FnSig,
    sub_args: &[TypeId],
) -> Option<(TypeId, TypeId, Box<str>)> {
    let mut subst = Vec::new();
    if store.sig_has_type_param(sig) {
        for (i, &at) in sub_args.iter().enumerate() {
            if let Some(p) = sig.params.get(i) {
                store.unify_type_param_widen(p.ty, at, &mut subst);
            }
        }
    }
    let inst_sig = if subst.is_empty() {
        sig.clone()
    } else {
        store.substitute_fn_sig(sig, &subst)
    };
    for (i, &at) in sub_args.iter().enumerate() {
        if store.is_gradual(at) || matches!(store.get(at), Ty::Unknown) {
            continue;
        }
        let (exp_ty, is_opt, pname) = if let Some(p) = inst_sig.params.get(i) {
            (p.ty, p.optional, p.name.clone())
        } else if let Some(rest) = inst_sig.rest_param {
            (rest, false, format!("arg{i}").into())
        } else {
            continue;
        };
        if store.is_gradual(exp_ty) || matches!(store.get(exp_ty), Ty::Unknown) {
            continue;
        }
        let ok = if is_opt {
            store.is_assignable_to_optional(at, exp_ty)
        } else {
            store.is_assignable(at, exp_ty)
        };
        if !ok {
            return Some((at, exp_ty, pname));
        }
    }
    None
}

#[allow(clippy::too_many_arguments)]
pub(super) fn eval_call_method(
    store: &mut TypeStore,
    recv: TypeId,
    method: &str,
    m_args: &[SymId],
    vals: &[TypeId],
    implicit_throws: &mut Vec<ErrShape>,
    implicit_always: &mut bool,
) -> TypeId {
    if method == "trim"
        && let Some(sd) = store.as_str_domain(recv)
    {
        return store.refined_string(sd.trim());
    }
    if super::is_guaranteed_nullish(store, recv) {
        implicit_throws.push(ErrShape::Nominal("TypeError".into()));
        *implicit_always = true;
        return TypeStore::NEVER;
    }
    if !store.is_gradual(recv) && !matches!(store.get(recv), Ty::Unknown) {
        if let Ty::Union(members) = store.get(recv).clone()
            && !members.is_empty()
        {
            let mut ret_tys = Vec::new();
            let mut any_valid = false;
            let mut any_missing = false;
            for m in members {
                if super::is_guaranteed_nullish(store, m) {
                    any_missing = true;
                    continue;
                }
                if let Some(mt) = crate::builtins::lookup_member_on_type(store, m, method) {
                    any_valid = true;
                    if let Ty::Callable(c) = store.get(mt).clone()
                        && let Some(sig) = c.call_sigs.first()
                    {
                        if !store.contains_type_param(sig.ret)
                            && !matches!(store.get(sig.ret), Ty::Unknown)
                        {
                            ret_tys.push(sig.ret);
                        } else {
                            let mut subst = Vec::new();
                            for (i, a_sym) in m_args.iter().enumerate() {
                                if let (Some(p), Some(&at)) =
                                    (sig.params.get(i), vals.get(a_sym.0 as usize))
                                {
                                    store.unify_type_param_widen(p.ty, at, &mut subst);
                                }
                            }
                            ret_tys.push(store.substitute_type_params(sig.ret, &subst));
                        }
                    } else {
                        ret_tys.push(TypeStore::UNKNOWN);
                    }
                } else if is_guaranteed_missing_method_receiver(store, m, method) {
                    any_missing = true;
                } else {
                    any_valid = true;
                    ret_tys.push(TypeStore::UNKNOWN);
                }
            }
            if !any_valid && any_missing {
                implicit_throws.push(ErrShape::Nominal("TypeError".into()));
                *implicit_always = true;
                return TypeStore::NEVER;
            }
            if any_missing {
                implicit_throws.push(ErrShape::Nominal("TypeError".into()));
            }
            return if ret_tys.is_empty() {
                TypeStore::UNKNOWN
            } else {
                store.union(ret_tys)
            };
        }
        let m_ty = crate::builtins::lookup_member_on_type(store, recv, method);
        if let Some(mt) = m_ty {
            if let Ty::Callable(c) = store.get(mt).clone()
                && let Some(sig) = c.call_sigs.first()
            {
                if (sig.tp_count == 0 || !store.contains_type_param(sig.ret))
                    && !matches!(store.get(sig.ret), Ty::Unknown)
                {
                    return sig.ret;
                }
                let mut subst = Vec::new();
                for (i, a_sym) in m_args.iter().enumerate() {
                    if let (Some(p), Some(&at)) = (sig.params.get(i), vals.get(a_sym.0 as usize)) {
                        store.unify_type_param_widen(p.ty, at, &mut subst);
                    }
                }
                return store.substitute_type_params(sig.ret, &subst);
            }
        } else if is_guaranteed_missing_method_receiver(store, recv, method) {
            implicit_throws.push(ErrShape::Nominal("TypeError".into()));
            *implicit_always = true;
            return TypeStore::NEVER;
        }
    }
    if matches!(
        method,
        "startsWith"
            | "endsWith"
            | "includes"
            | "test"
            | "has"
            | "isInteger"
            | "isFinite"
            | "isSafeInteger"
            | "isNaN"
            | "isArray"
    ) {
        TypeStore::BOOLEAN
    } else {
        TypeStore::UNKNOWN
    }
}

fn is_guaranteed_missing_method_receiver(store: &TypeStore, ty: TypeId, method: &str) -> bool {
    if method.starts_with('#') {
        return false;
    }
    match store.get(ty) {
        Ty::Null
        | Ty::Undefined
        | Ty::Void
        | Ty::Number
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
        | Ty::RefinedSymbol(_) => true,
        Ty::Object(o) => {
            o.nominal.is_none() && !o.open && o.string_index.is_none() && o.number_index.is_none()
        }
        Ty::Union(members) => {
            !members.is_empty()
                && members
                    .iter()
                    .all(|&m| is_guaranteed_missing_method_receiver(store, m, method))
        }
        _ => false,
    }
}

pub(super) fn eval_typeof_ty(store: &mut TypeStore, ty: TypeId) -> TypeId {
    match store.get(ty).clone() {
        Ty::String | Ty::StringLiteral(_) | Ty::RefinedString(_) => store.string_lit("string"),
        Ty::Number | Ty::NumberLiteral(_) | Ty::RefinedNumber(_) => store.string_lit("number"),
        Ty::Boolean | Ty::BoolLiteral(_) => store.string_lit("boolean"),
        Ty::BigInt | Ty::RefinedBigInt(_) => store.string_lit("bigint"),
        Ty::Symbol | Ty::RefinedSymbol(_) => store.string_lit("symbol"),
        Ty::Undefined | Ty::Void => store.string_lit("undefined"),
        Ty::Callable(_) => store.string_lit("function"),
        Ty::Null | Ty::Array(_) | Ty::Tuple(_) | Ty::Promise(_) | Ty::Map(..) | Ty::Set(_) => {
            store.string_lit("object")
        }
        Ty::Object(o) => {
            if o.nominal
                .is_some_and(|n| store.is_stdlib_nominal(n) && store.nominal_name(n) == "Function")
            {
                store.string_lit("function")
            } else {
                store.string_lit("object")
            }
        }
        Ty::Union(members) => {
            let mapped: Vec<TypeId> = members
                .into_iter()
                .map(|m| eval_typeof_ty(store, m))
                .collect();
            store.union(mapped)
        }
        Ty::Never => TypeStore::NEVER,
        Ty::Unknown | Ty::Any | Ty::Dynamic(_) | Ty::Error | Ty::TypeParam(_) => TypeStore::STRING,
    }
}

pub(super) fn narrow_phi_arm_by_guard(
    store: &mut TypeStore,
    summary: &super::super::ir::ExportedFnSummary,
    g: super::super::ir::GuardId,
    s: SymId,
    ty: TypeId,
) -> TypeId {
    use super::super::ir::{GuardAtom, GuardId};
    let mut cur = g;
    let mut out = ty;
    let mut steps = 0u8;
    while cur.0 >= 3 && steps < 8 {
        steps += 1;
        let Some(node) = summary.bdd.node(cur) else {
            break;
        };
        let Some(atom) = summary.bdd.atoms.get(node.atom_idx as usize) else {
            break;
        };
        if node.low == GuardId::FALSE {
            match atom {
                GuardAtom::Truthy(a) if *a == s => {
                    out = store.keep_truthy(out);
                }
                GuardAtom::Nullish(a) if *a == s => {
                    let nullish = store.union([TypeStore::NULL, TypeStore::UNDEFINED]);
                    out = store.meet(out, nullish);
                }
                _ => {}
            }
            cur = node.high;
        } else if node.high == GuardId::FALSE {
            match atom {
                GuardAtom::Truthy(a) if *a == s => {
                    out = store.keep_falsy(out);
                }
                GuardAtom::Nullish(a) if *a == s => {
                    out = store.remove_nullish(out);
                }
                _ => {}
            }
            cur = node.low;
        } else {
            break;
        }
    }
    out
}
