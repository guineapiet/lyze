use rustc_hash::{FxHashMap, FxHashSet};

use crate::ty::{Ty, TypeId, TypeStore};

use super::poly_hof::tp_bound_mask;

#[allow(clippy::too_many_arguments)]
pub(super) fn collect_tp_order(
    store: &TypeStore,
    ty: TypeId,
    base_tp: u8,
    bound_mask: u64,
    remap: &mut FxHashMap<u8, u8>,
    seen: &mut FxHashSet<TypeId>,
    next: &mut u8,
    depth: u8,
) {
    if depth > 6 || !seen.insert(ty) {
        return;
    }
    match store.get(ty) {
        Ty::TypeParam(idx)
            if *idx >= base_tp && !(*idx < 64 && (bound_mask & (1u64 << idx)) != 0) =>
        {
            if !remap.contains_key(idx) {
                remap.insert(*idx, *next);
                *next += 1;
            }
        }
        Ty::Array(e) | Ty::Promise(e) | Ty::Set(e) => {
            collect_tp_order(store, *e, base_tp, bound_mask, remap, seen, next, depth + 1);
        }
        Ty::Map(k, v) => {
            collect_tp_order(store, *k, base_tp, bound_mask, remap, seen, next, depth + 1);
            collect_tp_order(store, *v, base_tp, bound_mask, remap, seen, next, depth + 1);
        }
        Ty::Tuple(ts) | Ty::Union(ts) => {
            for &t in ts {
                collect_tp_order(store, t, base_tp, bound_mask, remap, seen, next, depth + 1);
            }
        }
        Ty::Object(o) => {
            if o.nominal.is_some_and(|n| {
                store.is_stdlib_nominal(n) && store.nominal_name(n) != "ReadonlyArray"
            }) {
                return;
            }
            for p in &o.properties {
                collect_tp_order(
                    store,
                    p.ty,
                    base_tp,
                    bound_mask,
                    remap,
                    seen,
                    next,
                    depth + 1,
                );
            }
        }
        Ty::Callable(c) => {
            for s in &c.call_sigs {
                let inner_mask = bound_mask | tp_bound_mask(s.tp_base, s.tp_count);
                for p in &s.params {
                    collect_tp_order(
                        store,
                        p.ty,
                        base_tp,
                        inner_mask,
                        remap,
                        seen,
                        next,
                        depth + 1,
                    );
                }
                if let Some(r) = s.rest_param {
                    collect_tp_order(store, r, base_tp, inner_mask, remap, seen, next, depth + 1);
                }
                collect_tp_order(
                    store,
                    s.ret,
                    base_tp,
                    inner_mask,
                    remap,
                    seen,
                    next,
                    depth + 1,
                );
            }
        }
        _ => {}
    }
}

pub(super) fn remap_tp(
    store: &mut TypeStore,
    ty: TypeId,
    remap: &FxHashMap<u8, u8>,
    bound_mask: u64,
    depth: u8,
) -> TypeId {
    if depth > 6 || remap.is_empty() || !store.contains_type_param(ty) {
        return ty;
    }
    match store.get(ty).clone() {
        Ty::TypeParam(idx) => {
            if idx < 64 && (bound_mask & (1u64 << idx)) != 0 {
                ty
            } else if let Some(&new_idx) = remap.get(&idx) {
                store.intern(Ty::TypeParam(new_idx))
            } else {
                ty
            }
        }
        Ty::Array(e) => {
            let ne = remap_tp(store, e, remap, bound_mask, depth + 1);
            if ne == e { ty } else { store.array(ne) }
        }
        Ty::Promise(e) => {
            let ne = remap_tp(store, e, remap, bound_mask, depth + 1);
            if ne == e { ty } else { store.promise(ne) }
        }
        Ty::Set(e) => {
            let ne = remap_tp(store, e, remap, bound_mask, depth + 1);
            if ne == e {
                ty
            } else {
                store.intern(Ty::Set(ne))
            }
        }
        Ty::Map(k, v) => {
            let nk = remap_tp(store, k, remap, bound_mask, depth + 1);
            let nv = remap_tp(store, v, remap, bound_mask, depth + 1);
            if nk == k && nv == v {
                ty
            } else {
                store.intern(Ty::Map(nk, nv))
            }
        }
        Ty::Tuple(ts) => {
            let nts: Vec<TypeId> = ts
                .iter()
                .map(|&t| remap_tp(store, t, remap, bound_mask, depth + 1))
                .collect();
            if nts == ts {
                ty
            } else {
                store.intern(Ty::Tuple(nts))
            }
        }
        Ty::Union(ts) => {
            let nts: Vec<TypeId> = ts
                .iter()
                .map(|&t| remap_tp(store, t, remap, bound_mask, depth + 1))
                .collect();
            if nts == ts { ty } else { store.union(nts) }
        }
        Ty::Object(mut o) => {
            if o.nominal.is_some_and(|n| {
                store.is_stdlib_nominal(n) && store.nominal_name(n) != "ReadonlyArray"
            }) {
                return ty;
            }
            let mut changed = false;
            for p in &mut o.properties {
                let np = remap_tp(store, p.ty, remap, bound_mask, depth + 1);
                if np != p.ty {
                    p.ty = np;
                    changed = true;
                }
            }
            if changed {
                store.intern(Ty::Object(o))
            } else {
                ty
            }
        }
        Ty::Callable(mut c) => {
            let mut changed = false;
            for s in &mut c.call_sigs {
                let inner_mask = bound_mask | tp_bound_mask(s.tp_base, s.tp_count);
                for p in &mut s.params {
                    let np = remap_tp(store, p.ty, remap, inner_mask, depth + 1);
                    if np != p.ty {
                        p.ty = np;
                        changed = true;
                    }
                }
                if let Some(r) = s.rest_param.as_mut() {
                    let nr = remap_tp(store, *r, remap, inner_mask, depth + 1);
                    if nr != *r {
                        *r = nr;
                        changed = true;
                    }
                }
                let nr = remap_tp(store, s.ret, remap, inner_mask, depth + 1);
                if nr != s.ret {
                    s.ret = nr;
                    changed = true;
                }
            }
            if changed { store.callable(c) } else { ty }
        }
        _ => ty,
    }
}
