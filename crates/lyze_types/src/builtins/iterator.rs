use crate::ty::{FnSig, ObjectTy, Ty, TypeId, TypeStore};

use super::{fn_ty, opt_param, param};

pub(crate) const ITERATOR_PROTO_MEMBERS: &[&str] = &[
    "toArray", "map", "filter", "flatMap", "take", "drop", "reduce", "forEach", "some", "every",
    "find",
];

fn clean_iterator_elem(store: &TypeStore, elem: TypeId) -> TypeId {
    match store.get(elem) {
        Ty::Union(ms) if ms.len() == 2 && ms.contains(&TypeStore::UNDEFINED) => ms
            .iter()
            .copied()
            .find(|&m| m != TypeStore::UNDEFINED)
            .unwrap_or(elem),
        _ => elem,
    }
}

pub(crate) fn extract_iterator_elem(store: &TypeStore, obj: &ObjectTy) -> Option<TypeId> {
    if obj.nominal.is_none()
        && obj.properties.iter().any(|p| p.name.as_ref() == "next")
        && let Some((elem, false)) = store.extract_iterable_target_elem(obj)
    {
        return Some(clean_iterator_elem(store, elem));
    }
    if let Some(nom) = obj.nominal {
        let name = store.nominal_name(nom);
        if matches!(
            name,
            "IteratorObject" | "IterableIterator" | "Generator" | "Iterator"
        ) && let Some((elem, false)) = store.extract_iterable_target_elem(obj)
        {
            return Some(clean_iterator_elem(store, elem));
        }
    }
    None
}

pub(super) fn lookup_iterator_member(
    store: &mut TypeStore,
    elem: TypeId,
    name: &str,
) -> Option<TypeId> {
    let num = TypeStore::NUMBER;
    let bool_ = TypeStore::BOOLEAN;
    let void = TypeStore::VOID;
    let iter_self = store.make_iterable_iterator(elem);
    match name {
        "toArray" => {
            let ret = store.array(elem);
            Some(fn_ty(store, vec![], ret))
        }
        "map" => {
            let t1 = store.intern(Ty::TypeParam(0));
            let cb = fn_ty(store, vec![param("value", elem), param("index", num)], t1);
            let ret = store.make_iterable_iterator(t1);
            let mut sig = FnSig::simple(vec![param("callbackfn", cb)], None, ret);
            sig.tp_base = 0;
            sig.tp_count = 1;
            Some(store.function(sig))
        }
        "filter" => {
            let cb = fn_ty(
                store,
                vec![param("value", elem), param("index", num)],
                TypeStore::UNKNOWN,
            );
            Some(fn_ty(store, vec![param("predicate", cb)], iter_self))
        }
        "flatMap" => {
            let t1 = store.intern(Ty::TypeParam(0));
            let iter_t1 = store.make_iterable(t1);
            let cb = fn_ty(
                store,
                vec![param("value", elem), param("index", num)],
                iter_t1,
            );
            let ret = store.make_iterable_iterator(t1);
            let mut sig = FnSig::simple(vec![param("callbackfn", cb)], None, ret);
            sig.tp_base = 0;
            sig.tp_count = 1;
            Some(store.function(sig))
        }
        "take" | "drop" => {
            let mut sig = FnSig::simple(vec![param("limit", num)], None, iter_self);
            if let Some(nom) = store.stdlib_nominal_by_name("RangeError")
                && let Some(inst) = store.nominal_instance_ty(nom)
            {
                sig.throws = vec![inst];
            }
            Some(store.function(sig))
        }
        "reduce" => {
            let t1 = store.intern(Ty::TypeParam(0));
            let cb = fn_ty(
                store,
                vec![param("acc", t1), param("value", elem), param("index", num)],
                t1,
            );
            let mut sig = FnSig::simple(
                vec![param("callbackfn", cb), opt_param("initialValue", t1)],
                None,
                t1,
            );
            sig.tp_base = 0;
            sig.tp_count = 1;
            if let Some(nom) = store.stdlib_nominal_by_name("TypeError")
                && let Some(inst) = store.nominal_instance_ty(nom)
            {
                sig.ambient_throws = vec![inst];
            }
            Some(store.function(sig))
        }
        "forEach" => {
            let cb = fn_ty(store, vec![param("value", elem), param("index", num)], void);
            Some(fn_ty(store, vec![param("callbackfn", cb)], void))
        }
        "some" | "every" => {
            let cb = fn_ty(
                store,
                vec![param("value", elem), param("index", num)],
                TypeStore::UNKNOWN,
            );
            Some(fn_ty(store, vec![param("predicate", cb)], bool_))
        }
        "find" => {
            let cb = fn_ty(
                store,
                vec![param("value", elem), param("index", num)],
                TypeStore::UNKNOWN,
            );
            let ret = store.union([elem, TypeStore::UNDEFINED]);
            Some(fn_ty(store, vec![param("predicate", cb)], ret))
        }
        _ => None,
    }
}
