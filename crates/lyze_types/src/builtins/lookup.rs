use crate::domain::NumDomain;
use crate::stdlib_bridge::materialize_stdlib_member;
use crate::ty::{Ty, TypeId, TypeStore};

use super::exceptions::apply_member_effects;
use super::iterator::{extract_iterator_elem, lookup_iterator_member};
use super::primitives::{
    lookup_array_member, lookup_boolean_member, lookup_map_member, lookup_number_member,
    lookup_object_proto_member, lookup_promise_member, lookup_set_member, lookup_string_member,
};
use super::{fn_rest, fn_ty, opt_param, store_parent};

pub fn lookup_member_on_type(store: &mut TypeStore, ty: TypeId, prop_name: &str) -> Option<TypeId> {
    let ty = store.unwrap_recursive_alias(ty);
    match store.get(ty).clone() {
        Ty::Any | Ty::Dynamic(_) | Ty::Error => Some(ty),
        Ty::TypeParam(idx) => {
            let bound = store.type_param_bound(idx)?;
            lookup_member_on_type(store, bound, prop_name)
        }
        Ty::Union(members) => {
            let mut found = Vec::with_capacity(members.len());
            for m in members {
                found.push(lookup_member_on_type(store, m, prop_name)?);
            }
            if found.is_empty() {
                None
            } else {
                Some(store.union(found))
            }
        }
        Ty::String | Ty::StringLiteral(_) => lookup_string_member(store, prop_name)
            .or_else(|| materialize_stdlib_member(store, "String", prop_name)),
        Ty::RefinedString(sd) => {
            if prop_name == "length" {
                return Some(store.refined_number(sd.len));
            }
            lookup_string_member(store, prop_name)
                .or_else(|| materialize_stdlib_member(store, "String", prop_name))
        }
        Ty::Number | Ty::NumberLiteral(_) | Ty::RefinedNumber(_) => {
            lookup_number_member(store, prop_name)
                .or_else(|| materialize_stdlib_member(store, "Number", prop_name))
        }
        Ty::BigInt | Ty::RefinedBigInt(_) => match prop_name {
            "toString" => Some(fn_ty(
                store,
                vec![opt_param("radix", TypeStore::NUMBER)],
                TypeStore::STRING,
            )),
            "valueOf" => Some(fn_ty(store, vec![], TypeStore::BIGINT)),
            _ => materialize_stdlib_member(store, "BigInt", prop_name),
        },
        Ty::Symbol | Ty::RefinedSymbol(_) => match prop_name {
            "toString" => Some(fn_ty(store, vec![], TypeStore::STRING)),
            "valueOf" => Some(fn_ty(store, vec![], TypeStore::SYMBOL)),
            "description" => Some(store.union([TypeStore::STRING, TypeStore::UNDEFINED])),
            _ => materialize_stdlib_member(store, "Symbol", prop_name),
        },
        Ty::Boolean | Ty::BoolLiteral(_) => lookup_boolean_member(store, prop_name)
            .or_else(|| materialize_stdlib_member(store, "Boolean", prop_name)),
        Ty::Array(elem) => {
            if prop_name.parse::<usize>().is_ok() {
                return Some(elem);
            }
            lookup_array_member(store, elem, prop_name)
                .or_else(|| materialize_stdlib_member(store, "Array", prop_name))
        }
        Ty::Tuple(items) => {
            if prop_name == "length" {
                return Some(store.number_lit((items.len() as f64).to_bits()));
            }
            if let Ok(idx) = prop_name.parse::<usize>()
                && let Some(&item) = items.get(idx)
            {
                return Some(item);
            }
            let elem = store.union(items);
            lookup_array_member(store, elem, prop_name)
                .or_else(|| materialize_stdlib_member(store, "Array", prop_name))
        }
        Ty::Promise(inner) => lookup_promise_member(store, inner, prop_name)
            .or_else(|| materialize_stdlib_member(store, "Promise", prop_name)),
        Ty::Map(k, v) => lookup_map_member(store, k, v, prop_name)
            .or_else(|| materialize_stdlib_member(store, "Map", prop_name)),
        Ty::Set(v) => lookup_set_member(store, v, prop_name)
            .or_else(|| materialize_stdlib_member(store, "Set", prop_name)),
        Ty::Object(obj) => {
            if let Some(nom) = obj.nominal
                && store.nominal_name(nom) == "ReadonlyArray"
                && let Some(elem) = obj.number_index
            {
                if matches!(
                    prop_name,
                    "push"
                        | "pop"
                        | "shift"
                        | "unshift"
                        | "splice"
                        | "sort"
                        | "reverse"
                        | "fill"
                        | "copyWithin"
                ) {
                    return None;
                }
                return lookup_array_member(store, elem, prop_name);
            }
            if let Some(p) = obj.properties.iter().find(|p| &*p.name == prop_name) {
                if matches!(p.ty, TypeStore::UNKNOWN | TypeStore::DYNAMIC_UNRESOLVED)
                    && let Some(nom) = obj.nominal
                    && let Some(canon_ty) = store.hydrate_nominal(nom)
                    && let Ty::Object(canon_obj) = store.get(canon_ty)
                    && let Some(cp) = canon_obj.properties.iter().find(|p| &*p.name == prop_name)
                    && !matches!(cp.ty, TypeStore::UNKNOWN | TypeStore::DYNAMIC_UNRESOLVED)
                {
                    return Some(cp.ty);
                }
                return Some(p.ty);
            }
            if let Some(nom) = obj.nominal {
                if store.is_lazy_namespace(nom) {
                    if let Some(ty) = store.lookup_lazy_namespace_prop(nom, prop_name) {
                        return Some(ty);
                    }
                    if !obj.null_proto {
                        return lookup_object_proto_member(store, prop_name);
                    }
                    return None;
                }
                if let Some(canon_ty) = store.hydrate_nominal(nom)
                    && let Ty::Object(canon_obj) = store.get(canon_ty)
                    && let Some(p) = canon_obj.properties.iter().find(|p| &*p.name == prop_name)
                {
                    let p_ty = p.ty;
                    if store.has_free_type_param(p_ty) && store.contains_type_param(canon_ty) {
                        let mut csubst = Vec::new();
                        store.unify_type_param_widen(canon_ty, ty, &mut csubst);
                        if !csubst.is_empty() {
                            return Some(store.substitute_type_params(p_ty, &csubst));
                        }
                    }
                    return Some(p_ty);
                }
            }
            if let Some(mut parent) = store_parent(store, obj.nominal) {
                let mut accumulated_subst = obj
                    .nominal
                    .and_then(|n| store.nominal_super_type_args(n).map(|s| s.to_vec()));
                let mut steps = 0usize;
                while let Some(pid) = parent {
                    if let Some(pty) = store.hydrate_nominal(pid)
                        && let Ty::Object(pobj) = store.get(pty)
                        && let Some(p) = pobj.properties.iter().find(|p| &*p.name == prop_name)
                    {
                        let ty = if let Some(ref subst) = accumulated_subst {
                            store.substitute_type_params(p.ty, subst)
                        } else {
                            p.ty
                        };
                        return Some(ty);
                    }
                    if let Some(args) = store.nominal_super_type_args(pid) {
                        accumulated_subst = Some(args.to_vec());
                    }
                    parent = store.nominal_parent(pid);
                    steps += 1;
                    if steps > 32 {
                        break;
                    }
                }
            }
            if let Some(nom) = obj.nominal
                && store.is_stdlib_nominal(nom)
            {
                let nom_name = store.nominal_name(nom).to_owned();
                if let Some(mty) = materialize_stdlib_member(store, &nom_name, prop_name) {
                    return Some(apply_member_effects(store, &nom_name, prop_name, mty));
                }
            }
            if let Some(idx_ty) = obj.string_index {
                return Some(idx_ty);
            }
            if prop_name.parse::<usize>().is_ok()
                && let Some(num_ty) = obj.number_index
            {
                return Some(num_ty);
            }
            if let Some(elem) = extract_iterator_elem(store, &obj)
                && let Some(mty) = lookup_iterator_member(store, elem, prop_name)
            {
                return Some(mty);
            }
            if obj.null_proto {
                None
            } else {
                lookup_object_proto_member(store, prop_name)
            }
        }
        Ty::Callable(c) => {
            if let Some(p) = c.static_props.iter().find(|p| &*p.name == prop_name) {
                return Some(p.ty);
            }
            if prop_name == "prototype" {
                return Some(
                    c.prototype_ty
                        .unwrap_or_else(|| store.open_object(Vec::new(), None, None)),
                );
            }
            match prop_name {
                "length" => Some(store.refined_number(NumDomain::non_negative_int())),
                "name" => Some(TypeStore::STRING),
                "toString" => Some(fn_ty(store, vec![], TypeStore::STRING)),
                "constructor" => Some(store.callable(crate::ty::CallableTy {
                    call_sigs: vec![crate::ty::FnSig::simple(
                        vec![],
                        Some(TypeStore::DYNAMIC_UNRESOLVED),
                        TypeStore::DYNAMIC_UNRESOLVED,
                    )],
                    ctor_sigs: vec![crate::ty::FnSig::simple(
                        vec![],
                        Some(TypeStore::DYNAMIC_UNRESOLVED),
                        TypeStore::DYNAMIC_UNRESOLVED,
                    )],
                    is_abstract_ctor: false,
                    static_props: Vec::new(),
                    prototype_ty: None,
                    nominal: None,
                    open: false,
                })),
                "call" | "apply" | "bind" => Some(fn_rest(
                    store,
                    vec![opt_param("thisArg", TypeStore::UNKNOWN)],
                    TypeStore::UNKNOWN,
                    TypeStore::DYNAMIC_UNRESOLVED,
                )),
                _ => {
                    if let Some(nom) = c.nominal
                        && store.is_stdlib_nominal(nom)
                    {
                        let nom_name = store.nominal_name(nom).to_owned();
                        if let Some(mty) = materialize_stdlib_member(store, &nom_name, prop_name) {
                            return Some(apply_member_effects(store, &nom_name, prop_name, mty));
                        }
                    }
                    None
                }
            }
        }
        _ => None,
    }
}
