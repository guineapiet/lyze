use std::collections::HashSet;

use crate::stdlib_bridge::collect_stdlib_properties;
use crate::ty::{Ty, TypeId, TypeStore};

use super::iterator::{ITERATOR_PROTO_MEMBERS, extract_iterator_elem, lookup_iterator_member};
use super::primitives::{
    ARRAY_MEMBERS, BOOLEAN_MEMBERS, FUNCTION_MEMBERS, MAP_MEMBERS, NUMBER_MEMBERS,
    OBJECT_PROTO_MEMBERS, PROMISE_MEMBERS, SET_MEMBERS, STRING_MEMBERS, lookup_array_member,
    lookup_boolean_member, lookup_map_member, lookup_number_member, lookup_object_proto_member,
    lookup_promise_member, lookup_set_member, lookup_string_member,
};
use super::{lookup_member_on_type, store_parent};

pub fn list_properties(store: &mut TypeStore, ty: TypeId) -> Vec<(Box<str>, TypeId)> {
    let mut out = Vec::new();
    collect_properties(store, ty, &mut out, 0);
    out.sort_by(|a, b| a.0.cmp(&b.0));
    out.dedup_by(|a, b| a.0 == b.0);
    out
}

fn merge_stdlib_props(store: &mut TypeStore, iface_name: &str, out: &mut Vec<(Box<str>, TypeId)>) {
    let existing: HashSet<Box<str>> = out.iter().map(|(n, _)| n.clone()).collect();
    for (name, ty) in collect_stdlib_properties(store, iface_name) {
        if !existing.contains(&name) {
            out.push((name, ty));
        }
    }
}

fn collect_properties(
    store: &mut TypeStore,
    ty: TypeId,
    out: &mut Vec<(Box<str>, TypeId)>,
    depth: usize,
) {
    if depth > 8 {
        return;
    }
    let cloned = store.get(ty).clone();
    match cloned {
        Ty::Null | Ty::Undefined | Ty::Void | Ty::Never => {}
        Ty::TypeParam(idx) => {
            if let Some(bound) = store.type_param_bound(idx) {
                collect_properties(store, bound, out, depth + 1);
            }
        }
        Ty::Union(members) => {
            for member in members {
                collect_properties(store, member, out, depth + 1);
            }
        }
        Ty::String | Ty::StringLiteral(_) | Ty::RefinedString(_) => {
            for &n in STRING_MEMBERS {
                if let Some(t) = lookup_string_member(store, n) {
                    out.push((n.into(), t));
                }
            }
            merge_stdlib_props(store, "String", out);
        }
        Ty::Number | Ty::NumberLiteral(_) | Ty::RefinedNumber(_) => {
            for &n in NUMBER_MEMBERS {
                if let Some(t) = lookup_number_member(store, n) {
                    out.push((n.into(), t));
                }
            }
            merge_stdlib_props(store, "Number", out);
        }
        Ty::Boolean | Ty::BoolLiteral(_) => {
            for &n in BOOLEAN_MEMBERS {
                if let Some(t) = lookup_boolean_member(store, n) {
                    out.push((n.into(), t));
                }
            }
            merge_stdlib_props(store, "Boolean", out);
        }
        Ty::Array(elem) => {
            for &n in ARRAY_MEMBERS {
                if let Some(t) = lookup_array_member(store, elem, n) {
                    out.push((n.into(), t));
                }
            }
            merge_stdlib_props(store, "Array", out);
        }
        Ty::Tuple(items) => {
            let elem = store.union(items);
            for &n in ARRAY_MEMBERS {
                if let Some(t) = lookup_array_member(store, elem, n) {
                    out.push((n.into(), t));
                }
            }
            merge_stdlib_props(store, "Array", out);
        }
        Ty::Promise(inner) => {
            for &n in PROMISE_MEMBERS {
                if let Some(t) = lookup_promise_member(store, inner, n) {
                    out.push((n.into(), t));
                }
            }
            merge_stdlib_props(store, "Promise", out);
        }
        Ty::Map(k, v) => {
            for &n in MAP_MEMBERS {
                if let Some(t) = lookup_map_member(store, k, v, n) {
                    out.push((n.into(), t));
                }
            }
            merge_stdlib_props(store, "Map", out);
        }
        Ty::Set(v) => {
            for &n in SET_MEMBERS {
                if let Some(t) = lookup_set_member(store, v, n) {
                    out.push((n.into(), t));
                }
            }
            merge_stdlib_props(store, "Set", out);
        }
        Ty::Object(obj) => {
            if let Some(nom) = obj.nominal
                && store.is_lazy_namespace(nom)
                && let Some(inst) = store.hydrate_lazy_namespace(nom)
                && let Ty::Object(ns_obj) = store.get(inst)
            {
                for p in &ns_obj.properties {
                    out.push((p.name.clone(), p.ty));
                }
            } else if let Some(nom) = obj.nominal
                && store.is_nominal_pending(nom)
                && let Some(inst) = store.hydrate_nominal(nom)
                && let Ty::Object(h_obj) = store.get(inst)
            {
                for p in &h_obj.properties {
                    out.push((p.name.clone(), p.ty));
                }
            } else {
                for p in &obj.properties {
                    out.push((p.name.clone(), p.ty));
                }
            }
            if let Some(mut parent) = store_parent(store, obj.nominal) {
                let mut steps = 0usize;
                while let Some(pid) = parent {
                    let _ = store.hydrate_nominal(pid);
                    if let Some(pty) = store.nominal_instance_ty(pid)
                        && let Ty::Object(pobj) = store.get(pty)
                    {
                        for p in &pobj.properties {
                            out.push((p.name.clone(), p.ty));
                        }
                    }
                    parent = store.nominal_parent(pid);
                    steps += 1;
                    if steps > 32 {
                        break;
                    }
                }
            }
            if let Some(nom) = obj.nominal {
                let nom_name = store.nominal_name(nom).to_owned();
                merge_stdlib_props(store, &nom_name, out);
            }
            if let Some(elem) = extract_iterator_elem(store, &obj) {
                for &n in ITERATOR_PROTO_MEMBERS {
                    if let Some(t) = lookup_iterator_member(store, elem, n) {
                        out.push((n.into(), t));
                    }
                }
            }
            if !obj.null_proto {
                for &n in OBJECT_PROTO_MEMBERS {
                    if let Some(t) = lookup_object_proto_member(store, n) {
                        out.push((n.into(), t));
                    }
                }
            }
        }
        Ty::Callable(c) => {
            let static_props: Vec<(Box<str>, TypeId)> = c
                .static_props
                .iter()
                .map(|p| (p.name.clone(), p.ty))
                .collect();
            let stdlib_nom = c
                .nominal
                .filter(|&nom| store.is_stdlib_nominal(nom))
                .map(|nom| store.nominal_name(nom).to_owned());
            out.extend(static_props);
            if let Some(nom_name) = stdlib_nom {
                merge_stdlib_props(store, &nom_name, out);
            }
            for &n in FUNCTION_MEMBERS {
                if let Some(t) = lookup_member_on_type(store, ty, n) {
                    out.push((n.into(), t));
                }
            }
        }
        _ => {}
    }
}
