use std::collections::HashSet;

use crate::domain::NumDomain;
use crate::stdlib_bridge::collect_stdlib_properties;
use crate::ty::{Ty, TypeId, TypeStore};

use super::{fn_rest, fn_ty, lookup_member_on_type, opt_param, param, store_parent};

pub(super) const STRING_MEMBERS: &[&str] = &[
    "length",
    "toUpperCase",
    "toLowerCase",
    "trim",
    "trimStart",
    "trimEnd",
    "toString",
    "valueOf",
    "split",
    "includes",
    "startsWith",
    "endsWith",
    "slice",
    "substring",
    "replace",
    "replaceAll",
    "indexOf",
    "lastIndexOf",
    "charCodeAt",
    "charAt",
    "at",
    "padStart",
    "padEnd",
    "repeat",
    "concat",
    "match",
];

pub(super) const NUMBER_MEMBERS: &[&str] = &[
    "toFixed",
    "toString",
    "toPrecision",
    "toExponential",
    "valueOf",
];

pub(super) const BOOLEAN_MEMBERS: &[&str] = &["toString", "valueOf"];

pub(super) const ARRAY_MEMBERS: &[&str] = &[
    "length",
    "push",
    "unshift",
    "pop",
    "shift",
    "at",
    "join",
    "includes",
    "indexOf",
    "lastIndexOf",
    "slice",
    "reverse",
    "toSorted",
    "flat",
    "fill",
    "keys",
    "values",
    "entries",
    "concat",
    "map",
    "flatMap",
    "filter",
    "forEach",
    "find",
    "findLast",
    "findIndex",
    "some",
    "every",
    "reduce",
    "sort",
    "splice",
    "toString",
    "constructor",
];

pub(super) const PROMISE_MEMBERS: &[&str] = &["then", "catch", "finally"];
pub(super) const MAP_MEMBERS: &[&str] = &[
    "size", "get", "set", "has", "delete", "clear", "keys", "values", "entries", "forEach",
];
pub(super) const SET_MEMBERS: &[&str] = &[
    "size", "add", "has", "delete", "clear", "keys", "values", "entries", "forEach",
];
pub(super) const FUNCTION_MEMBERS: &[&str] =
    &["length", "name", "call", "apply", "bind", "toString"];
pub(super) const OBJECT_PROTO_MEMBERS: &[&str] =
    &["toString", "valueOf", "hasOwnProperty", "constructor"];

pub(super) fn lookup_object_proto_member(store: &mut TypeStore, name: &str) -> Option<TypeId> {
    match name {
        "toString" => Some(fn_ty(store, vec![], TypeStore::STRING)),
        "valueOf" => Some(fn_ty(store, vec![], TypeStore::UNKNOWN)),
        "hasOwnProperty" => Some(fn_ty(
            store,
            vec![param("key", TypeStore::STRING)],
            TypeStore::BOOLEAN,
        )),
        "constructor" => {
            let sig = crate::ty::FnSig::simple(
                vec![],
                Some(TypeStore::DYNAMIC_UNRESOLVED),
                TypeStore::DYNAMIC_UNRESOLVED,
            );
            Some(store.callable(crate::ty::CallableTy {
                call_sigs: vec![sig.clone()],
                ctor_sigs: vec![sig],
                is_abstract_ctor: false,
                static_props: Vec::new(),
                prototype_ty: None,
                nominal: None,
                open: false,
            }))
        }
        _ => None,
    }
}

pub(super) fn lookup_string_member(store: &mut TypeStore, name: &str) -> Option<TypeId> {
    let str_ = TypeStore::STRING;
    let num = TypeStore::NUMBER;
    let bool_ = TypeStore::BOOLEAN;
    match name {
        "length" => Some(store.refined_number(NumDomain::non_negative_int())),
        "toUpperCase" | "toLowerCase" | "trim" | "trimStart" | "trimEnd" | "toString"
        | "valueOf" => Some(fn_ty(store, vec![], str_)),
        "split" => {
            let arr = store.array(str_);
            Some(fn_ty(
                store,
                vec![
                    opt_param("separator", TypeStore::UNKNOWN),
                    opt_param("limit", num),
                ],
                arr,
            ))
        }
        "includes" | "startsWith" | "endsWith" => Some(fn_ty(
            store,
            vec![param("search", str_), opt_param("position", num)],
            bool_,
        )),
        "slice" | "substring" => Some(fn_ty(
            store,
            vec![opt_param("start", num), opt_param("end", num)],
            str_,
        )),
        "replace" | "replaceAll" => Some(fn_ty(
            store,
            vec![
                param("search", TypeStore::UNKNOWN),
                param("replacement", TypeStore::UNKNOWN),
            ],
            str_,
        )),
        "indexOf" | "lastIndexOf" => Some(fn_ty(
            store,
            vec![param("search", str_), opt_param("position", num)],
            num,
        )),
        "charCodeAt" => Some(fn_ty(store, vec![opt_param("index", num)], num)),
        "charAt" | "at" => Some(fn_ty(store, vec![opt_param("index", num)], str_)),
        "padStart" | "padEnd" => Some(fn_ty(
            store,
            vec![param("targetLength", num), opt_param("padString", str_)],
            str_,
        )),
        "repeat" => Some(fn_ty(store, vec![param("count", num)], str_)),
        "concat" => Some(fn_rest(store, vec![], str_, str_)),
        "match" => {
            let arr = store.array(str_);
            let ret = store.union([arr, TypeStore::NULL]);
            Some(fn_ty(store, vec![param("regexp", TypeStore::UNKNOWN)], ret))
        }
        _ => None,
    }
}

pub(super) fn lookup_number_member(store: &mut TypeStore, name: &str) -> Option<TypeId> {
    let str_ = TypeStore::STRING;
    let num = TypeStore::NUMBER;
    match name {
        "toFixed" => Some(fn_ty(store, vec![opt_param("digits", num)], str_)),
        "toString" => Some(fn_ty(store, vec![opt_param("radix", num)], str_)),
        "toPrecision" => Some(fn_ty(store, vec![opt_param("precision", num)], str_)),
        "toExponential" => Some(fn_ty(store, vec![opt_param("digits", num)], str_)),
        "valueOf" => Some(fn_ty(store, vec![], num)),
        _ => None,
    }
}

pub(super) fn lookup_boolean_member(store: &mut TypeStore, name: &str) -> Option<TypeId> {
    match name {
        "toString" => Some(fn_ty(store, vec![], TypeStore::STRING)),
        "valueOf" => Some(fn_ty(store, vec![], TypeStore::BOOLEAN)),
        _ => None,
    }
}

pub(super) fn lookup_array_member(
    store: &mut TypeStore,
    elem: TypeId,
    name: &str,
) -> Option<TypeId> {
    let num = TypeStore::NUMBER;
    let str_ = TypeStore::STRING;
    let bool_ = TypeStore::BOOLEAN;
    let void = TypeStore::VOID;
    let arr = store.array(elem);
    match name {
        "length" => Some(store.refined_number(NumDomain::non_negative_int())),
        "push" | "unshift" => Some(fn_rest(store, vec![], elem, num)),
        "pop" | "shift" => {
            let ret = store.union([elem, TypeStore::UNDEFINED]);
            Some(fn_ty(store, vec![], ret))
        }
        "at" => {
            let ret = store.union([elem, TypeStore::UNDEFINED]);
            Some(fn_ty(store, vec![param("index", num)], ret))
        }
        "join" => Some(fn_ty(store, vec![opt_param("separator", str_)], str_)),
        "includes" => Some(fn_ty(
            store,
            vec![param("search", elem), opt_param("fromIndex", num)],
            bool_,
        )),
        "indexOf" | "lastIndexOf" => Some(fn_ty(
            store,
            vec![param("search", elem), opt_param("fromIndex", num)],
            num,
        )),
        "slice" | "reverse" | "toSorted" => Some(fn_ty(
            store,
            vec![opt_param("start", num), opt_param("end", num)],
            arr,
        )),
        "flat" => {
            let ret = store.array(TypeStore::ANY);
            Some(fn_ty(store, vec![opt_param("depth", num)], ret))
        }
        "fill" => Some(fn_ty(
            store,
            vec![
                opt_param("value", elem),
                opt_param("start", num),
                opt_param("end", num),
            ],
            arr,
        )),
        "keys" => {
            let ret = store.array(num);
            Some(fn_ty(store, vec![], ret))
        }
        "values" => Some(fn_ty(store, vec![], arr)),
        "entries" => {
            let pair = store.intern(Ty::Tuple(vec![num, elem]));
            let ret = store.array(pair);
            Some(fn_ty(store, vec![], ret))
        }
        "concat" => Some(fn_rest(store, vec![], TypeStore::UNKNOWN, arr)),
        "map" => {
            let u = store.intern(Ty::TypeParam(0));
            let cb = fn_ty(
                store,
                vec![
                    param("value", elem),
                    opt_param("index", num),
                    opt_param("array", arr),
                ],
                u,
            );
            let ret = store.array(u);
            Some(fn_ty(store, vec![param("callback", cb)], ret))
        }
        "flatMap" => {
            let cb = fn_ty(
                store,
                vec![
                    param("value", elem),
                    opt_param("index", num),
                    opt_param("array", arr),
                ],
                TypeStore::ANY,
            );
            let ret = store.array(TypeStore::ANY);
            Some(fn_ty(store, vec![param("callback", cb)], ret))
        }
        "filter" => {
            let cb = fn_ty(
                store,
                vec![
                    param("value", elem),
                    opt_param("index", num),
                    opt_param("array", arr),
                ],
                bool_,
            );
            Some(fn_ty(store, vec![param("callback", cb)], arr))
        }
        "forEach" => {
            let cb = fn_ty(
                store,
                vec![
                    param("value", elem),
                    opt_param("index", num),
                    opt_param("array", arr),
                ],
                void,
            );
            Some(fn_ty(store, vec![param("callback", cb)], void))
        }
        "find" | "findLast" => {
            let cb = fn_ty(
                store,
                vec![
                    param("value", elem),
                    opt_param("index", num),
                    opt_param("array", arr),
                ],
                bool_,
            );
            let ret = store.union([elem, TypeStore::UNDEFINED]);
            Some(fn_ty(store, vec![param("callback", cb)], ret))
        }
        "findIndex" => {
            let cb = fn_ty(
                store,
                vec![
                    param("value", elem),
                    opt_param("index", num),
                    opt_param("array", arr),
                ],
                bool_,
            );
            Some(fn_ty(store, vec![param("callback", cb)], num))
        }
        "some" | "every" => {
            let cb = fn_ty(
                store,
                vec![
                    param("value", elem),
                    opt_param("index", num),
                    opt_param("array", arr),
                ],
                bool_,
            );
            Some(fn_ty(store, vec![param("callback", cb)], bool_))
        }
        "reduce" => {
            let cb = fn_ty(
                store,
                vec![
                    param("acc", TypeStore::ANY),
                    param("value", elem),
                    opt_param("index", num),
                    opt_param("array", arr),
                ],
                TypeStore::ANY,
            );
            Some(fn_ty(
                store,
                vec![
                    param("callback", cb),
                    opt_param("initialValue", TypeStore::UNKNOWN),
                ],
                TypeStore::ANY,
            ))
        }
        "sort" => Some(fn_ty(
            store,
            vec![opt_param("compareFn", TypeStore::UNKNOWN)],
            arr,
        )),
        "splice" => Some(fn_rest(
            store,
            vec![param("start", num), opt_param("deleteCount", num)],
            elem,
            arr,
        )),
        "toString" => Some(fn_ty(store, vec![], str_)),
        "constructor" => {
            let sig = crate::ty::FnSig::simple(
                vec![],
                Some(TypeStore::DYNAMIC_UNRESOLVED),
                TypeStore::DYNAMIC_UNRESOLVED,
            );
            Some(store.callable(crate::ty::CallableTy {
                call_sigs: vec![sig.clone()],
                ctor_sigs: vec![sig],
                is_abstract_ctor: false,
                static_props: Vec::new(),
                prototype_ty: None,
                nominal: None,
                open: false,
            }))
        }
        _ => None,
    }
}

pub(super) fn lookup_promise_member(
    store: &mut TypeStore,
    inner: TypeId,
    name: &str,
) -> Option<TypeId> {
    let void_fn = fn_ty(store, vec![], TypeStore::VOID);
    match name {
        "then" => {
            let on_fulfilled = fn_ty(store, vec![param("value", inner)], TypeStore::ANY);
            let on_rejected = fn_ty(
                store,
                vec![param("reason", TypeStore::UNKNOWN)],
                TypeStore::ANY,
            );
            let ret = store.promise(TypeStore::ANY);
            Some(fn_ty(
                store,
                vec![
                    opt_param("onFulfilled", on_fulfilled),
                    opt_param("onRejected", on_rejected),
                ],
                ret,
            ))
        }
        "catch" => {
            let on_rejected = fn_ty(
                store,
                vec![param("reason", TypeStore::UNKNOWN)],
                TypeStore::ANY,
            );
            let ret = store.promise(inner);
            Some(fn_ty(
                store,
                vec![opt_param("onRejected", on_rejected)],
                ret,
            ))
        }
        "finally" => {
            let ret = store.promise(inner);
            Some(fn_ty(store, vec![opt_param("onFinally", void_fn)], ret))
        }
        _ => None,
    }
}

pub(super) fn lookup_map_member(
    store: &mut TypeStore,
    k: TypeId,
    v: TypeId,
    name: &str,
) -> Option<TypeId> {
    let map_ty = store.intern(Ty::Map(k, v));
    match name {
        "size" => Some(store.refined_number(NumDomain::non_negative_int())),
        "get" => {
            let ret = store.union([v, TypeStore::UNDEFINED]);
            Some(fn_ty(store, vec![param("key", k)], ret))
        }
        "set" => Some(fn_ty(
            store,
            vec![param("key", k), param("value", v)],
            map_ty,
        )),
        "has" | "delete" => Some(fn_ty(store, vec![param("key", k)], TypeStore::BOOLEAN)),
        "clear" => Some(fn_ty(store, vec![], TypeStore::VOID)),
        "keys" => {
            let ret = store.array(k);
            Some(fn_ty(store, vec![], ret))
        }
        "values" => {
            let ret = store.array(v);
            Some(fn_ty(store, vec![], ret))
        }
        "entries" => {
            let pair = store.intern(Ty::Tuple(vec![k, v]));
            let ret = store.array(pair);
            Some(fn_ty(store, vec![], ret))
        }
        "forEach" => {
            let cb = fn_ty(
                store,
                vec![
                    param("value", v),
                    opt_param("key", k),
                    opt_param("map", map_ty),
                ],
                TypeStore::VOID,
            );
            Some(fn_ty(
                store,
                vec![param("callback", cb), opt_param("thisArg", TypeStore::ANY)],
                TypeStore::VOID,
            ))
        }
        _ => None,
    }
}

pub(super) fn lookup_set_member(store: &mut TypeStore, v: TypeId, name: &str) -> Option<TypeId> {
    let set_ty = store.intern(Ty::Set(v));
    match name {
        "size" => Some(store.refined_number(NumDomain::non_negative_int())),
        "add" => Some(fn_ty(store, vec![param("value", v)], set_ty)),
        "has" | "delete" => Some(fn_ty(store, vec![param("value", v)], TypeStore::BOOLEAN)),
        "clear" => Some(fn_ty(store, vec![], TypeStore::VOID)),
        "keys" | "values" => {
            let ret = store.array(v);
            Some(fn_ty(store, vec![], ret))
        }
        "entries" => {
            let pair = store.intern(Ty::Tuple(vec![v, v]));
            let ret = store.array(pair);
            Some(fn_ty(store, vec![], ret))
        }
        "forEach" => {
            let cb = fn_ty(
                store,
                vec![param("value", v), opt_param("value2", v)],
                TypeStore::VOID,
            );
            Some(fn_ty(store, vec![param("callback", cb)], TypeStore::VOID))
        }
        _ => None,
    }
}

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
            } else {
                for p in &obj.properties {
                    out.push((p.name.clone(), p.ty));
                }
            }
            if let Some(mut parent) = store_parent(store, obj.nominal) {
                let mut steps = 0usize;
                while let Some(pid) = parent {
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
            for &n in OBJECT_PROTO_MEMBERS {
                if let Some(t) = lookup_object_proto_member(store, n) {
                    out.push((n.into(), t));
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
