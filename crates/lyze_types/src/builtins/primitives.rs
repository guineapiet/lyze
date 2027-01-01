use crate::domain::NumDomain;
use crate::ty::{Ty, TypeId, TypeStore};

use super::{fn_rest, fn_ty, opt_param, param, prop};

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
    "matchAll",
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
        "hasOwnProperty" => {
            let prop_key = store.union([TypeStore::STRING, TypeStore::NUMBER, TypeStore::SYMBOL]);
            Some(fn_ty(
                store,
                vec![param("key", prop_key)],
                TypeStore::BOOLEAN,
            ))
        }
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
        "charAt" => Some(fn_ty(store, vec![opt_param("index", num)], str_)),
        "at" => {
            let ret = if store.is_strict_mode() {
                store.union([str_, TypeStore::UNDEFINED])
            } else {
                str_
            };
            Some(fn_ty(store, vec![opt_param("index", num)], ret))
        }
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
        "matchAll" => {
            let groups_dict = store.object_full(vec![], Some(str_), None);
            let groups_ty = store.union([groups_dict, TypeStore::UNDEFINED]);
            let match_obj = store.object(vec![
                prop("0", str_),
                prop("index", num),
                prop("input", str_),
                prop("length", num),
                prop("groups", groups_ty),
            ]);
            let iter = store.make_iterable_iterator(match_obj);
            Some(fn_ty(
                store,
                vec![param("regexp", TypeStore::UNKNOWN)],
                iter,
            ))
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
            let ret = if elem == TypeStore::NEVER {
                TypeStore::UNDEFINED
            } else {
                store.union([elem, TypeStore::UNDEFINED])
            };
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
        "slice" | "reverse" => Some(fn_ty(
            store,
            vec![opt_param("start", num), opt_param("end", num)],
            arr,
        )),
        "toSorted" => {
            let cmp = fn_ty(store, vec![param("a", elem), param("b", elem)], num);
            Some(fn_ty(store, vec![opt_param("compareFn", cmp)], arr))
        }
        "flat" => {
            let ret = store.array(TypeStore::UNKNOWN);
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
            let ret = store.make_iterable_iterator(num);
            Some(fn_ty(store, vec![], ret))
        }
        "values" => {
            let ret = store.make_iterable_iterator(elem);
            Some(fn_ty(store, vec![], ret))
        }
        "entries" => {
            let pair = store.intern(Ty::Tuple(vec![num, elem]));
            let ret = store.make_iterable_iterator(pair);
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
                TypeStore::UNKNOWN,
            );
            let ret = store.array(TypeStore::UNKNOWN);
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
            let u = store.intern(Ty::TypeParam(0));
            let cb = fn_ty(
                store,
                vec![
                    param("acc", u),
                    param("value", elem),
                    opt_param("index", num),
                    opt_param("array", arr),
                ],
                u,
            );
            let mut sig = crate::ty::FnSig::simple(
                vec![param("callback", cb), opt_param("initialValue", u)],
                None,
                u,
            );
            sig.tp_base = 0;
            sig.tp_count = 1;
            Some(store.function(sig))
        }
        "sort" => {
            let cmp = fn_ty(store, vec![param("a", elem), param("b", elem)], num);
            Some(fn_ty(store, vec![opt_param("compareFn", cmp)], arr))
        }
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
            let on_fulfilled = fn_ty(store, vec![param("value", inner)], TypeStore::UNKNOWN);
            let on_rejected = fn_ty(
                store,
                vec![param("reason", TypeStore::UNKNOWN)],
                TypeStore::UNKNOWN,
            );
            let ret = store.promise(TypeStore::UNKNOWN);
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
                TypeStore::UNKNOWN,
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
            let ret = if store.is_strict_mode() {
                let inner = if matches!(store.get(v), Ty::Unknown) {
                    TypeStore::DYNAMIC_OPEN_PROP
                } else {
                    v
                };
                store.union([inner, TypeStore::UNDEFINED])
            } else if !store.is_gradual(v) && !matches!(store.get(v), Ty::Unknown) {
                store.union([v, TypeStore::UNDEFINED])
            } else {
                v
            };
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
            let ret = store.make_iterable_iterator(k);
            Some(fn_ty(store, vec![], ret))
        }
        "values" => {
            let ret = store.make_iterable_iterator(v);
            Some(fn_ty(store, vec![], ret))
        }
        "entries" => {
            let pair = store.intern(Ty::Tuple(vec![k, v]));
            let ret = store.make_iterable_iterator(pair);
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
                vec![
                    param("callback", cb),
                    opt_param("thisArg", TypeStore::UNKNOWN),
                ],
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
            let ret = store.make_iterable_iterator(v);
            Some(fn_ty(store, vec![], ret))
        }
        "entries" => {
            let pair = store.intern(Ty::Tuple(vec![v, v]));
            let ret = store.make_iterable_iterator(pair);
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
