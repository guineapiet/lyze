mod dom;
pub(crate) mod exceptions;
mod primitives;

use std::collections::HashMap;

use crate::domain::NumDomain;
use crate::stdlib_bridge::{
    ensure_stdlib_nominal, materialize_stdlib_global, materialize_stdlib_member,
};
use crate::ty::{FnSig, NominalId, ParamTy, PropTy, Ty, TypeId, TypeStore};

pub(crate) use self::dom::abort_signal_with_reason;
use self::dom::{build_dom_overlay, make_error_hierarchy};
use self::exceptions::{apply_global_effects, apply_member_effects};
pub use self::primitives::list_properties;
use self::primitives::{
    lookup_array_member, lookup_boolean_member, lookup_map_member, lookup_number_member,
    lookup_object_proto_member, lookup_promise_member, lookup_set_member, lookup_string_member,
};

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum EnvKind {
    Browser,
    NodeCjs,
    Universal,
}

pub(crate) struct Builtins {
    pub globals: HashMap<Box<str>, TypeId>,
    pub ctor_instances: HashMap<Box<str>, TypeId>,
}

pub(super) fn param(name: &str, ty: TypeId) -> ParamTy {
    ParamTy {
        name: name.into(),
        ty,
        optional: false,
    }
}

pub(super) fn opt_param(name: &str, ty: TypeId) -> ParamTy {
    ParamTy {
        name: name.into(),
        ty,
        optional: true,
    }
}

pub(super) fn prop(name: &str, ty: TypeId) -> PropTy {
    PropTy {
        name: name.into(),
        ty,
        optional: false,
        readonly: false,
        visibility: crate::ty::PropVisibility::Public,
    }
}

pub(super) fn opt_prop(name: &str, ty: TypeId) -> PropTy {
    PropTy {
        name: name.into(),
        ty,
        optional: true,
        readonly: false,
        visibility: crate::ty::PropVisibility::Public,
    }
}

pub(super) fn fn_ty(store: &mut TypeStore, params: Vec<ParamTy>, ret: TypeId) -> TypeId {
    store.intern(Ty::Function(FnSig::simple(params, None, ret)))
}

pub(super) fn fn_ty_throws(
    store: &mut TypeStore,
    params: Vec<ParamTy>,
    ret: TypeId,
    throws: Vec<TypeId>,
) -> TypeId {
    let mut sig = FnSig::simple(params, None, ret);
    sig.throws = throws;
    store.intern(Ty::Function(sig))
}

pub(super) fn fn_ty_rejects(
    store: &mut TypeStore,
    params: Vec<ParamTy>,
    ret: TypeId,
    rejects: Vec<TypeId>,
) -> TypeId {
    let mut sig = FnSig::simple(params, None, ret);
    sig.rejects = rejects;
    store.intern(Ty::Function(sig))
}

pub(super) fn fn_rest(
    store: &mut TypeStore,
    params: Vec<ParamTy>,
    rest: TypeId,
    ret: TypeId,
) -> TypeId {
    store.intern(Ty::Function(FnSig::simple(params, Some(rest), ret)))
}

pub(super) fn make_ctor_obj(
    store: &mut TypeStore,
    name: &str,
    props: Vec<PropTy>,
    ctor_sig: FnSig,
) -> TypeId {
    let ctor_name = format!("{name}Constructor");
    let nom = store
        .nominal_by_name(&ctor_name)
        .unwrap_or_else(|| store.new_nominal(ctor_name, None));
    let ty = store.object_with_ctor(props, None, Some(nom), Some(Box::new(ctor_sig)));
    store.set_nominal_instance_ty(nom, ty);
    ty
}

pub(super) fn fn_ctor_obj(
    store: &mut TypeStore,
    name: &str,
    params: Vec<ParamTy>,
    rest: Option<TypeId>,
    ret: TypeId,
    throws: Vec<TypeId>,
) -> TypeId {
    let mut sig = FnSig::simple(params, rest, ret);
    sig.throws = throws;
    make_ctor_obj(store, name, Vec::new(), sig)
}

pub(super) fn add_ctor(
    globals: &mut HashMap<Box<str>, TypeId>,
    ctor_instances: &mut HashMap<Box<str>, TypeId>,
    name: &str,
    ctor_ty: TypeId,
    instance_ty: TypeId,
) {
    globals.insert(name.into(), ctor_ty);
    ctor_instances.insert(name.into(), instance_ty);
}

pub(crate) fn populate_builtins(store: &mut TypeStore, env: EnvKind) -> Builtins {
    let mut globals = HashMap::with_capacity(96);
    let mut ctor_instances = HashMap::with_capacity(48);
    let (num, str_, bool_, undef, void, any, unknown) = (
        TypeStore::NUMBER,
        TypeStore::STRING,
        TypeStore::BOOLEAN,
        TypeStore::UNDEFINED,
        TypeStore::VOID,
        TypeStore::ANY,
        TypeStore::UNKNOWN,
    );
    let str_or_undef = store.union([str_, undef]);
    let str_arr = store.array(str_);
    let any_arr = store.array(any);
    let unknown_to_bool = fn_ty(store, vec![param("v", unknown)], bool_);
    let unknown_to_any = fn_ty(store, vec![param("v", unknown)], any);
    let str_fn_0 = fn_ty(store, vec![], str_);
    let void_fn_0 = fn_ty(store, vec![], void);
    let promise_any = store.promise(any);
    let promise_unknown = store.promise(unknown);
    let promise_any_arr = store.promise(any_arr);

    let errs = make_error_hierarchy(store, &mut globals, &mut ctor_instances);
    let (type_err, syn_err, uri_err) = (errs["TypeError"], errs["SyntaxError"], errs["URIError"]);
    let (inv_char_err, data_clone_err) = (errs["InvalidCharacterError"], errs["DataCloneError"]);
    let dom = build_dom_overlay(store, &errs, &mut globals, &mut ctor_instances);

    let obj_keys = fn_ty(store, vec![param("o", unknown)], str_arr);
    let obj_arr = fn_ty(store, vec![param("o", unknown)], any_arr);
    let obj_assign = fn_rest(store, vec![param("target", unknown)], unknown, any);
    let obj_has_own = fn_ty(store, vec![param("o", unknown), param("key", str_)], bool_);
    let obj_is = fn_ty(store, vec![param("a", unknown), param("b", unknown)], bool_);
    let obj_ctor = make_ctor_obj(
        store,
        "Object",
        vec![
            prop("keys", obj_keys),
            prop("values", obj_arr),
            prop("entries", obj_arr),
            prop("assign", obj_assign),
            prop("freeze", unknown_to_any),
            prop("create", unknown_to_any),
            prop("hasOwn", obj_has_own),
            prop("fromEntries", unknown_to_any),
            prop("is", obj_is),
        ],
        FnSig::simple(vec![opt_param("value", unknown)], None, any),
    );
    let arr_from = fn_ty(
        store,
        vec![param("iterable", unknown), opt_param("mapFn", unknown)],
        any_arr,
    );
    let arr_of = fn_rest(store, vec![], unknown, any_arr);
    let arr_ctor = make_ctor_obj(
        store,
        "Array",
        vec![
            prop("isArray", unknown_to_bool),
            prop("from", arr_from),
            prop("of", arr_of),
        ],
        FnSig::simple(vec![], Some(unknown), any_arr),
    );
    let prom_res = fn_ty(store, vec![opt_param("value", unknown)], promise_unknown);
    let prom_all = fn_ty(store, vec![param("values", unknown)], promise_any_arr);
    let prom_race = fn_ty(store, vec![param("values", unknown)], promise_any);
    let prom_ctor = make_ctor_obj(
        store,
        "Promise",
        vec![
            prop("resolve", prom_res),
            prop("reject", prom_res),
            prop("all", prom_all),
            prop("allSettled", prom_all),
            prop("race", prom_race),
            prop("any", prom_race),
        ],
        FnSig::simple(vec![param("executor", unknown)], None, promise_unknown),
    );
    let parse_int = fn_ty(store, vec![param("s", str_), opt_param("radix", num)], num);
    let parse_float = fn_ty(store, vec![param("s", str_)], num);
    let nan_ty = store.refined_number(NumDomain::explicit_nan());
    let inf_ty = store.refined_number(NumDomain::pos_inf());
    let num_ctor = make_ctor_obj(
        store,
        "Number",
        vec![
            prop("isNaN", unknown_to_bool),
            prop("isFinite", unknown_to_bool),
            prop("isInteger", unknown_to_bool),
            prop("parseInt", parse_int),
            prop("parseFloat", parse_float),
            prop("NaN", nan_ty),
            prop("POSITIVE_INFINITY", inf_ty),
        ],
        FnSig::simple(vec![opt_param("value", unknown)], None, num),
    );
    let from_char = fn_rest(store, vec![], num, str_);
    let str_ctor = make_ctor_obj(
        store,
        "String",
        vec![
            prop("fromCharCode", from_char),
            prop("fromCodePoint", from_char),
        ],
        FnSig::simple(vec![opt_param("value", unknown)], None, str_),
    );

    let map_any = store.intern(Ty::Map(any, any));
    let set_any = store.intern(Ty::Set(any));
    let arr_unknown = store.array(unknown);
    let bool_ctor = fn_ctor_obj(
        store,
        "Boolean",
        vec![opt_param("v", unknown)],
        None,
        bool_,
        vec![],
    );
    let sym_ctor = fn_ctor_obj(
        store,
        "Symbol",
        vec![opt_param("desc", str_)],
        None,
        TypeStore::SYMBOL,
        vec![],
    );
    let bi_ctor = fn_ctor_obj(
        store,
        "BigInt",
        vec![param("v", unknown)],
        None,
        TypeStore::BIGINT,
        vec![],
    );
    let map_ctor = fn_ctor_obj(
        store,
        "Map",
        vec![opt_param("entries", unknown)],
        None,
        map_any,
        vec![],
    );
    let set_ctor = fn_ctor_obj(
        store,
        "Set",
        vec![opt_param("values", unknown)],
        None,
        set_any,
        vec![],
    );
    let re_ty = ensure_stdlib_nominal(store, "RegExp");
    let re_ctor = fn_ctor_obj(
        store,
        "RegExp",
        vec![param("pattern", unknown), opt_param("flags", str_)],
        None,
        re_ty,
        vec![syn_err],
    );
    let url_ctor = fn_ctor_obj(
        store,
        "URL",
        vec![param("url", str_), opt_param("base", str_)],
        None,
        dom.url_ty,
        vec![type_err],
    );
    let res_ctor = fn_ctor_obj(
        store,
        "Response",
        vec![opt_param("body", unknown), opt_param("init", unknown)],
        None,
        dom.response_ty,
        vec![],
    );
    let req_ctor = fn_ctor_obj(
        store,
        "Request",
        vec![param("input", unknown), opt_param("init", unknown)],
        None,
        dom.request_ty,
        vec![],
    );

    add_ctor(&mut globals, &mut ctor_instances, "Object", obj_ctor, any);
    add_ctor(
        &mut globals,
        &mut ctor_instances,
        "Array",
        arr_ctor,
        arr_unknown,
    );
    add_ctor(
        &mut globals,
        &mut ctor_instances,
        "Promise",
        prom_ctor,
        promise_unknown,
    );
    add_ctor(&mut globals, &mut ctor_instances, "Number", num_ctor, num);
    add_ctor(&mut globals, &mut ctor_instances, "String", str_ctor, str_);
    add_ctor(
        &mut globals,
        &mut ctor_instances,
        "Boolean",
        bool_ctor,
        bool_,
    );
    add_ctor(
        &mut globals,
        &mut ctor_instances,
        "Symbol",
        sym_ctor,
        TypeStore::SYMBOL,
    );
    add_ctor(
        &mut globals,
        &mut ctor_instances,
        "BigInt",
        bi_ctor,
        TypeStore::BIGINT,
    );
    add_ctor(&mut globals, &mut ctor_instances, "Map", map_ctor, map_any);
    add_ctor(&mut globals, &mut ctor_instances, "Set", set_ctor, set_any);
    add_ctor(&mut globals, &mut ctor_instances, "RegExp", re_ctor, re_ty);
    add_ctor(
        &mut globals,
        &mut ctor_instances,
        "URL",
        url_ctor,
        dom.url_ty,
    );
    add_ctor(
        &mut globals,
        &mut ctor_instances,
        "Response",
        res_ctor,
        dom.response_ty,
    );
    add_ctor(
        &mut globals,
        &mut ctor_instances,
        "Request",
        req_ctor,
        dom.request_ty,
    );

    let timer_fn = fn_rest(
        store,
        vec![param("handler", unknown), opt_param("timeout", num)],
        unknown,
        num,
    );
    let clear_timer = fn_ty(store, vec![opt_param("id", num)], void);
    let queue_mt = fn_ty(store, vec![param("cb", void_fn_0)], void);
    let uri_fn = fn_ty_throws(store, vec![param("s", str_)], str_, vec![uri_err]);
    let b64_fn = fn_ty_throws(store, vec![param("s", str_)], str_, vec![inv_char_err]);
    let clone_fn = fn_ty_throws(
        store,
        vec![param("value", unknown)],
        any,
        vec![data_clone_err],
    );

    for (k, v) in [
        ("console", dom.console_ty),
        ("Math", dom.math_ty),
        ("JSON", dom.json_ty),
        ("fetch", dom.fetch_ty),
        ("setTimeout", timer_fn),
        ("clearTimeout", clear_timer),
        ("setInterval", timer_fn),
        ("clearInterval", clear_timer),
        ("queueMicrotask", queue_mt),
        ("parseInt", parse_int),
        ("parseFloat", parse_float),
        ("isNaN", unknown_to_bool),
        ("isFinite", unknown_to_bool),
        ("encodeURI", uri_fn),
        ("decodeURI", uri_fn),
        ("encodeURIComponent", uri_fn),
        ("decodeURIComponent", uri_fn),
        ("structuredClone", clone_fn),
        ("atob", b64_fn),
        ("btoa", b64_fn),
        ("undefined", undef),
        ("NaN", nan_ty),
        ("Infinity", inf_ty),
        ("arguments", any_arr),
    ] {
        globals.insert(k.into(), v);
    }

    if matches!(env, EnvKind::Browser | EnvKind::Universal) {
        let img_ty = ensure_stdlib_nominal(store, "HTMLImageElement");
        let img_ctor = fn_ctor_obj(
            store,
            "Image",
            vec![opt_param("width", num), opt_param("height", num)],
            None,
            img_ty,
            vec![],
        );
        add_ctor(&mut globals, &mut ctor_instances, "Image", img_ctor, img_ty);
        let fr_ty = ensure_stdlib_nominal(store, "FileReader");
        let fr_ctor = fn_ctor_obj(store, "FileReader", vec![], None, fr_ty, vec![]);
        add_ctor(
            &mut globals,
            &mut ctor_instances,
            "FileReader",
            fr_ctor,
            fr_ty,
        );
        for (k, v) in [
            ("window", dom.window_ty),
            ("self", dom.window_ty),
            ("document", dom.document_ty),
            ("location", dom.location_ty),
            ("localStorage", dom.storage_ty),
            ("sessionStorage", dom.storage_ty),
            ("navigator", dom.navigator_ty),
            ("history", dom.history_ty),
            ("customElements", dom.custom_elements_ty),
            ("innerWidth", num),
            ("innerHeight", num),
        ] {
            globals.insert(k.into(), v);
        }
    }

    if matches!(env, EnvKind::NodeCjs | EnvKind::Universal) {
        let env_obj = store.object_full(vec![], Some(str_or_undef), None);
        let proc_exit = fn_ty(store, vec![opt_param("code", num)], TypeStore::NEVER);
        let process_ty = store.object(vec![
            prop("env", env_obj),
            prop("argv", str_arr),
            prop("platform", str_),
            prop("version", str_),
            prop("pid", num),
            prop("cwd", str_fn_0),
            prop("exit", proc_exit),
        ]);
        let buf_from = fn_ty(
            store,
            vec![param("data", unknown), opt_param("encoding", str_)],
            any,
        );
        let buf_alloc = fn_ty(store, vec![param("size", num)], any);
        let buffer_ctor = store.object(vec![
            prop("from", buf_from),
            prop("alloc", buf_alloc),
            prop("isBuffer", unknown_to_bool),
        ]);
        let module_ty = store.object(vec![
            prop("exports", any),
            prop("id", str_),
            prop("filename", str_),
            prop("loaded", bool_),
        ]);
        let require_fn = fn_ty(store, vec![param("id", str_)], any);
        for (k, v) in [
            ("require", require_fn),
            ("module", module_ty),
            ("exports", any),
            ("__dirname", str_),
            ("__filename", str_),
            ("process", process_ty),
            ("Buffer", buffer_ctor),
            ("global", any),
        ] {
            globals.insert(k.into(), v);
        }
    }

    globals.insert(
        "globalThis".into(),
        match env {
            EnvKind::Browser => dom.window_ty,
            EnvKind::NodeCjs | EnvKind::Universal => any,
        },
    );

    let keys: Vec<Box<str>> = globals.keys().cloned().collect();
    for k in keys {
        if let Some(&ty) = globals.get(&k) {
            let updated = apply_global_effects(store, &k, ty);
            if updated != ty {
                globals.insert(k, updated);
            }
        }
    }

    Builtins {
        globals,
        ctor_instances,
    }
}

pub(crate) fn lookup_member_on_type(
    store: &mut TypeStore,
    ty: TypeId,
    prop_name: &str,
) -> Option<TypeId> {
    let cloned = store.get(ty).clone();
    match cloned {
        Ty::Any | Ty::Dynamic(_) | Ty::Error => Some(ty),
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
        Ty::Array(elem) => lookup_array_member(store, elem, prop_name)
            .or_else(|| materialize_stdlib_member(store, "Array", prop_name)),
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
            if let Some(p) = obj.properties.iter().find(|p| &*p.name == prop_name) {
                return Some(p.ty);
            }
            if let Some(idx_ty) = obj.index_signature {
                return Some(idx_ty);
            }
            if let Some(nom) = obj.nominal
                && let Some(canon_ty) = store.nominal_instance_ty(nom)
                && let Ty::Object(canon_obj) = store.get(canon_ty)
                && let Some(p) = canon_obj.properties.iter().find(|p| &*p.name == prop_name)
            {
                return Some(p.ty);
            }
            if let Some(mut parent) = store_parent(store, obj.nominal) {
                let mut steps = 0usize;
                while let Some(pid) = parent {
                    if let Some(pty) = store.nominal_instance_ty(pid)
                        && let Ty::Object(pobj) = store.get(pty)
                        && let Some(p) = pobj.properties.iter().find(|p| &*p.name == prop_name)
                    {
                        return Some(p.ty);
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
                if let Some(mty) = materialize_stdlib_member(store, &nom_name, prop_name) {
                    return Some(apply_member_effects(store, &nom_name, prop_name, mty));
                }
            }
            lookup_object_proto_member(store, prop_name)
        }
        Ty::Function(_) | Ty::Overloaded(_) => match prop_name {
            "length" => Some(store.refined_number(NumDomain::non_negative_int())),
            "name" => Some(TypeStore::STRING),
            "prototype" => Some(store.open_object(Vec::new(), None, None)),
            "call" | "apply" | "bind" => Some(fn_rest(
                store,
                vec![opt_param("thisArg", TypeStore::UNKNOWN)],
                TypeStore::UNKNOWN,
                TypeStore::ANY,
            )),
            _ => None,
        },
        _ => None,
    }
}

pub(super) fn store_parent(store: &TypeStore, nom: Option<NominalId>) -> Option<Option<NominalId>> {
    nom.map(|id| store.nominal_parent(id))
}

pub fn builtin_globals(store: &mut TypeStore, env: EnvKind) -> Vec<(Box<str>, TypeId)> {
    let builtins = populate_builtins(store, env);
    let mut map = builtins.globals;
    let include_dom = !matches!(env, EnvKind::NodeCjs);
    let extra_names: Vec<Box<str>> = lyze_stdlib::StdlibRegistry::global()
        .global_names(include_dom)
        .filter(|name| !map.contains_key(*name))
        .map(Box::from)
        .collect();
    for name in extra_names {
        let ty =
            materialize_stdlib_global(store, &name, env).map_or(TypeStore::UNKNOWN, |(t, _)| t);
        map.insert(name, ty);
    }
    let mut entries: Vec<(Box<str>, TypeId)> = map.into_iter().collect();
    entries.sort_by(|a, b| a.0.cmp(&b.0));
    entries
}
