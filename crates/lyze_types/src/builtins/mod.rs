mod dom;
pub(crate) mod exceptions;
pub(crate) mod iterator;
mod list;
mod lookup;
mod primitives;

use std::collections::HashMap;

use crate::domain::NumDomain;
use crate::stdlib_bridge::{ensure_stdlib_nominal, materialize_stdlib_global};
use crate::stdlib_node::build_buffer_instance_ty;
use crate::ty::{FnSig, NominalId, ParamTy, PropTy, Ty, TypeId, TypeStore};

pub(crate) use self::dom::abort_signal_with_reason;
use self::dom::{build_dom_overlay, make_error_hierarchy};
use self::exceptions::apply_global_effects;
pub use self::list::list_properties;
pub use self::lookup::lookup_member_on_type;

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum EnvKind {
    Browser,
    NodeCjs,
    IsomorphicEsm,
    Universal,
}

impl EnvKind {
    pub fn include_dom(self) -> bool {
        !matches!(self, EnvKind::NodeCjs)
    }

    pub fn include_node(self) -> bool {
        matches!(
            self,
            EnvKind::NodeCjs | EnvKind::IsomorphicEsm | EnvKind::Universal
        )
    }

    pub fn include_node_cjs(self) -> bool {
        matches!(self, EnvKind::NodeCjs | EnvKind::Universal)
    }
}

#[derive(Clone)]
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
    store.function(FnSig::simple(params, None, ret))
}

pub(super) fn fn_ty_throws(
    store: &mut TypeStore,
    params: Vec<ParamTy>,
    ret: TypeId,
    throws: Vec<TypeId>,
) -> TypeId {
    let mut sig = FnSig::simple(params, None, ret);
    sig.throws = throws;
    store.function(sig)
}

pub(super) fn fn_ty_rejects(
    store: &mut TypeStore,
    params: Vec<ParamTy>,
    ret: TypeId,
    rejects: Vec<TypeId>,
) -> TypeId {
    let mut sig = FnSig::simple(params, None, ret);
    sig.rejects = rejects;
    store.function(sig)
}

pub(super) fn fn_rest(
    store: &mut TypeStore,
    params: Vec<ParamTy>,
    rest: TypeId,
    ret: TypeId,
) -> TypeId {
    store.function(FnSig::simple(params, Some(rest), ret))
}

pub(super) fn make_ctor_obj(
    store: &mut TypeStore,
    name: &str,
    props: Vec<PropTy>,
    ctor_sig: FnSig,
) -> TypeId {
    let ctor_name = format!("{name}Constructor");
    let nom = store
        .stdlib_nominal_by_name(&ctor_name)
        .unwrap_or_else(|| store.new_stdlib_nominal(ctor_name, None));
    let ty = store.callable(crate::ty::CallableTy {
        call_sigs: Vec::new(),
        ctor_sigs: vec![ctor_sig],
        is_abstract_ctor: false,
        static_props: props,
        prototype_ty: None,
        nominal: Some(nom),
        open: false,
    });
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
    let (num, str_, bool_, undef, void, unknown) = (
        TypeStore::NUMBER,
        TypeStore::STRING,
        TypeStore::BOOLEAN,
        TypeStore::UNDEFINED,
        TypeStore::VOID,
        TypeStore::UNKNOWN,
    );
    let dyn_open = TypeStore::DYNAMIC_OPEN_PROP;
    let dyn_unres = TypeStore::DYNAMIC_UNRESOLVED;
    let str_or_undef = store.union([str_, undef]);
    let str_arr = store.array(str_);
    let unknown_arr = store.array(unknown);
    let unknown_to_bool = fn_ty(store, vec![param("v", unknown)], bool_);
    let unknown_to_open = fn_ty(store, vec![param("v", unknown)], dyn_open);
    let str_fn_0 = fn_ty(store, vec![], str_);
    let void_fn_0 = fn_ty(store, vec![], void);
    let promise_unknown = store.promise(unknown);
    let promise_unknown_arr = store.promise(unknown_arr);

    let errs = make_error_hierarchy(store, &mut globals, &mut ctor_instances);
    let (type_err, syn_err, uri_err) = (errs["TypeError"], errs["SyntaxError"], errs["URIError"]);
    let (inv_char_err, data_clone_err) = (errs["InvalidCharacterError"], errs["DataCloneError"]);
    let dom = build_dom_overlay(store, &errs, &mut globals, &mut ctor_instances);

    let obj_keys = fn_ty(store, vec![param("o", unknown)], str_arr);
    let obj_arr = fn_ty(store, vec![param("o", unknown)], unknown_arr);
    let obj_assign = fn_rest(store, vec![param("target", unknown)], unknown, dyn_open);
    let prop_key = store.union([str_, num, TypeStore::SYMBOL]);
    let obj_has_own = fn_ty(
        store,
        vec![param("o", unknown), param("key", prop_key)],
        bool_,
    );
    let obj_is = fn_ty(store, vec![param("a", unknown), param("b", unknown)], bool_);
    let obj_ctor = make_ctor_obj(
        store,
        "Object",
        vec![
            prop("keys", obj_keys),
            prop("values", obj_arr),
            prop("entries", obj_arr),
            prop("assign", obj_assign),
            prop("freeze", unknown_to_open),
            prop("create", unknown_to_open),
            prop("hasOwn", obj_has_own),
            prop("fromEntries", unknown_to_open),
            prop("is", obj_is),
        ],
        FnSig::simple(vec![opt_param("value", unknown)], None, dyn_open),
    );
    let arr_from = fn_ty(
        store,
        vec![param("iterable", unknown), opt_param("mapFn", unknown)],
        unknown_arr,
    );
    let arr_of = fn_rest(store, vec![], unknown, unknown_arr);
    let dyn_unres_arr = store.array(dyn_unres);
    let dyn_param_arr = store.array(TypeStore::DYNAMIC_PARAM);
    let arr_ctor = make_ctor_obj(
        store,
        "Array",
        vec![
            prop("isArray", unknown_to_bool),
            prop("from", arr_from),
            prop("of", arr_of),
        ],
        FnSig::simple(vec![], Some(unknown), dyn_unres_arr),
    );
    let promise_never = store.promise(TypeStore::NEVER);
    let prom_res = fn_ty(store, vec![opt_param("value", unknown)], promise_unknown);
    let prom_rej = fn_ty(store, vec![opt_param("reason", unknown)], promise_never);
    let prom_all = fn_ty(store, vec![param("values", unknown)], promise_unknown_arr);
    let prom_race = fn_ty(store, vec![param("values", unknown)], promise_unknown);
    let prom_ctor = make_ctor_obj(
        store,
        "Promise",
        vec![
            prop("resolve", prom_res),
            prop("reject", prom_rej),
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

    let map_any = store.intern(Ty::Map(dyn_unres, dyn_unres));
    let set_any = store.intern(Ty::Set(dyn_unres));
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
    let t1 = store.intern(Ty::TypeParam(0));
    let t2 = store.intern(Ty::TypeParam(1));
    let pair_t1_t2 = store.intern(Ty::Tuple(vec![t1, t2]));
    let map_iter = store.make_iterable(pair_t1_t2);
    let map_entries = store.union([map_iter, TypeStore::NULL]);
    let map_ret = store.intern(Ty::Map(t1, t2));
    let mut map_ctor_sig = FnSig::simple(vec![opt_param("entries", map_entries)], None, map_ret);
    map_ctor_sig.tp_base = 0;
    map_ctor_sig.tp_count = 2;
    let map_ctor = make_ctor_obj(store, "Map", vec![], map_ctor_sig);
    let set_iter = store.make_iterable(t1);
    let set_values = store.union([set_iter, TypeStore::NULL]);
    let set_ret = store.intern(Ty::Set(t1));
    let mut set_ctor_sig = FnSig::simple(vec![opt_param("values", set_values)], None, set_ret);
    set_ctor_sig.tp_base = 0;
    set_ctor_sig.tp_count = 1;
    let set_ctor = make_ctor_obj(store, "Set", vec![], set_ctor_sig);
    let re_ty = ensure_stdlib_nominal(store, "RegExp");
    let re_ctor = fn_ctor_obj(
        store,
        "RegExp",
        vec![param("pattern", unknown), opt_param("flags", str_)],
        None,
        re_ty,
        vec![syn_err],
    );
    let url_ctor = materialize_stdlib_global(store, "URL", env)
        .map(|(t, _)| t)
        .unwrap_or_else(|| {
            fn_ctor_obj(
                store,
                "URL",
                vec![param("url", str_), opt_param("base", str_)],
                None,
                dom.url_ty,
                vec![type_err],
            )
        });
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

    add_ctor(
        &mut globals,
        &mut ctor_instances,
        "Object",
        obj_ctor,
        dyn_open,
    );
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
    let num_nullish = store.union([num, TypeStore::NULL, undef]);
    let clear_timer = fn_ty(store, vec![opt_param("id", num_nullish)], void);
    let queue_mt = fn_ty(store, vec![param("cb", void_fn_0)], void);
    let uri_fn = fn_ty_throws(store, vec![param("s", str_)], str_, vec![uri_err]);
    let b64_fn = fn_ty_throws(store, vec![param("s", str_)], str_, vec![inv_char_err]);
    let t_clone = store.intern(Ty::TypeParam(0));
    let transfer_arr = store.array(unknown);
    let clone_opts = store.object(vec![opt_prop("transfer", transfer_arr)]);
    let mut clone_sig = FnSig::simple(
        vec![param("value", t_clone), opt_param("options", clone_opts)],
        None,
        t_clone,
    );
    clone_sig.throws = vec![data_clone_err];
    clone_sig.tp_base = 0;
    clone_sig.tp_count = 1;
    let clone_fn = store.function(clone_sig);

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
        ("arguments", dyn_param_arr),
    ] {
        globals.insert(k.into(), v);
    }

    if env.include_dom() {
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

    if env.include_node() {
        let env_obj = store.object_full(vec![], Some(str_or_undef), None);
        let versions_obj = store.object_full(vec![], Some(str_), None);
        let proc_exit = fn_ty(store, vec![opt_param("code", num)], TypeStore::NEVER);
        let next_tick = fn_rest(store, vec![param("callback", unknown)], unknown, void);
        let num_pair = store.intern(Ty::Tuple(vec![num, num]));
        let hrtime_sig = FnSig::simple(vec![opt_param("time", num_pair)], None, num_pair);
        let hrtime_bigint = fn_ty(store, vec![], TypeStore::BIGINT);
        let hrtime_fn = store.callable(crate::ty::CallableTy {
            call_sigs: vec![hrtime_sig],
            ctor_sigs: Vec::new(),
            is_abstract_ctor: false,
            static_props: vec![prop("bigint", hrtime_bigint)],
            prototype_ty: None,
            nominal: None,
            open: false,
        });
        let ev_on = fn_ty(
            store,
            vec![param("event", str_), param("listener", unknown)],
            dyn_open,
        );
        let ev_emit = fn_rest(store, vec![param("event", str_)], unknown, bool_);
        let process_ty = store.object(vec![
            prop("env", env_obj),
            prop("argv", str_arr),
            prop("execArgv", str_arr),
            prop("execPath", str_),
            prop("platform", str_),
            prop("arch", str_),
            prop("version", str_),
            prop("versions", versions_obj),
            prop("pid", num),
            prop("ppid", num),
            prop("title", str_),
            prop("cwd", str_fn_0),
            prop("exit", proc_exit),
            prop("stdin", dyn_unres),
            prop("stdout", dyn_unres),
            prop("stderr", dyn_unres),
            prop("nextTick", next_tick),
            prop("hrtime", hrtime_fn),
            prop("on", ev_on),
            prop("once", ev_on),
            prop("off", ev_on),
            prop("addListener", ev_on),
            prop("removeListener", ev_on),
            prop("emit", ev_emit),
        ]);
        let uint8_ty = ensure_stdlib_nominal(store, "Uint8Array");
        let uint8_arr = store.array(uint8_ty);
        let buf_instance = build_buffer_instance_ty(store);
        let buf_from = fn_ty(
            store,
            vec![param("data", unknown), opt_param("encoding", str_)],
            buf_instance,
        );
        let buf_alloc = fn_ty(
            store,
            vec![
                param("size", num),
                opt_param("fill", unknown),
                opt_param("encoding", str_),
            ],
            buf_instance,
        );
        let buf_alloc_unsafe = fn_ty(store, vec![param("size", num)], buf_instance);
        let buf_concat = fn_ty(
            store,
            vec![param("list", uint8_arr), opt_param("totalLength", num)],
            buf_instance,
        );
        let buf_byte_len = fn_ty(
            store,
            vec![param("string", unknown), opt_param("encoding", str_)],
            num,
        );
        let buf_is_encoding = fn_ty(store, vec![param("encoding", str_)], bool_);
        let buf_compare = fn_ty(
            store,
            vec![param("buf1", uint8_ty), param("buf2", uint8_ty)],
            num,
        );
        let buffer_ctor = store.object(vec![
            prop("from", buf_from),
            prop("alloc", buf_alloc),
            prop("allocUnsafe", buf_alloc_unsafe),
            prop("allocUnsafeSlow", buf_alloc_unsafe),
            prop("concat", buf_concat),
            prop("byteLength", buf_byte_len),
            prop("isEncoding", buf_is_encoding),
            prop("compare", buf_compare),
            prop("isBuffer", unknown_to_bool),
        ]);
        let module_ty = store.object(vec![
            prop("exports", dyn_open),
            prop("id", str_),
            prop("filename", str_),
            prop("loaded", bool_),
        ]);
        let require_fn = fn_ty(store, vec![param("id", str_)], dyn_unres);
        for (k, v) in [
            ("process", process_ty),
            ("Buffer", buffer_ctor),
            ("global", dyn_open),
        ] {
            globals.insert(k.into(), v);
        }
        if env.include_node_cjs() {
            for (k, v) in [
                ("require", require_fn),
                ("module", module_ty),
                ("exports", dyn_open),
                ("__dirname", str_),
                ("__filename", str_),
            ] {
                globals.insert(k.into(), v);
            }
        }
    }

    globals.insert(
        "globalThis".into(),
        match env {
            EnvKind::Browser => dom.window_ty,
            EnvKind::NodeCjs | EnvKind::IsomorphicEsm | EnvKind::Universal => dyn_open,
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

pub(super) fn store_parent(store: &TypeStore, nom: Option<NominalId>) -> Option<Option<NominalId>> {
    nom.map(|id| store.nominal_parent(id))
}

pub fn builtin_globals(store: &mut TypeStore, env: EnvKind) -> Vec<(Box<str>, TypeId)> {
    let builtins = populate_builtins(store, env);
    let mut map = builtins.globals;
    let extra_names: Vec<Box<str>> = lyze_stdlib::StdlibRegistry::global()
        .global_names_for_packs(
            env.include_dom(),
            env.include_node(),
            env.include_node_cjs(),
        )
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
