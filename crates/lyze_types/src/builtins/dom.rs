use std::collections::HashMap;

use crate::domain::NumDomain;
use crate::stdlib_bridge::{ensure_stdlib_nominal, tag_name_element_type};
use crate::ty::{FnSig, NominalId, PropTy, Ty, TypeId, TypeStore};

use super::{
    add_ctor, fn_ctor_obj, fn_ty, fn_ty_rejects, fn_ty_throws, make_ctor_obj, opt_param, opt_prop,
    param, prop,
};

pub(super) fn overlay_nominal_props(
    store: &mut TypeStore,
    name: &str,
    props: Vec<PropTy>,
) -> TypeId {
    let base = ensure_stdlib_nominal(store, name);
    let nom = store.stdlib_nominal_by_name(name);
    let (mut existing, string_index) = match store.get(base).clone() {
        Ty::Object(obj) => (obj.properties, obj.string_index),
        _ => (Vec::new(), None),
    };
    for p in props {
        if let Some(slot) = existing.iter_mut().find(|e| e.name == p.name) {
            *slot = p;
        } else {
            existing.push(p);
        }
    }
    let ty = store.object_full(existing, string_index, nom);
    if let Some(nom) = nom {
        store.set_nominal_instance_ty(nom, ty);
    }
    ty
}

pub(crate) fn abort_signal_with_reason(store: &mut TypeStore, reason: TypeId) -> TypeId {
    let base_ty = ensure_stdlib_nominal(store, "AbortSignal");
    let reason_ty = store.union([reason, TypeStore::UNDEFINED]);
    let Ty::Object(obj) = store.get(base_ty).clone() else {
        return base_ty;
    };
    let mut props = obj.properties;
    if let Some(p) = props.iter_mut().find(|p| p.name.as_ref() == "reason") {
        p.ty = reason_ty;
    } else {
        props.push(prop("reason", reason_ty));
    }
    store.object_full(props, obj.string_index, obj.nominal)
}

pub(super) fn make_error_hierarchy(
    store: &mut TypeStore,
    globals: &mut HashMap<Box<str>, TypeId>,
    ctor_instances: &mut HashMap<Box<str>, TypeId>,
) -> HashMap<&'static str, TypeId> {
    let str_ = TypeStore::STRING;
    let num = TypeStore::NUMBER;
    let mut out = HashMap::new();
    let make_err = |s: &mut TypeStore, nom: NominalId, name_ty: TypeId, is_dom: bool| {
        let mut ps = vec![prop("name", name_ty), prop("message", str_)];
        if is_dom {
            ps.push(prop("code", num));
        }
        ps.push(opt_prop("stack", str_));
        ps.push(opt_prop("cause", TypeStore::UNKNOWN));
        let ty = s.object_full(ps, None, Some(nom));
        s.set_nominal_instance_ty(nom, ty);
        ty
    };
    let nom_error = store.new_stdlib_nominal("Error", None);
    let error_ty = make_err(store, nom_error, str_, false);
    let capture_stack_trace = fn_ty(
        store,
        vec![
            param("targetObject", TypeStore::UNKNOWN),
            opt_param("constructorOpt", TypeStore::UNKNOWN),
        ],
        TypeStore::VOID,
    );
    let err_ctor = make_ctor_obj(
        store,
        "Error",
        vec![prop("captureStackTrace", capture_stack_trace)],
        FnSig::simple(vec![opt_param("message", str_)], None, error_ty),
    );
    add_ctor(globals, ctor_instances, "Error", err_ctor, error_ty);
    for name in [
        "TypeError",
        "RangeError",
        "ReferenceError",
        "SyntaxError",
        "URIError",
        "EvalError",
        "AggregateError",
    ] {
        let nom = store.new_stdlib_nominal(name, Some(nom_error));
        let lit = store.string_lit(name);
        let ty = make_err(store, nom, lit, false);
        let ctor = fn_ctor_obj(
            store,
            name,
            vec![opt_param("message", str_)],
            None,
            ty,
            vec![],
        );
        add_ctor(globals, ctor_instances, name, ctor, ty);
        out.insert(name, ty);
    }
    let nom_suppressed = store.new_stdlib_nominal("SuppressedError", Some(nom_error));
    let sup_lit = store.string_lit("SuppressedError");
    let sup_ty = store.object_full(
        vec![
            prop("name", sup_lit),
            prop("message", str_),
            opt_prop("stack", str_),
            opt_prop("cause", TypeStore::UNKNOWN),
            prop("error", TypeStore::UNKNOWN),
            prop("suppressed", TypeStore::UNKNOWN),
        ],
        None,
        Some(nom_suppressed),
    );
    store.set_nominal_instance_ty(nom_suppressed, sup_ty);
    let sup_ctor = fn_ctor_obj(
        store,
        "SuppressedError",
        vec![
            param("error", TypeStore::UNKNOWN),
            param("suppressed", TypeStore::UNKNOWN),
            opt_param("message", str_),
        ],
        None,
        sup_ty,
        vec![],
    );
    add_ctor(globals, ctor_instances, "SuppressedError", sup_ctor, sup_ty);
    out.insert("SuppressedError", sup_ty);
    let nom_dom = store.new_stdlib_nominal("DOMException", Some(nom_error));
    let dom_ty = make_err(store, nom_dom, str_, true);
    let dom_ctor = fn_ctor_obj(
        store,
        "DOMException",
        vec![opt_param("message", str_), opt_param("name", str_)],
        None,
        dom_ty,
        vec![],
    );
    add_ctor(globals, ctor_instances, "DOMException", dom_ctor, dom_ty);
    for name in [
        "AbortError",
        "NotAllowedError",
        "TimeoutError",
        "InvalidCharacterError",
        "DataCloneError",
        "QuotaExceededError",
        "SecurityError",
        "NetworkError",
        "InvalidStateError",
        "NotFoundError",
        "NotSupportedError",
        "IndexSizeError",
        "HierarchyRequestError",
        "NoModificationAllowedError",
        "InvalidAccessError",
        "TransactionInactiveError",
        "DataError",
        "OperationError",
        "NotReadableError",
        "UnknownError",
        "InvalidModificationError",
        "EncodingError",
        "ReadOnlyError",
        "ConstraintError",
        "VersionError",
        "NamespaceError",
        "WrongDocumentError",
        "InUseAttributeError",
        "InvalidNodeTypeError",
        "TypeMismatchError",
        "URLMismatchError",
    ] {
        let nom = store.new_stdlib_nominal(name, Some(nom_dom));
        let lit = store.string_lit(name);
        let ty = make_err(store, nom, lit, true);
        out.insert(name, ty);
    }
    out
}

fn build_add_event_listener(store: &mut TypeStore) -> TypeId {
    let str_ = TypeStore::STRING;
    let void = TypeStore::VOID;
    let unknown = TypeStore::UNKNOWN;
    let event_ty = ensure_stdlib_nominal(store, "Event");
    let mouse_ty = ensure_stdlib_nominal(store, "MouseEvent");
    let key_ty = ensure_stdlib_nominal(store, "KeyboardEvent");
    let input_ty = ensure_stdlib_nominal(store, "InputEvent");
    let submit_ty = ensure_stdlib_nominal(store, "SubmitEvent");
    let mut sigs = Vec::new();
    for (names, ev_ty) in [
        (&["click", "mousedown", "mousemove"][..], mouse_ty),
        (&["keydown", "keyup"][..], key_ty),
        (&["input"][..], input_ty),
        (&["submit"][..], submit_ty),
    ] {
        let cb = fn_ty(store, vec![param("event", ev_ty)], void);
        for &ev_name in names {
            let lit = store.string_lit(ev_name);
            sigs.push(FnSig::simple(
                vec![
                    param("type", lit),
                    param("listener", cb),
                    opt_param("options", unknown),
                ],
                None,
                void,
            ));
        }
    }
    let fallback_cb = fn_ty(store, vec![param("event", event_ty)], void);
    sigs.push(FnSig::simple(
        vec![
            param("type", str_),
            param("listener", fallback_cb),
            opt_param("options", unknown),
        ],
        None,
        void,
    ));
    store.overloaded(sigs)
}

pub(super) struct DomOverlay {
    pub document_ty: TypeId,
    pub window_ty: TypeId,
    pub location_ty: TypeId,
    pub storage_ty: TypeId,
    pub navigator_ty: TypeId,
    pub history_ty: TypeId,
    pub console_ty: TypeId,
    pub custom_elements_ty: TypeId,
    pub math_ty: TypeId,
    pub json_ty: TypeId,
    pub fetch_ty: TypeId,
    pub response_ty: TypeId,
    pub request_ty: TypeId,
    pub url_ty: TypeId,
}

pub(super) fn build_dom_overlay(
    store: &mut TypeStore,
    errs: &HashMap<&'static str, TypeId>,
    globals: &mut HashMap<Box<str>, TypeId>,
    ctor_instances: &mut HashMap<Box<str>, TypeId>,
) -> DomOverlay {
    let (num, str_, null, void, unknown) = (
        TypeStore::NUMBER,
        TypeStore::STRING,
        TypeStore::NULL,
        TypeStore::VOID,
        TypeStore::UNKNOWN,
    );
    let promise_str = store.promise(str_);
    let promise_unknown = store.promise(unknown);
    let non_neg_int = store.refined_number(NumDomain::non_negative_int());
    let num_or_str = store.union([num, str_, null, TypeStore::UNDEFINED]);
    let (type_err, syn_err) = (errs["TypeError"], errs["SyntaxError"]);
    let (abort_err, not_allowed_err, timeout_err) = (
        errs["AbortError"],
        errs["NotAllowedError"],
        errs["TimeoutError"],
    );
    let quota_err = errs["QuotaExceededError"];

    let add_ev = build_add_event_listener(store);
    let _ = overlay_nominal_props(
        store,
        "EventTarget",
        vec![
            prop("addEventListener", add_ev),
            prop("removeEventListener", add_ev),
        ],
    );
    let style_ty = {
        let base = ensure_stdlib_nominal(store, "CSSStyleDeclaration");
        let nom = store.stdlib_nominal_by_name("CSSStyleDeclaration");
        let ty = store.object_full(Vec::new(), Some(str_), nom);
        if let Some(nom) = nom {
            store.set_nominal_instance_ty(nom, ty);
        } else {
            let _ = base;
        }
        ty
    };
    let dataset_ty = {
        let base = ensure_stdlib_nominal(store, "DOMStringMap");
        let nom = store.stdlib_nominal_by_name("DOMStringMap");
        let str_or_undef = store.union([str_, TypeStore::UNDEFINED]);
        let ty = store.object_full(Vec::new(), Some(str_or_undef), nom);
        if let Some(nom) = nom {
            store.set_nominal_instance_ty(nom, ty);
        } else {
            let _ = base;
        }
        ty
    };
    let _ = ensure_stdlib_nominal(store, "Element");
    let html_element_ty = overlay_nominal_props(
        store,
        "HTMLElement",
        vec![prop("style", style_ty), prop("dataset", dataset_ty)],
    );
    let html_elem_or_null = store.union([html_element_ty, null]);
    let non_neg_int_dom = store.refined_number(NumDomain::non_negative_int());
    let node_list_ty = {
        let cb = fn_ty(
            store,
            vec![
                param("value", html_element_ty),
                opt_param("key", num),
                opt_param("parent", unknown),
            ],
            void,
        );
        let item_fn = fn_ty(store, vec![param("index", num)], html_elem_or_null);
        let for_each_fn = fn_ty(
            store,
            vec![param("callbackfn", cb), opt_param("thisArg", unknown)],
            void,
        );
        let pair = store.intern(Ty::Tuple(vec![num, html_element_ty]));
        let entries_iter = store.make_iterable_iterator(pair);
        let entries_fn = fn_ty(store, vec![], entries_iter);
        let keys_iter = store.make_iterable_iterator(num);
        let keys_fn = fn_ty(store, vec![], keys_iter);
        let values_iter = store.make_iterable_iterator(html_element_ty);
        let values_fn = fn_ty(store, vec![], values_iter);
        let sym_iter = store.make_iterator(html_element_ty);
        let iter_fn = fn_ty(store, vec![], sym_iter);
        let nom = store
            .stdlib_nominal_by_name("NodeListOf")
            .unwrap_or_else(|| store.new_stdlib_nominal("NodeListOf", None));
        store.object_full(
            vec![
                prop("length", non_neg_int_dom),
                prop("item", item_fn),
                prop("forEach", for_each_fn),
                prop("entries", entries_fn),
                prop("keys", keys_fn),
                prop("values", values_fn),
                prop("[Symbol.iterator]", iter_fn),
            ],
            None,
            Some(nom),
        )
    };
    let node_list_ty = match store.get(node_list_ty).clone() {
        Ty::Object(obj) => store.object_with_init(
            obj.properties,
            obj.string_index,
            Some(html_element_ty),
            obj.nominal,
            Vec::new(),
            false,
        ),
        _ => node_list_ty,
    };
    let html_collection_ty = {
        let item_fn = fn_ty(store, vec![param("index", num)], html_elem_or_null);
        let named_item_fn = fn_ty(store, vec![param("name", str_)], html_elem_or_null);
        let sym_iter = store.make_iterator(html_element_ty);
        let iter_fn = fn_ty(store, vec![], sym_iter);
        let nom = store
            .stdlib_nominal_by_name("HTMLCollectionOf")
            .unwrap_or_else(|| store.new_stdlib_nominal("HTMLCollectionOf", None));
        store.object_with_init(
            vec![
                prop("length", non_neg_int_dom),
                prop("item", item_fn),
                prop("namedItem", named_item_fn),
                prop("[Symbol.iterator]", iter_fn),
            ],
            None,
            Some(html_element_ty),
            Some(nom),
            Vec::new(),
            false,
        )
    };
    let mut qs_sigs = Vec::with_capacity(11);
    let mut ce_sigs = Vec::with_capacity(11);
    for tag in [
        "input", "button", "a", "canvas", "form", "div", "span", "img", "select", "textarea",
    ] {
        if let Some(tag_ty) = tag_name_element_type(store, tag) {
            let lit = store.string_lit(tag);
            let nullable = store.union([tag_ty, null]);
            qs_sigs.push(FnSig::simple(vec![param("selector", lit)], None, nullable));
            ce_sigs.push(FnSig::simple(vec![param("tagName", lit)], None, tag_ty));
        }
    }
    qs_sigs.push(FnSig::simple(
        vec![param("selector", str_)],
        None,
        html_elem_or_null,
    ));
    ce_sigs.push(FnSig::simple(
        vec![param("tagName", str_)],
        None,
        html_element_ty,
    ));
    let qs_ty = store.overloaded(qs_sigs);
    let ce_ty = store.overloaded(ce_sigs);
    let qsa_ty = fn_ty(store, vec![param("selector", str_)], node_list_ty);
    let gebc_ty = fn_ty(store, vec![param("classNames", str_)], html_collection_ty);
    let gebt_ty = fn_ty(
        store,
        vec![param("qualifiedName", str_)],
        html_collection_ty,
    );
    let gebi_ty = fn_ty(store, vec![param("id", str_)], html_elem_or_null);
    let _ = overlay_nominal_props(
        store,
        "Element",
        vec![
            prop("querySelector", qs_ty),
            prop("querySelectorAll", qsa_ty),
            prop("getElementsByClassName", gebc_ty),
            prop("getElementsByTagName", gebt_ty),
        ],
    );
    let document_ty = overlay_nominal_props(
        store,
        "Document",
        vec![
            prop("body", html_elem_or_null),
            prop("head", html_elem_or_null),
            prop("querySelector", qs_ty),
            prop("querySelectorAll", qsa_ty),
            prop("getElementById", gebi_ty),
            prop("getElementsByClassName", gebc_ty),
            prop("getElementsByTagName", gebt_ty),
            prop("createElement", ce_ty),
        ],
    );

    let body_rej = vec![abort_err, type_err];
    let res_json = fn_ty_rejects(
        store,
        vec![],
        promise_unknown,
        vec![abort_err, syn_err, type_err],
    );
    let res_text = fn_ty_rejects(store, vec![], promise_str, body_rej.clone());
    let res_blob = fn_ty_rejects(store, vec![], promise_unknown, body_rej.clone());
    let res_ab = fn_ty_rejects(store, vec![], promise_unknown, body_rej.clone());
    let res_fd = fn_ty_rejects(store, vec![], promise_unknown, body_rej);
    let response_ty = overlay_nominal_props(
        store,
        "Response",
        vec![
            prop("json", res_json),
            prop("text", res_text),
            prop("blob", res_blob),
            prop("arrayBuffer", res_ab),
            prop("formData", res_fd),
        ],
    );
    let request_ty = ensure_stdlib_nominal(store, "Request");
    let url_ty = ensure_stdlib_nominal(store, "URL");
    let fetch_input = store.union([str_, url_ty, request_ty]);
    let fetch_ret = store.promise(response_ty);
    let fetch_ty = fn_ty_rejects(
        store,
        vec![param("input", fetch_input), opt_param("init", unknown)],
        fetch_ret,
        vec![abort_err, not_allowed_err, type_err],
    );

    let as_ty = ensure_stdlib_nominal(store, "AbortSignal");
    let as_abort_ty = abort_signal_with_reason(store, abort_err);
    let as_timeout_ty = abort_signal_with_reason(store, timeout_err);
    let ac_ty = overlay_nominal_props(store, "AbortController", vec![prop("signal", as_abort_ty)]);
    let as_arr = store.array(as_ty);
    let as_timeout_fn = fn_ty(store, vec![param("milliseconds", num)], as_timeout_ty);
    let as_abort_fn = fn_ty(store, vec![opt_param("reason", unknown)], as_abort_ty);
    let as_any_fn = fn_ty(store, vec![param("signals", as_arr)], as_ty);
    let as_ctor = make_ctor_obj(
        store,
        "AbortSignal",
        vec![
            prop("timeout", as_timeout_fn),
            prop("abort", as_abort_fn),
            prop("any", as_any_fn),
        ],
        FnSig::simple(vec![], None, as_ty),
    );
    let ac_ctor = fn_ctor_obj(store, "AbortController", vec![], None, ac_ty, vec![]);
    add_ctor(globals, ctor_instances, "AbortController", ac_ctor, ac_ty);
    add_ctor(globals, ctor_instances, "AbortSignal", as_ctor, as_ty);

    let storage_set = fn_ty_throws(
        store,
        vec![param("key", str_), param("value", str_)],
        void,
        vec![quota_err],
    );
    let storage_ty = overlay_nominal_props(
        store,
        "Storage",
        vec![prop("length", non_neg_int), prop("setItem", storage_set)],
    );
    let rand_ret = store.refined_number(NumDomain::unit_open_hi());
    let rand_fn = fn_ty(store, vec![], rand_ret);
    let math_ty = overlay_nominal_props(store, "Math", vec![prop("random", rand_fn)]);
    let json_parse = fn_ty_throws(
        store,
        vec![param("text", str_), opt_param("reviver", unknown)],
        TypeStore::DYNAMIC_UNRESOLVED,
        vec![syn_err],
    );
    let json_str = fn_ty_throws(
        store,
        vec![
            param("value", unknown),
            opt_param("replacer", unknown),
            opt_param("space", num_or_str),
        ],
        str_,
        vec![],
    );
    let json_ty = overlay_nominal_props(
        store,
        "JSON",
        vec![prop("parse", json_parse), prop("stringify", json_str)],
    );
    let location_ty = ensure_stdlib_nominal(store, "Location");
    let navigator_ty = ensure_stdlib_nominal(store, "Navigator");
    let history_ty = ensure_stdlib_nominal(store, "History");
    let console_ty = ensure_stdlib_nominal(store, "Console");
    let custom_elements_ty = ensure_stdlib_nominal(store, "CustomElementRegistry");
    let mut window_props = vec![
        prop("document", document_ty),
        prop("location", location_ty),
        prop("localStorage", storage_ty),
        prop("sessionStorage", storage_ty),
        prop("navigator", navigator_ty),
        prop("history", history_ty),
        prop("customElements", custom_elements_ty),
        prop("console", console_ty),
        prop("fetch", fetch_ty),
    ];
    if let Some((audio_ctx_ctor, _)) = crate::stdlib_bridge::materialize_stdlib_global(
        store,
        "AudioContext",
        crate::EnvKind::Browser,
    ) {
        window_props.push(prop("AudioContext", audio_ctx_ctor));
        window_props.push(prop("webkitAudioContext", audio_ctx_ctor));
    }
    let file_reader_ty = ensure_stdlib_nominal(store, "FileReader");
    let _ = ensure_stdlib_nominal(store, "ProgressEvent");
    let prog_ev_nom = store.stdlib_nominal_by_name("ProgressEvent");
    let fr_ev_nom = store
        .stdlib_nominal_by_name("FileReaderProgressEvent")
        .unwrap_or_else(|| store.new_stdlib_nominal("FileReaderProgressEvent", prog_ev_nom));
    let fr_ev_ty = store.object_full(
        vec![
            prop("target", file_reader_ty),
            prop("currentTarget", file_reader_ty),
        ],
        None,
        Some(fr_ev_nom),
    );
    store.set_nominal_instance_ty(fr_ev_nom, fr_ev_ty);
    let fr_cb = fn_ty(store, vec![param("event", fr_ev_ty)], void);
    let fr_handler = store.union([fr_cb, null]);
    let fr_ev_lits = [
        store.string_lit("load"),
        store.string_lit("loadend"),
        store.string_lit("loadstart"),
        store.string_lit("progress"),
        store.string_lit("error"),
        store.string_lit("abort"),
    ];
    let fr_ev_names = store.union(fr_ev_lits);
    let fr_add_ev = store.overloaded(vec![
        FnSig::simple(
            vec![
                param("type", fr_ev_names),
                param("listener", fr_cb),
                opt_param("options", unknown),
            ],
            None,
            void,
        ),
        FnSig::simple(
            vec![
                param("type", str_),
                param("listener", fr_cb),
                opt_param("options", unknown),
            ],
            None,
            void,
        ),
    ]);
    let _ = overlay_nominal_props(
        store,
        "FileReader",
        vec![
            prop("addEventListener", fr_add_ev),
            prop("removeEventListener", fr_add_ev),
            prop("onload", fr_handler),
            prop("onloadend", fr_handler),
            prop("onloadstart", fr_handler),
            prop("onprogress", fr_handler),
            prop("onerror", fr_handler),
            prop("onabort", fr_handler),
        ],
    );

    let window_ty = overlay_nominal_props(store, "Window", window_props);

    DomOverlay {
        document_ty,
        window_ty,
        location_ty,
        storage_ty,
        navigator_ty,
        history_ty,
        console_ty,
        custom_elements_ty,
        math_ty,
        json_ty,
        fetch_ty,
        response_ty,
        request_ty,
        url_ty,
    }
}
