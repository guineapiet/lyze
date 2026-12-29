use std::collections::HashMap;

use crate::ty::{FnSig, NominalId, ParamTy, PropTy, Ty, TypeId, TypeStore};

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

fn param(name: &str, ty: TypeId) -> ParamTy {
    ParamTy {
        name: name.into(),
        ty,
        optional: false,
    }
}

fn opt_param(name: &str, ty: TypeId) -> ParamTy {
    ParamTy {
        name: name.into(),
        ty,
        optional: true,
    }
}

fn prop(name: &str, ty: TypeId) -> PropTy {
    PropTy {
        name: name.into(),
        ty,
        optional: false,
        readonly: false,
    }
}

fn opt_prop(name: &str, ty: TypeId) -> PropTy {
    PropTy {
        name: name.into(),
        ty,
        optional: true,
        readonly: false,
    }
}

fn fn_ty(store: &mut TypeStore, params: Vec<ParamTy>, ret: TypeId) -> TypeId {
    store.intern(Ty::Function(FnSig::simple(params, None, ret)))
}

fn fn_ty_throws(
    store: &mut TypeStore,
    params: Vec<ParamTy>,
    ret: TypeId,
    throws: Vec<TypeId>,
) -> TypeId {
    let mut sig = FnSig::simple(params, None, ret);
    sig.throws = throws;
    store.intern(Ty::Function(sig))
}

fn fn_ty_rejects(
    store: &mut TypeStore,
    params: Vec<ParamTy>,
    ret: TypeId,
    rejects: Vec<TypeId>,
) -> TypeId {
    let mut sig = FnSig::simple(params, None, ret);
    sig.rejects = rejects;
    store.intern(Ty::Function(sig))
}

fn fn_rest(store: &mut TypeStore, params: Vec<ParamTy>, rest: TypeId, ret: TypeId) -> TypeId {
    store.intern(Ty::Function(FnSig::simple(params, Some(rest), ret)))
}

fn make_nominal_obj(store: &mut TypeStore, name: &str, props: Vec<PropTy>) -> TypeId {
    let nom = store.new_nominal(name, None);
    let ty = store.object_full(props, None, Some(nom));
    store.set_nominal_instance_ty(nom, ty);
    ty
}

fn make_ctor_obj(store: &mut TypeStore, name: &str, props: Vec<PropTy>, ctor_sig: FnSig) -> TypeId {
    let ctor_name = format!("{name}Constructor");
    let nom = store.new_nominal(ctor_name, None);
    let ty = store.object_with_ctor(props, None, Some(nom), Some(Box::new(ctor_sig)));
    store.set_nominal_instance_ty(nom, ty);
    ty
}

fn fn_ctor_obj(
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

fn add_ctor(
    globals: &mut HashMap<Box<str>, TypeId>,
    ctor_instances: &mut HashMap<Box<str>, TypeId>,
    name: &str,
    ctor_ty: TypeId,
    instance_ty: TypeId,
) {
    globals.insert(name.into(), ctor_ty);
    ctor_instances.insert(name.into(), instance_ty);
}

pub(crate) fn abort_signal_with_reason(store: &mut TypeStore, reason: TypeId) -> TypeId {
    let Some(nom) = store.nominal_by_name("AbortSignal") else {
        return TypeStore::UNKNOWN;
    };
    let Some(base_ty) = store.nominal_instance_ty(nom) else {
        return TypeStore::UNKNOWN;
    };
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
    store.object_full(props, obj.index_signature, obj.nominal)
}

pub(crate) fn populate_builtins(store: &mut TypeStore, env: EnvKind) -> Builtins {
    let mut globals = HashMap::with_capacity(96);
    let mut ctor_instances = HashMap::with_capacity(32);

    let num = TypeStore::NUMBER;
    let str_ = TypeStore::STRING;
    let bool_ = TypeStore::BOOLEAN;
    let undef = TypeStore::UNDEFINED;
    let null = TypeStore::NULL;
    let void = TypeStore::VOID;
    let any = TypeStore::ANY;
    let unknown = TypeStore::UNKNOWN;

    let str_or_null = store.union([str_, null]);
    let str_or_undef = store.union([str_, undef]);
    let unknown_or_null = store.union([unknown, null]);
    let any_or_null = store.union([any, null]);
    let str_arr = store.array(str_);
    let any_arr = store.array(any);
    let str_arr_or_null = store.union([str_arr, null]);
    let num_or_str = store.union([num, str_]);

    let num_fn_0 = fn_ty(store, vec![], num);
    let str_fn_0 = fn_ty(store, vec![], str_);
    let void_fn_0 = fn_ty(store, vec![], void);
    let bool_fn_0 = fn_ty(store, vec![], bool_);
    let num_fn_1 = fn_ty(store, vec![param("x", num)], num);
    let num_variadic = fn_rest(store, vec![], num, num);
    let str_to_bool = fn_ty(store, vec![param("s", str_)], bool_);
    let str_to_void = fn_ty(store, vec![param("s", str_)], void);
    let str_to_str_or_null = fn_ty(store, vec![param("name", str_)], str_or_null);
    let str_str_to_void = fn_ty(store, vec![param("a", str_), param("b", str_)], void);
    let unknown_to_bool = fn_ty(store, vec![param("v", unknown)], bool_);
    let unknown_to_void = fn_ty(store, vec![param("v", unknown)], void);
    let unknown_to_unknown = fn_ty(store, vec![param("v", unknown)], unknown);
    let unknown_to_any = fn_ty(store, vec![param("v", unknown)], any);
    let void_variadic = fn_rest(store, vec![], unknown, void);

    let nom_error = store.new_nominal("Error", None);
    let nom_type_error = store.new_nominal("TypeError", Some(nom_error));
    let nom_range_error = store.new_nominal("RangeError", Some(nom_error));
    let nom_ref_error = store.new_nominal("ReferenceError", Some(nom_error));
    let nom_syntax_error = store.new_nominal("SyntaxError", Some(nom_error));
    let nom_uri_error = store.new_nominal("URIError", Some(nom_error));

    let make_error = |store: &mut TypeStore, nom: NominalId, name_ty: TypeId| {
        let ty = store.object_full(
            vec![
                prop("name", name_ty),
                prop("message", str_),
                opt_prop("stack", str_),
            ],
            None,
            Some(nom),
        );
        store.set_nominal_instance_ty(nom, ty);
        ty
    };
    let error_ty = make_error(store, nom_error, str_);
    let type_err_name = store.string_lit("TypeError");
    let range_err_name = store.string_lit("RangeError");
    let ref_err_name = store.string_lit("ReferenceError");
    let syntax_err_name = store.string_lit("SyntaxError");
    let uri_err_name = store.string_lit("URIError");
    let type_error_ty = make_error(store, nom_type_error, type_err_name);
    let range_error_ty = make_error(store, nom_range_error, range_err_name);
    let ref_error_ty = make_error(store, nom_ref_error, ref_err_name);
    let syntax_error_ty = make_error(store, nom_syntax_error, syntax_err_name);
    let uri_error_ty = make_error(store, nom_uri_error, uri_err_name);

    let nom_dom_exception = store.new_nominal("DOMException", Some(nom_error));
    let nom_abort_error = store.new_nominal("AbortError", Some(nom_dom_exception));
    let nom_not_allowed_error = store.new_nominal("NotAllowedError", Some(nom_dom_exception));
    let nom_timeout_error = store.new_nominal("TimeoutError", Some(nom_dom_exception));
    let nom_invalid_char_error =
        store.new_nominal("InvalidCharacterError", Some(nom_dom_exception));
    let nom_data_clone_error = store.new_nominal("DataCloneError", Some(nom_dom_exception));
    let nom_quota_exceeded_error = store.new_nominal("QuotaExceededError", Some(nom_dom_exception));

    let make_dom_exception = |store: &mut TypeStore, nom: NominalId, name_ty: TypeId| {
        let ty = store.object_full(
            vec![
                prop("name", name_ty),
                prop("message", str_),
                prop("code", num),
                opt_prop("stack", str_),
            ],
            None,
            Some(nom),
        );
        store.set_nominal_instance_ty(nom, ty);
        ty
    };
    let dom_exception_ty = make_dom_exception(store, nom_dom_exception, str_);
    let abort_err_name = store.string_lit("AbortError");
    let not_allowed_err_name = store.string_lit("NotAllowedError");
    let timeout_err_name = store.string_lit("TimeoutError");
    let invalid_char_err_name = store.string_lit("InvalidCharacterError");
    let data_clone_err_name = store.string_lit("DataCloneError");
    let quota_exceeded_err_name = store.string_lit("QuotaExceededError");
    let abort_error_ty = make_dom_exception(store, nom_abort_error, abort_err_name);
    let not_allowed_error_ty =
        make_dom_exception(store, nom_not_allowed_error, not_allowed_err_name);
    let timeout_error_ty = make_dom_exception(store, nom_timeout_error, timeout_err_name);
    let invalid_char_error_ty =
        make_dom_exception(store, nom_invalid_char_error, invalid_char_err_name);
    let data_clone_error_ty = make_dom_exception(store, nom_data_clone_error, data_clone_err_name);
    let quota_exceeded_error_ty =
        make_dom_exception(store, nom_quota_exceeded_error, quota_exceeded_err_name);

    let nom_date = store.new_nominal("Date", None);
    let date_ty = store.object_full(
        vec![
            prop("getTime", num_fn_0),
            prop("getFullYear", num_fn_0),
            prop("getMonth", num_fn_0),
            prop("getDate", num_fn_0),
            prop("getDay", num_fn_0),
            prop("getHours", num_fn_0),
            prop("getMinutes", num_fn_0),
            prop("getSeconds", num_fn_0),
            prop("toISOString", str_fn_0),
            prop("toDateString", str_fn_0),
            prop("toString", str_fn_0),
            prop("valueOf", num_fn_0),
        ],
        None,
        Some(nom_date),
    );
    store.set_nominal_instance_ty(nom_date, date_ty);

    let nom_regexp = store.new_nominal("RegExp", None);
    let regexp_exec = fn_ty(store, vec![param("s", str_)], str_arr_or_null);
    let regexp_ty = store.object_full(
        vec![
            prop("source", str_),
            prop("flags", str_),
            prop("global", bool_),
            prop("ignoreCase", bool_),
            prop("multiline", bool_),
            prop("lastIndex", num),
            prop("test", str_to_bool),
            prop("exec", regexp_exec),
        ],
        None,
        Some(nom_regexp),
    );
    store.set_nominal_instance_ty(nom_regexp, regexp_ty);

    let nom_event = store.new_nominal("Event", None);
    let nom_mouse_event = store.new_nominal("MouseEvent", Some(nom_event));
    let nom_keyboard_event = store.new_nominal("KeyboardEvent", Some(nom_event));
    let nom_input_event = store.new_nominal("InputEvent", Some(nom_event));
    let nom_custom_event = store.new_nominal("CustomEvent", Some(nom_event));

    let event_props = vec![
        prop("type", str_),
        prop("target", unknown_or_null),
        prop("currentTarget", unknown_or_null),
        prop("bubbles", bool_),
        prop("cancelable", bool_),
        prop("defaultPrevented", bool_),
        prop("timeStamp", num),
        prop("preventDefault", void_fn_0),
        prop("stopPropagation", void_fn_0),
        prop("stopImmediatePropagation", void_fn_0),
    ];
    let event_ty = store.object_full(event_props.clone(), None, Some(nom_event));
    store.set_nominal_instance_ty(nom_event, event_ty);

    let mut mouse_props = event_props.clone();
    mouse_props.extend([
        prop("clientX", num),
        prop("clientY", num),
        prop("pageX", num),
        prop("pageY", num),
        prop("button", num),
        prop("altKey", bool_),
        prop("ctrlKey", bool_),
        prop("metaKey", bool_),
        prop("shiftKey", bool_),
    ]);
    let mouse_event_ty = store.object_full(mouse_props, None, Some(nom_mouse_event));
    store.set_nominal_instance_ty(nom_mouse_event, mouse_event_ty);

    let mut key_props = event_props.clone();
    key_props.extend([
        prop("key", str_),
        prop("code", str_),
        prop("repeat", bool_),
        prop("altKey", bool_),
        prop("ctrlKey", bool_),
        prop("metaKey", bool_),
        prop("shiftKey", bool_),
    ]);
    let keyboard_event_ty = store.object_full(key_props, None, Some(nom_keyboard_event));
    store.set_nominal_instance_ty(nom_keyboard_event, keyboard_event_ty);

    let mut input_props = event_props.clone();
    input_props.extend([prop("data", str_or_null), prop("inputType", str_)]);
    let input_event_ty = store.object_full(input_props, None, Some(nom_input_event));
    store.set_nominal_instance_ty(nom_input_event, input_event_ty);

    let mut custom_props = event_props;
    custom_props.push(prop("detail", any));
    let custom_event_ty = store.object_full(custom_props, None, Some(nom_custom_event));
    store.set_nominal_instance_ty(nom_custom_event, custom_event_ty);

    let nom_event_target = store.new_nominal("EventTarget", None);
    let nom_node = store.new_nominal("Node", Some(nom_event_target));
    let nom_element = store.new_nominal("Element", Some(nom_node));
    let nom_html_element = store.new_nominal("HTMLElement", Some(nom_element));
    let nom_input = store.new_nominal("HTMLInputElement", Some(nom_html_element));
    let nom_button = store.new_nominal("HTMLButtonElement", Some(nom_html_element));
    let nom_form = store.new_nominal("HTMLFormElement", Some(nom_html_element));
    let nom_anchor = store.new_nominal("HTMLAnchorElement", Some(nom_html_element));
    let nom_canvas = store.new_nominal("HTMLCanvasElement", Some(nom_html_element));
    let nom_div = store.new_nominal("HTMLDivElement", Some(nom_html_element));
    let nom_span = store.new_nominal("HTMLSpanElement", Some(nom_html_element));
    let nom_img = store.new_nominal("HTMLImageElement", Some(nom_html_element));
    let nom_select = store.new_nominal("HTMLSelectElement", Some(nom_html_element));
    let nom_textarea = store.new_nominal("HTMLTextAreaElement", Some(nom_html_element));
    let nom_document = store.new_nominal("Document", Some(nom_node));
    let nom_window = store.new_nominal("Window", Some(nom_event_target));

    let listener_cb = fn_ty(store, vec![param("event", event_ty)], void);
    let mouse_listener_cb = fn_ty(store, vec![param("event", mouse_event_ty)], void);
    let key_listener_cb = fn_ty(store, vec![param("event", keyboard_event_ty)], void);
    let input_listener_cb = fn_ty(store, vec![param("event", input_event_ty)], void);
    let mut ael_sigs = Vec::new();
    for ev_name in ["click", "mousedown", "mousemove"] {
        let lit = store.string_lit(ev_name);
        ael_sigs.push(FnSig::simple(
            vec![
                param("type", lit),
                param("listener", mouse_listener_cb),
                opt_param("options", unknown),
            ],
            None,
            void,
        ));
    }
    for ev_name in ["keydown", "keyup"] {
        let lit = store.string_lit(ev_name);
        ael_sigs.push(FnSig::simple(
            vec![
                param("type", lit),
                param("listener", key_listener_cb),
                opt_param("options", unknown),
            ],
            None,
            void,
        ));
    }
    {
        let lit = store.string_lit("input");
        ael_sigs.push(FnSig::simple(
            vec![
                param("type", lit),
                param("listener", input_listener_cb),
                opt_param("options", unknown),
            ],
            None,
            void,
        ));
    }
    ael_sigs.push(FnSig::simple(
        vec![
            param("type", str_),
            param("listener", listener_cb),
            opt_param("options", unknown),
        ],
        None,
        void,
    ));
    let add_event_listener = store.intern(Ty::Overloaded(ael_sigs));
    let dispatch_event = fn_ty(store, vec![param("event", event_ty)], bool_);

    let event_target_ty = store.object_full(
        vec![
            prop("addEventListener", add_event_listener),
            prop("removeEventListener", add_event_listener),
            prop("dispatchEvent", dispatch_event),
        ],
        None,
        Some(nom_event_target),
    );
    store.set_nominal_instance_ty(nom_event_target, event_target_ty);

    let event_target_or_null = store.union([event_target_ty, null]);
    let clone_node_fn = fn_ty(store, vec![opt_param("deep", bool_)], unknown);
    let node_ty = store.object_full(
        vec![
            prop("nodeName", str_),
            prop("nodeType", num),
            prop("textContent", str_or_null),
            prop("parentNode", event_target_or_null),
            prop("childNodes", any_arr),
            prop("appendChild", unknown_to_unknown),
            prop("removeChild", unknown_to_unknown),
            prop("cloneNode", clone_node_fn),
            prop("contains", unknown_to_bool),
            prop("addEventListener", add_event_listener),
            prop("removeEventListener", add_event_listener),
            prop("dispatchEvent", dispatch_event),
        ],
        None,
        Some(nom_node),
    );
    store.set_nominal_instance_ty(nom_node, node_ty);

    let class_list_add = fn_rest(store, vec![], str_, void);
    let class_list_toggle = fn_ty(
        store,
        vec![param("token", str_), opt_param("force", bool_)],
        bool_,
    );
    let class_list_replace = fn_ty(
        store,
        vec![param("oldToken", str_), param("newToken", str_)],
        bool_,
    );
    let dom_class_list = store.object(vec![
        prop("add", class_list_add),
        prop("remove", class_list_add),
        prop("toggle", class_list_toggle),
        prop("replace", class_list_replace),
        prop("contains", str_to_bool),
        prop("length", num),
    ]);
    let dom_style = store.object_full(vec![], Some(str_), None);

    let base_element_props = vec![
        prop("id", str_),
        prop("tagName", str_),
        prop("className", str_),
        prop("classList", dom_class_list),
        prop("innerHTML", str_),
        prop("outerHTML", str_),
        prop("textContent", str_or_null),
        prop("attributes", any_arr),
        prop("children", any_arr),
        prop("clientWidth", num),
        prop("clientHeight", num),
        prop("scrollTop", num),
        prop("scrollLeft", num),
        prop("getAttribute", str_to_str_or_null),
        prop("setAttribute", str_str_to_void),
        prop("removeAttribute", str_to_void),
        prop("hasAttribute", str_to_bool),
        prop("matches", str_to_bool),
        prop("remove", void_fn_0),
        prop("append", void_variadic),
        prop("prepend", void_variadic),
        prop("addEventListener", add_event_listener),
        prop("removeEventListener", add_event_listener),
        prop("dispatchEvent", dispatch_event),
    ];

    let element_ty = store.object_full(base_element_props.clone(), None, Some(nom_element));
    store.set_nominal_instance_ty(nom_element, element_ty);

    let mut base_html_props = base_element_props;
    base_html_props.extend([
        prop("style", dom_style),
        prop("dataset", dom_style),
        prop("hidden", bool_),
        prop("title", str_),
        prop("innerText", str_),
        prop("tabIndex", num),
        prop("offsetWidth", num),
        prop("offsetHeight", num),
        prop("offsetTop", num),
        prop("offsetLeft", num),
        prop("focus", void_fn_0),
        prop("blur", void_fn_0),
        prop("click", void_fn_0),
    ]);
    let html_element_ty = store.object_full(base_html_props.clone(), None, Some(nom_html_element));
    store.set_nominal_instance_ty(nom_html_element, html_element_ty);

    let make_html_sub = |store: &mut TypeStore, nom: NominalId, extra: Vec<PropTy>| -> TypeId {
        let mut props = base_html_props.clone();
        props.extend(extra);
        let ty = store.object_full(props, None, Some(nom));
        store.set_nominal_instance_ty(nom, ty);
        ty
    };

    let input_ty = make_html_sub(
        store,
        nom_input,
        vec![
            prop("value", str_),
            prop("valueAsNumber", num),
            prop("checked", bool_),
            prop("disabled", bool_),
            prop("readOnly", bool_),
            prop("required", bool_),
            prop("placeholder", str_),
            prop("type", str_),
            prop("name", str_),
            prop("min", str_),
            prop("max", str_),
            prop("select", void_fn_0),
            prop("checkValidity", bool_fn_0),
        ],
    );
    let button_ty = make_html_sub(
        store,
        nom_button,
        vec![
            prop("disabled", bool_),
            prop("type", str_),
            prop("name", str_),
            prop("value", str_),
        ],
    );
    let form_ty = make_html_sub(
        store,
        nom_form,
        vec![
            prop("action", str_),
            prop("method", str_),
            prop("name", str_),
            prop("submit", void_fn_0),
            prop("reset", void_fn_0),
            prop("checkValidity", bool_fn_0),
            prop("reportValidity", bool_fn_0),
        ],
    );
    let anchor_ty = make_html_sub(
        store,
        nom_anchor,
        vec![
            prop("href", str_),
            prop("target", str_),
            prop("rel", str_),
            prop("download", str_),
            prop("pathname", str_),
            prop("search", str_),
            prop("hash", str_),
        ],
    );
    let get_context_fn = fn_ty(store, vec![param("contextId", str_)], any_or_null);
    let to_data_url_fn = fn_ty(store, vec![opt_param("type", str_)], str_);
    let canvas_ty = make_html_sub(
        store,
        nom_canvas,
        vec![
            prop("width", num),
            prop("height", num),
            prop("getContext", get_context_fn),
            prop("toDataURL", to_data_url_fn),
        ],
    );
    let div_ty = make_html_sub(store, nom_div, vec![]);
    let span_ty = make_html_sub(store, nom_span, vec![]);
    let img_ty = make_html_sub(
        store,
        nom_img,
        vec![
            prop("src", str_),
            prop("alt", str_),
            prop("width", num),
            prop("height", num),
            prop("complete", bool_),
            prop("naturalWidth", num),
            prop("naturalHeight", num),
        ],
    );
    let select_ty = make_html_sub(
        store,
        nom_select,
        vec![
            prop("value", str_),
            prop("selectedIndex", num),
            prop("disabled", bool_),
            prop("multiple", bool_),
            prop("name", str_),
            prop("options", any_arr),
        ],
    );
    let textarea_ty = make_html_sub(
        store,
        nom_textarea,
        vec![
            prop("value", str_),
            prop("placeholder", str_),
            prop("disabled", bool_),
            prop("readOnly", bool_),
            prop("rows", num),
            prop("cols", num),
            prop("name", str_),
            prop("select", void_fn_0),
        ],
    );

    let tag_map: [(&str, TypeId); 10] = [
        ("input", input_ty),
        ("button", button_ty),
        ("a", anchor_ty),
        ("canvas", canvas_ty),
        ("form", form_ty),
        ("div", div_ty),
        ("span", span_ty),
        ("img", img_ty),
        ("select", select_ty),
        ("textarea", textarea_ty),
    ];

    let mut qs_sigs = Vec::with_capacity(tag_map.len() + 1);
    let mut ce_sigs = Vec::with_capacity(tag_map.len() + 1);
    for (tag, ty) in tag_map {
        let lit = store.string_lit(tag);
        let nullable = store.union([ty, null]);
        qs_sigs.push(FnSig::simple(vec![param("selector", lit)], None, nullable));
        ce_sigs.push(FnSig::simple(vec![param("tagName", lit)], None, ty));
    }
    let elem_or_null = store.union([element_ty, null]);
    let html_elem_or_null = store.union([html_element_ty, null]);
    let elem_arr = store.array(element_ty);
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
    let query_selector_ty = store.intern(Ty::Overloaded(qs_sigs));
    let create_element_ty = store.intern(Ty::Overloaded(ce_sigs));
    let query_selector_all_ty = fn_ty(store, vec![param("selector", str_)], elem_arr);
    let get_element_by_id_ty = fn_ty(store, vec![param("id", str_)], html_elem_or_null);
    let create_text_node_ty = fn_ty(store, vec![param("data", str_)], node_ty);

    let document_ty = store.object_full(
        vec![
            prop("title", str_),
            prop("URL", str_),
            prop("referrer", str_),
            prop("readyState", str_),
            prop("cookie", str_),
            prop("body", html_elem_or_null),
            prop("head", html_elem_or_null),
            prop("documentElement", element_ty),
            prop("activeElement", elem_or_null),
            prop("querySelector", query_selector_ty),
            prop("querySelectorAll", query_selector_all_ty),
            prop("getElementById", get_element_by_id_ty),
            prop("getElementsByClassName", query_selector_all_ty),
            prop("getElementsByTagName", query_selector_all_ty),
            prop("createElement", create_element_ty),
            prop("createTextNode", create_text_node_ty),
            prop("addEventListener", add_event_listener),
            prop("removeEventListener", add_event_listener),
            prop("dispatchEvent", dispatch_event),
        ],
        None,
        Some(nom_document),
    );
    store.set_nominal_instance_ty(nom_document, document_ty);

    let nom_headers = store.new_nominal("Headers", None);
    let headers_ty = store.object_full(
        vec![
            prop("get", str_to_str_or_null),
            prop("set", str_str_to_void),
            prop("append", str_str_to_void),
            prop("has", str_to_bool),
            prop("delete", str_to_void),
        ],
        None,
        Some(nom_headers),
    );
    store.set_nominal_instance_ty(nom_headers, headers_ty);

    let promise_any = store.promise(any);
    let promise_str = store.promise(str_);
    let promise_unknown = store.promise(unknown);
    let promise_any_arr = store.promise(any_arr);
    let fn_promise_any = fn_ty(store, vec![], promise_any);
    let fn_promise_str = fn_ty(store, vec![], promise_str);
    let res_json_fn = fn_ty_rejects(
        store,
        vec![],
        promise_any,
        vec![abort_error_ty, syntax_error_ty, type_error_ty],
    );
    let res_body_rejects = vec![abort_error_ty, type_error_ty];
    let res_text_fn = fn_ty_rejects(store, vec![], promise_str, res_body_rejects.clone());
    let res_blob_fn = fn_ty_rejects(store, vec![], promise_unknown, res_body_rejects.clone());
    let res_array_buffer_fn =
        fn_ty_rejects(store, vec![], promise_unknown, res_body_rejects.clone());
    let res_form_data_fn = fn_ty_rejects(store, vec![], promise_unknown, res_body_rejects);

    let nom_response = store.new_nominal("Response", None);
    let response_ty = store.object_full(
        vec![
            prop("ok", bool_),
            prop("status", num),
            prop("statusText", str_),
            prop("url", str_),
            prop("redirected", bool_),
            prop("headers", headers_ty),
            prop("bodyUsed", bool_),
            prop("json", res_json_fn),
            prop("text", res_text_fn),
            prop("blob", res_blob_fn),
            prop("arrayBuffer", res_array_buffer_fn),
            prop("formData", res_form_data_fn),
        ],
        None,
        Some(nom_response),
    );
    store.set_nominal_instance_ty(nom_response, response_ty);

    let nom_request = store.new_nominal("Request", None);
    let request_ty = store.object_full(
        vec![
            prop("url", str_),
            prop("method", str_),
            prop("headers", headers_ty),
            prop("bodyUsed", bool_),
            prop("json", fn_promise_any),
            prop("text", fn_promise_str),
        ],
        None,
        Some(nom_request),
    );
    store.set_nominal_instance_ty(nom_request, request_ty);

    let nom_url = store.new_nominal("URL", None);
    let get_all_fn = fn_ty(store, vec![param("name", str_)], str_arr);
    let url_search_params_ty = make_nominal_obj(
        store,
        "URLSearchParams",
        vec![
            prop("get", str_to_str_or_null),
            prop("getAll", get_all_fn),
            prop("has", str_to_bool),
            prop("set", str_str_to_void),
            prop("append", str_str_to_void),
            prop("delete", str_to_void),
            prop("toString", str_fn_0),
        ],
    );
    let url_ty = store.object_full(
        vec![
            prop("href", str_),
            prop("origin", str_),
            prop("protocol", str_),
            prop("host", str_),
            prop("hostname", str_),
            prop("port", str_),
            prop("pathname", str_),
            prop("search", str_),
            prop("hash", str_),
            prop("searchParams", url_search_params_ty),
            prop("toString", str_fn_0),
        ],
        None,
        Some(nom_url),
    );
    store.set_nominal_instance_ty(nom_url, url_ty);

    let promise_response = store.promise(response_ty);
    let fetch_input = store.union([str_, url_ty, request_ty]);
    let fetch_ty = fn_ty_rejects(
        store,
        vec![param("input", fetch_input), opt_param("init", unknown)],
        promise_response,
        vec![abort_error_ty, not_allowed_error_ty, type_error_ty],
    );

    let abort_signal_ty = make_nominal_obj(
        store,
        "AbortSignal",
        vec![
            prop("aborted", bool_),
            prop("reason", unknown),
            prop("addEventListener", add_event_listener),
            prop("removeEventListener", add_event_listener),
        ],
    );
    let abort_signal_abort_error_ty = abort_signal_with_reason(store, abort_error_ty);
    let abort_signal_timeout_error_ty = abort_signal_with_reason(store, timeout_error_ty);
    let abort_fn = fn_ty(store, vec![opt_param("reason", unknown)], void);
    let abort_controller_ty = make_nominal_obj(
        store,
        "AbortController",
        vec![
            prop("signal", abort_signal_abort_error_ty),
            prop("abort", abort_fn),
        ],
    );

    let storage_key_fn = fn_ty(store, vec![param("index", num)], str_or_null);
    let storage_set_item = fn_ty_throws(
        store,
        vec![param("key", str_), param("value", str_)],
        void,
        vec![quota_exceeded_error_ty],
    );
    let storage_ty = make_nominal_obj(
        store,
        "Storage",
        vec![
            prop("length", num),
            prop("getItem", str_to_str_or_null),
            prop("setItem", storage_set_item),
            prop("removeItem", str_to_void),
            prop("clear", void_fn_0),
            prop("key", storage_key_fn),
        ],
    );

    let location_ty = make_nominal_obj(
        store,
        "Location",
        vec![
            prop("href", str_),
            prop("origin", str_),
            prop("protocol", str_),
            prop("host", str_),
            prop("hostname", str_),
            prop("port", str_),
            prop("pathname", str_),
            prop("search", str_),
            prop("hash", str_),
            prop("reload", void_fn_0),
            prop("assign", str_to_void),
            prop("replace", str_to_void),
        ],
    );

    let console_assert = fn_rest(store, vec![opt_param("condition", unknown)], unknown, void);
    let console_time = fn_ty(store, vec![opt_param("label", str_)], void);
    let console_ty = make_nominal_obj(
        store,
        "Console",
        vec![
            prop("log", void_variadic),
            prop("info", void_variadic),
            prop("warn", void_variadic),
            prop("error", void_variadic),
            prop("debug", void_variadic),
            prop("trace", void_variadic),
            prop("assert", console_assert),
            prop("clear", void_fn_0),
            prop("dir", unknown_to_void),
            prop("table", unknown_to_void),
            prop("time", console_time),
            prop("timeEnd", console_time),
        ],
    );

    let math_pow = fn_ty(store, vec![param("x", num), param("y", num)], num);
    let rand_ret = store.refined_number(crate::domain::NumDomain::unit_open_hi());
    let math_random_fn = fn_ty(store, vec![], rand_ret);
    let math_ty = make_nominal_obj(
        store,
        "Math",
        vec![
            prop("PI", num),
            prop("E", num),
            prop("LN2", num),
            prop("LN10", num),
            prop("SQRT2", num),
            prop("abs", num_fn_1),
            prop("ceil", num_fn_1),
            prop("floor", num_fn_1),
            prop("round", num_fn_1),
            prop("trunc", num_fn_1),
            prop("sign", num_fn_1),
            prop("sqrt", num_fn_1),
            prop("sin", num_fn_1),
            prop("cos", num_fn_1),
            prop("tan", num_fn_1),
            prop("log", num_fn_1),
            prop("exp", num_fn_1),
            prop("pow", math_pow),
            prop("min", num_variadic),
            prop("max", num_variadic),
            prop("hypot", num_variadic),
            prop("random", math_random_fn),
        ],
    );

    let json_parse = fn_ty_throws(
        store,
        vec![param("text", str_), opt_param("reviver", unknown)],
        any,
        vec![syntax_error_ty],
    );
    let json_stringify = fn_ty_throws(
        store,
        vec![
            param("value", unknown),
            opt_param("replacer", unknown),
            opt_param("space", num_or_str),
        ],
        str_,
        vec![type_error_ty],
    );
    let json_ty = make_nominal_obj(
        store,
        "JSON",
        vec![prop("parse", json_parse), prop("stringify", json_stringify)],
    );

    let obj_keys = fn_ty(store, vec![param("o", unknown)], str_arr);
    let obj_arr_fn = fn_ty(store, vec![param("o", unknown)], any_arr);
    let obj_assign = fn_rest(store, vec![param("target", unknown)], unknown, any);
    let obj_has_own = fn_ty(store, vec![param("o", unknown), param("key", str_)], bool_);
    let obj_is = fn_ty(store, vec![param("a", unknown), param("b", unknown)], bool_);
    let object_ctor = make_ctor_obj(
        store,
        "Object",
        vec![
            prop("keys", obj_keys),
            prop("values", obj_arr_fn),
            prop("entries", obj_arr_fn),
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
    let array_ctor = make_ctor_obj(
        store,
        "Array",
        vec![
            prop("isArray", unknown_to_bool),
            prop("from", arr_from),
            prop("of", arr_of),
        ],
        FnSig::simple(vec![], Some(unknown), any_arr),
    );

    let prom_resolve = fn_ty(store, vec![opt_param("value", unknown)], promise_unknown);
    let prom_all = fn_ty(store, vec![param("values", unknown)], promise_any_arr);
    let prom_race = fn_ty(store, vec![param("values", unknown)], promise_any);
    let promise_ctor = make_ctor_obj(
        store,
        "Promise",
        vec![
            prop("resolve", prom_resolve),
            prop("reject", prom_resolve),
            prop("all", prom_all),
            prop("allSettled", prom_all),
            prop("race", prom_race),
            prop("any", prom_race),
        ],
        FnSig::simple(vec![param("executor", unknown)], None, promise_unknown),
    );

    let parse_int_fn = fn_ty(store, vec![param("s", str_), opt_param("radix", num)], num);
    let parse_float_fn = fn_ty(store, vec![param("s", str_)], num);
    let number_ctor = make_ctor_obj(
        store,
        "Number",
        vec![
            prop("isNaN", unknown_to_bool),
            prop("isFinite", unknown_to_bool),
            prop("isInteger", unknown_to_bool),
            prop("parseInt", parse_int_fn),
            prop("parseFloat", parse_float_fn),
            prop("MAX_VALUE", num),
            prop("MIN_VALUE", num),
            prop("MAX_SAFE_INTEGER", num),
            prop("MIN_SAFE_INTEGER", num),
            prop("NaN", num),
            prop("POSITIVE_INFINITY", num),
            prop("NEGATIVE_INFINITY", num),
        ],
        FnSig::simple(vec![opt_param("value", unknown)], None, num),
    );

    let from_char_code = fn_rest(store, vec![], num, str_);
    let string_ctor = make_ctor_obj(
        store,
        "String",
        vec![
            prop("fromCharCode", from_char_code),
            prop("fromCodePoint", from_char_code),
        ],
        FnSig::simple(vec![opt_param("value", unknown)], None, str_),
    );

    let map_any = store.intern(Ty::Map(any, any));
    let set_any = store.intern(Ty::Set(any));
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
    let wm_set = fn_ty(
        store,
        vec![param("key", unknown), param("value", unknown)],
        unknown,
    );
    let weak_map_ty = make_nominal_obj(
        store,
        "WeakMap",
        vec![
            prop("get", unknown_to_any),
            prop("set", wm_set),
            prop("has", unknown_to_bool),
            prop("delete", unknown_to_bool),
        ],
    );
    let weak_set_ty = make_nominal_obj(
        store,
        "WeakSet",
        vec![
            prop("add", unknown_to_unknown),
            prop("has", unknown_to_bool),
            prop("delete", unknown_to_bool),
        ],
    );

    let timer_fn = fn_rest(
        store,
        vec![param("handler", unknown), opt_param("timeout", num)],
        unknown,
        num,
    );
    let clear_timer = fn_ty(store, vec![opt_param("id", num)], void);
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
    let bigint_ctor = fn_ctor_obj(
        store,
        "BigInt",
        vec![param("v", unknown)],
        None,
        TypeStore::BIGINT,
        vec![],
    );
    let queue_microtask = fn_ty(store, vec![param("cb", void_fn_0)], void);

    globals.insert("console".into(), console_ty);
    globals.insert("Math".into(), math_ty);
    globals.insert("JSON".into(), json_ty);
    globals.insert("Object".into(), object_ctor);
    globals.insert("Array".into(), array_ctor);
    globals.insert("Promise".into(), promise_ctor);
    globals.insert("Number".into(), number_ctor);
    globals.insert("String".into(), string_ctor);
    globals.insert("Boolean".into(), bool_ctor);
    globals.insert("Symbol".into(), sym_ctor);
    globals.insert("BigInt".into(), bigint_ctor);
    globals.insert("fetch".into(), fetch_ty);
    globals.insert("setTimeout".into(), timer_fn);
    globals.insert("clearTimeout".into(), clear_timer);
    globals.insert("setInterval".into(), timer_fn);
    globals.insert("clearInterval".into(), clear_timer);
    globals.insert("queueMicrotask".into(), queue_microtask);
    globals.insert("parseInt".into(), parse_int_fn);
    globals.insert("parseFloat".into(), parse_float_fn);
    globals.insert("isNaN".into(), unknown_to_bool);
    globals.insert("isFinite".into(), unknown_to_bool);
    let uri_codec_fn = fn_ty_throws(store, vec![param("s", str_)], str_, vec![uri_error_ty]);
    let base64_codec_fn = fn_ty_throws(
        store,
        vec![param("s", str_)],
        str_,
        vec![invalid_char_error_ty],
    );
    let structured_clone_fn = fn_ty_throws(
        store,
        vec![param("value", unknown)],
        any,
        vec![data_clone_error_ty],
    );
    globals.insert("encodeURI".into(), uri_codec_fn);
    globals.insert("decodeURI".into(), uri_codec_fn);
    globals.insert("encodeURIComponent".into(), uri_codec_fn);
    globals.insert("decodeURIComponent".into(), uri_codec_fn);
    globals.insert("structuredClone".into(), structured_clone_fn);
    globals.insert("atob".into(), base64_codec_fn);
    globals.insert("btoa".into(), base64_codec_fn);
    globals.insert("undefined".into(), undef);
    let nan_ty = store.refined_number(crate::domain::NumDomain::explicit_nan());
    let inf_ty = store.refined_number(crate::domain::NumDomain::pos_inf());
    globals.insert("NaN".into(), nan_ty);
    globals.insert("Infinity".into(), inf_ty);
    globals.insert("arguments".into(), any_arr);

    let err_ctor = fn_ctor_obj(
        store,
        "Error",
        vec![opt_param("message", str_)],
        None,
        error_ty,
        vec![],
    );
    let type_err_ctor = fn_ctor_obj(
        store,
        "TypeError",
        vec![opt_param("message", str_)],
        None,
        type_error_ty,
        vec![],
    );
    let range_err_ctor = fn_ctor_obj(
        store,
        "RangeError",
        vec![opt_param("message", str_)],
        None,
        range_error_ty,
        vec![],
    );
    let ref_err_ctor = fn_ctor_obj(
        store,
        "ReferenceError",
        vec![opt_param("message", str_)],
        None,
        ref_error_ty,
        vec![],
    );
    let syn_err_ctor = fn_ctor_obj(
        store,
        "SyntaxError",
        vec![opt_param("message", str_)],
        None,
        syntax_error_ty,
        vec![],
    );
    let uri_err_ctor = fn_ctor_obj(
        store,
        "URIError",
        vec![opt_param("message", str_)],
        None,
        uri_error_ty,
        vec![],
    );
    let dom_exc_ctor = fn_ctor_obj(
        store,
        "DOMException",
        vec![opt_param("message", str_), opt_param("name", str_)],
        None,
        dom_exception_ty,
        vec![],
    );
    let date_ctor = fn_ctor_obj(store, "Date", vec![], Some(unknown), date_ty, vec![]);
    let regexp_ctor = fn_ctor_obj(
        store,
        "RegExp",
        vec![param("pattern", unknown), opt_param("flags", str_)],
        None,
        regexp_ty,
        vec![syntax_error_ty],
    );
    let wm_ctor = fn_ctor_obj(store, "WeakMap", vec![], None, weak_map_ty, vec![]);
    let ws_ctor = fn_ctor_obj(store, "WeakSet", vec![], None, weak_set_ty, vec![]);
    let url_ctor = fn_ctor_obj(
        store,
        "URL",
        vec![param("url", str_), opt_param("base", str_)],
        None,
        url_ty,
        vec![type_error_ty],
    );
    let usp_ctor = fn_ctor_obj(
        store,
        "URLSearchParams",
        vec![opt_param("init", unknown)],
        None,
        url_search_params_ty,
        vec![],
    );
    let hdr_ctor = fn_ctor_obj(
        store,
        "Headers",
        vec![opt_param("init", unknown)],
        None,
        headers_ty,
        vec![],
    );
    let req_ctor = fn_ctor_obj(
        store,
        "Request",
        vec![param("input", unknown), opt_param("init", unknown)],
        None,
        request_ty,
        vec![],
    );
    let res_ctor = fn_ctor_obj(
        store,
        "Response",
        vec![opt_param("body", unknown), opt_param("init", unknown)],
        None,
        response_ty,
        vec![],
    );
    let ac_ctor = fn_ctor_obj(
        store,
        "AbortController",
        vec![],
        None,
        abort_controller_ty,
        vec![],
    );
    let abort_signal_arr = store.array(abort_signal_ty);
    let as_timeout_fn = fn_ty(
        store,
        vec![param("milliseconds", num)],
        abort_signal_timeout_error_ty,
    );
    let as_abort_fn = fn_ty(
        store,
        vec![opt_param("reason", unknown)],
        abort_signal_abort_error_ty,
    );
    let as_any_fn = fn_ty(
        store,
        vec![param("signals", abort_signal_arr)],
        abort_signal_ty,
    );
    let as_ctor = make_ctor_obj(
        store,
        "AbortSignal",
        vec![
            prop("timeout", as_timeout_fn),
            prop("abort", as_abort_fn),
            prop("any", as_any_fn),
        ],
        FnSig::simple(vec![], None, abort_signal_ty),
    );
    let ev_ctor = fn_ctor_obj(
        store,
        "Event",
        vec![param("type", str_), opt_param("init", unknown)],
        None,
        event_ty,
        vec![],
    );
    let cev_ctor = fn_ctor_obj(
        store,
        "CustomEvent",
        vec![param("type", str_), opt_param("init", unknown)],
        None,
        custom_event_ty,
        vec![],
    );
    let et_ctor = fn_ctor_obj(store, "EventTarget", vec![], None, event_target_ty, vec![]);

    add_ctor(
        &mut globals,
        &mut ctor_instances,
        "Error",
        err_ctor,
        error_ty,
    );
    add_ctor(
        &mut globals,
        &mut ctor_instances,
        "TypeError",
        type_err_ctor,
        type_error_ty,
    );
    add_ctor(
        &mut globals,
        &mut ctor_instances,
        "RangeError",
        range_err_ctor,
        range_error_ty,
    );
    add_ctor(
        &mut globals,
        &mut ctor_instances,
        "ReferenceError",
        ref_err_ctor,
        ref_error_ty,
    );
    add_ctor(
        &mut globals,
        &mut ctor_instances,
        "SyntaxError",
        syn_err_ctor,
        syntax_error_ty,
    );
    add_ctor(
        &mut globals,
        &mut ctor_instances,
        "URIError",
        uri_err_ctor,
        uri_error_ty,
    );
    add_ctor(
        &mut globals,
        &mut ctor_instances,
        "DOMException",
        dom_exc_ctor,
        dom_exception_ty,
    );
    add_ctor(
        &mut globals,
        &mut ctor_instances,
        "Date",
        date_ctor,
        date_ty,
    );
    add_ctor(
        &mut globals,
        &mut ctor_instances,
        "RegExp",
        regexp_ctor,
        regexp_ty,
    );
    add_ctor(&mut globals, &mut ctor_instances, "Map", map_ctor, map_any);
    add_ctor(&mut globals, &mut ctor_instances, "Set", set_ctor, set_any);
    add_ctor(
        &mut globals,
        &mut ctor_instances,
        "WeakMap",
        wm_ctor,
        weak_map_ty,
    );
    add_ctor(
        &mut globals,
        &mut ctor_instances,
        "WeakSet",
        ws_ctor,
        weak_set_ty,
    );
    add_ctor(&mut globals, &mut ctor_instances, "URL", url_ctor, url_ty);
    add_ctor(
        &mut globals,
        &mut ctor_instances,
        "URLSearchParams",
        usp_ctor,
        url_search_params_ty,
    );
    add_ctor(
        &mut globals,
        &mut ctor_instances,
        "Headers",
        hdr_ctor,
        headers_ty,
    );
    add_ctor(
        &mut globals,
        &mut ctor_instances,
        "Request",
        req_ctor,
        request_ty,
    );
    add_ctor(
        &mut globals,
        &mut ctor_instances,
        "Response",
        res_ctor,
        response_ty,
    );
    add_ctor(
        &mut globals,
        &mut ctor_instances,
        "AbortController",
        ac_ctor,
        abort_controller_ty,
    );
    add_ctor(
        &mut globals,
        &mut ctor_instances,
        "AbortSignal",
        as_ctor,
        abort_signal_ty,
    );
    add_ctor(
        &mut globals,
        &mut ctor_instances,
        "Event",
        ev_ctor,
        event_ty,
    );
    add_ctor(
        &mut globals,
        &mut ctor_instances,
        "CustomEvent",
        cev_ctor,
        custom_event_ty,
    );
    add_ctor(
        &mut globals,
        &mut ctor_instances,
        "EventTarget",
        et_ctor,
        event_target_ty,
    );
    ctor_instances.insert("Array".into(), store.array(unknown));
    ctor_instances.insert("Promise".into(), promise_unknown);
    ctor_instances.insert("Number".into(), num);
    ctor_instances.insert("String".into(), str_);
    ctor_instances.insert("Boolean".into(), bool_);

    let encode_fn = fn_ty(store, vec![opt_param("input", str_)], any);
    let text_encoder_ty = store.object(vec![prop("encoding", str_), prop("encode", encode_fn)]);
    let decode_fn = fn_ty(store, vec![opt_param("input", unknown)], str_);
    let text_decoder_ty = store.object(vec![prop("encoding", str_), prop("decode", decode_fn)]);
    let te_ctor = fn_ty(store, vec![], text_encoder_ty);
    let td_ctor = fn_ty(store, vec![opt_param("label", str_)], text_decoder_ty);
    add_ctor(
        &mut globals,
        &mut ctor_instances,
        "TextEncoder",
        te_ctor,
        text_encoder_ty,
    );
    add_ctor(
        &mut globals,
        &mut ctor_instances,
        "TextDecoder",
        td_ctor,
        text_decoder_ty,
    );

    let crypto_ty = store.object(vec![
        prop("randomUUID", str_fn_0),
        prop("getRandomValues", unknown_to_any),
    ]);
    let performance_ty = store.object(vec![
        prop("now", num_fn_0),
        prop("mark", str_to_void),
        prop("measure", str_to_void),
    ]);
    globals.insert("crypto".into(), crypto_ty);
    globals.insert("performance".into(), performance_ty);

    let navigator_ty = make_nominal_obj(
        store,
        "Navigator",
        vec![
            prop("userAgent", str_),
            prop("language", str_),
            prop("languages", str_arr),
            prop("onLine", bool_),
        ],
    );
    let hist_go = fn_ty(store, vec![opt_param("delta", num)], void);
    let hist_push = fn_ty(
        store,
        vec![
            param("data", unknown),
            param("unused", str_),
            opt_param("url", str_),
        ],
        void,
    );
    let history_ty = make_nominal_obj(
        store,
        "History",
        vec![
            prop("length", num),
            prop("state", any),
            prop("back", void_fn_0),
            prop("forward", void_fn_0),
            prop("go", hist_go),
            prop("pushState", hist_push),
            prop("replaceState", hist_push),
        ],
    );
    let ce_define = fn_ty(
        store,
        vec![param("name", str_), param("ctor", unknown)],
        void,
    );
    let ce_get = fn_ty(store, vec![param("name", str_)], any);
    let custom_elements_ty = make_nominal_obj(
        store,
        "CustomElementRegistry",
        vec![prop("define", ce_define), prop("get", ce_get)],
    );
    let raf_cb = fn_ty(store, vec![param("time", num)], void);
    let raf_ty = fn_ty(store, vec![param("callback", raf_cb)], num);

    let window_ty = store.object_full(
        vec![
            prop("document", document_ty),
            prop("location", location_ty),
            prop("localStorage", storage_ty),
            prop("sessionStorage", storage_ty),
            prop("navigator", navigator_ty),
            prop("history", history_ty),
            prop("innerWidth", num),
            prop("innerHeight", num),
            prop("outerWidth", num),
            prop("outerHeight", num),
            prop("devicePixelRatio", num),
            prop("fetch", fetch_ty),
            prop("console", console_ty),
            prop("requestAnimationFrame", raf_ty),
            prop("cancelAnimationFrame", clear_timer),
            prop("customElements", custom_elements_ty),
            prop("setTimeout", timer_fn),
            prop("clearTimeout", clear_timer),
            prop("setInterval", timer_fn),
            prop("clearInterval", clear_timer),
            prop("addEventListener", add_event_listener),
            prop("removeEventListener", add_event_listener),
            prop("dispatchEvent", dispatch_event),
        ],
        None,
        Some(nom_window),
    );
    store.set_nominal_instance_ty(nom_window, window_ty);

    if matches!(env, EnvKind::Browser | EnvKind::Universal) {
        globals.insert("window".into(), window_ty);
        globals.insert("self".into(), window_ty);
        globals.insert("document".into(), document_ty);
        globals.insert("location".into(), location_ty);
        globals.insert("localStorage".into(), storage_ty);
        globals.insert("sessionStorage".into(), storage_ty);
        globals.insert("navigator".into(), navigator_ty);
        globals.insert("history".into(), history_ty);
        globals.insert("requestAnimationFrame".into(), raf_ty);
        globals.insert("cancelAnimationFrame".into(), clear_timer);
        globals.insert("customElements".into(), custom_elements_ty);
        globals.insert("innerWidth".into(), num);
        globals.insert("innerHeight".into(), num);
        let dom_ctors: [(&str, TypeId); 15] = [
            ("Node", node_ty),
            ("Element", element_ty),
            ("HTMLElement", html_element_ty),
            ("HTMLInputElement", input_ty),
            ("HTMLButtonElement", button_ty),
            ("HTMLFormElement", form_ty),
            ("HTMLAnchorElement", anchor_ty),
            ("HTMLCanvasElement", canvas_ty),
            ("HTMLDivElement", div_ty),
            ("HTMLSpanElement", span_ty),
            ("HTMLImageElement", img_ty),
            ("HTMLSelectElement", select_ty),
            ("HTMLTextAreaElement", textarea_ty),
            ("Document", document_ty),
            ("Window", window_ty),
        ];
        for (name, ty) in dom_ctors {
            let ctor = fn_ty(store, vec![], ty);
            add_ctor(&mut globals, &mut ctor_instances, name, ctor, ty);
        }
        let storage_ctor = fn_ty(store, vec![], storage_ty);
        add_ctor(
            &mut globals,
            &mut ctor_instances,
            "Storage",
            storage_ctor,
            storage_ty,
        );
        let mouse_ctor = fn_ty(store, vec![param("type", str_)], mouse_event_ty);
        let key_ctor = fn_ty(store, vec![param("type", str_)], keyboard_event_ty);
        let inp_ctor = fn_ty(store, vec![param("type", str_)], input_event_ty);
        add_ctor(
            &mut globals,
            &mut ctor_instances,
            "MouseEvent",
            mouse_ctor,
            mouse_event_ty,
        );
        add_ctor(
            &mut globals,
            &mut ctor_instances,
            "KeyboardEvent",
            key_ctor,
            keyboard_event_ty,
        );
        add_ctor(
            &mut globals,
            &mut ctor_instances,
            "InputEvent",
            inp_ctor,
            input_event_ty,
        );
        let file_reader_ty = store.object(vec![
            prop("result", any),
            prop("readyState", num),
            prop("error", any),
            prop("onload", any),
            prop("onerror", any),
            prop("onprogress", any),
            prop("readAsText", unknown_to_unknown),
            prop("readAsDataURL", unknown_to_unknown),
            prop("readAsArrayBuffer", unknown_to_unknown),
            prop("abort", void_fn_0),
            prop("addEventListener", add_event_listener),
            prop("removeEventListener", add_event_listener),
        ]);
        let file_reader_ctor = fn_ty(store, vec![], file_reader_ty);
        add_ctor(
            &mut globals,
            &mut ctor_instances,
            "FileReader",
            file_reader_ctor,
            file_reader_ty,
        );
        let audio_ctor = fn_ty(store, vec![opt_param("src", str_)], html_element_ty);
        add_ctor(
            &mut globals,
            &mut ctor_instances,
            "Audio",
            audio_ctor,
            html_element_ty,
        );
        let image_ctor = fn_ty(
            store,
            vec![opt_param("width", num), opt_param("height", num)],
            img_ty,
        );
        add_ctor(
            &mut globals,
            &mut ctor_instances,
            "Image",
            image_ctor,
            img_ty,
        );
        let option_ctor = fn_ty(
            store,
            vec![
                opt_param("text", str_),
                opt_param("value", str_),
                opt_param("defaultSelected", bool_),
                opt_param("selected", bool_),
            ],
            html_element_ty,
        );
        add_ctor(
            &mut globals,
            &mut ctor_instances,
            "Option",
            option_ctor,
            html_element_ty,
        );
        let node_list_item = fn_ty(store, vec![param("index", num)], node_ty);
        let node_list_cb = fn_ty(store, vec![param("value", node_ty)], void);
        let node_list_foreach = fn_ty(store, vec![param("cb", node_list_cb)], void);
        let node_list_ty = store.object(vec![
            prop("length", num),
            prop("item", node_list_item),
            prop("forEach", node_list_foreach),
        ]);
        let node_list_ctor = fn_ty(store, vec![], node_list_ty);
        add_ctor(
            &mut globals,
            &mut ctor_instances,
            "NodeList",
            node_list_ctor,
            node_list_ty,
        );
        let html_col_item = fn_ty(store, vec![param("index", num)], elem_or_null);
        let html_col_named = fn_ty(store, vec![param("name", str_)], elem_or_null);
        let html_collection_ty = store.object(vec![
            prop("length", num),
            prop("item", html_col_item),
            prop("namedItem", html_col_named),
        ]);
        let html_collection_ctor = fn_ty(store, vec![], html_collection_ty);
        add_ctor(
            &mut globals,
            &mut ctor_instances,
            "HTMLCollection",
            html_collection_ctor,
            html_collection_ty,
        );
        let dom_token_list_ctor = fn_ty(store, vec![], dom_class_list);
        add_ctor(
            &mut globals,
            &mut ctor_instances,
            "DOMTokenList",
            dom_token_list_ctor,
            dom_class_list,
        );
        let css_style_decl_ctor = fn_ty(store, vec![], dom_style);
        add_ctor(
            &mut globals,
            &mut ctor_instances,
            "CSSStyleDeclaration",
            css_style_decl_ctor,
            dom_style,
        );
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
        globals.insert("require".into(), require_fn);
        globals.insert("module".into(), module_ty);
        globals.insert("exports".into(), any);
        globals.insert("__dirname".into(), str_);
        globals.insert("__filename".into(), str_);
        globals.insert("process".into(), process_ty);
        globals.insert("Buffer".into(), buffer_ctor);
        globals.insert("global".into(), any);
    }

    globals.insert(
        "globalThis".into(),
        match env {
            EnvKind::Browser => window_ty,
            EnvKind::NodeCjs | EnvKind::Universal => any,
        },
    );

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
        Ty::String | Ty::StringLiteral(_) => lookup_string_member(store, prop_name).or_else(|| {
            crate::stdlib_bridge::materialize_stdlib_member(store, "String", prop_name)
        }),
        Ty::RefinedString(sd) => {
            if prop_name == "length" {
                return Some(store.refined_number(sd.len));
            }
            lookup_string_member(store, prop_name).or_else(|| {
                crate::stdlib_bridge::materialize_stdlib_member(store, "String", prop_name)
            })
        }
        Ty::Number | Ty::NumberLiteral(_) | Ty::RefinedNumber(_) => {
            lookup_number_member(store, prop_name).or_else(|| {
                crate::stdlib_bridge::materialize_stdlib_member(store, "Number", prop_name)
            })
        }
        Ty::BigInt | Ty::RefinedBigInt(_) => match prop_name {
            "toString" => Some(fn_ty(
                store,
                vec![opt_param("radix", TypeStore::NUMBER)],
                TypeStore::STRING,
            )),
            "valueOf" => Some(fn_ty(store, vec![], TypeStore::BIGINT)),
            _ => crate::stdlib_bridge::materialize_stdlib_member(store, "BigInt", prop_name),
        },
        Ty::Symbol | Ty::RefinedSymbol(_) => match prop_name {
            "toString" => Some(fn_ty(store, vec![], TypeStore::STRING)),
            "valueOf" => Some(fn_ty(store, vec![], TypeStore::SYMBOL)),
            "description" => Some(store.union([TypeStore::STRING, TypeStore::UNDEFINED])),
            _ => crate::stdlib_bridge::materialize_stdlib_member(store, "Symbol", prop_name),
        },
        Ty::Boolean | Ty::BoolLiteral(_) => lookup_boolean_member(store, prop_name).or_else(|| {
            crate::stdlib_bridge::materialize_stdlib_member(store, "Boolean", prop_name)
        }),
        Ty::Array(elem) => lookup_array_member(store, elem, prop_name)
            .or_else(|| crate::stdlib_bridge::materialize_stdlib_member(store, "Array", prop_name)),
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
            lookup_array_member(store, elem, prop_name).or_else(|| {
                crate::stdlib_bridge::materialize_stdlib_member(store, "Array", prop_name)
            })
        }
        Ty::Promise(inner) => lookup_promise_member(store, inner, prop_name).or_else(|| {
            crate::stdlib_bridge::materialize_stdlib_member(store, "Promise", prop_name)
        }),
        Ty::Map(k, v) => lookup_map_member(store, k, v, prop_name)
            .or_else(|| crate::stdlib_bridge::materialize_stdlib_member(store, "Map", prop_name)),
        Ty::Set(v) => lookup_set_member(store, v, prop_name)
            .or_else(|| crate::stdlib_bridge::materialize_stdlib_member(store, "Set", prop_name)),
        Ty::Object(obj) => {
            if let Some(p) = obj.properties.iter().find(|p| &*p.name == prop_name) {
                return Some(p.ty);
            }
            if let Some(idx_ty) = obj.index_signature {
                return Some(idx_ty);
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
                if let Some(mty) =
                    crate::stdlib_bridge::materialize_stdlib_member(store, &nom_name, prop_name)
                {
                    return Some(mty);
                }
            }
            lookup_object_proto_member(store, prop_name)
        }
        Ty::Function(_) | Ty::Overloaded(_) => match prop_name {
            "length" => Some(store.refined_number(crate::domain::NumDomain::non_negative_int())),
            "name" => Some(TypeStore::STRING),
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

fn store_parent(store: &TypeStore, nom: Option<NominalId>) -> Option<Option<NominalId>> {
    nom.map(|id| store.nominal_parent(id))
}

fn lookup_object_proto_member(store: &mut TypeStore, name: &str) -> Option<TypeId> {
    match name {
        "toString" => Some(fn_ty(store, vec![], TypeStore::STRING)),
        "valueOf" => Some(fn_ty(store, vec![], TypeStore::UNKNOWN)),
        "hasOwnProperty" => Some(fn_ty(
            store,
            vec![param("key", TypeStore::STRING)],
            TypeStore::BOOLEAN,
        )),
        _ => None,
    }
}

fn lookup_string_member(store: &mut TypeStore, name: &str) -> Option<TypeId> {
    let str_ = TypeStore::STRING;
    let num = TypeStore::NUMBER;
    let bool_ = TypeStore::BOOLEAN;
    match name {
        "length" => Some(store.refined_number(crate::domain::NumDomain::non_negative_int())),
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
        "indexOf" | "lastIndexOf" | "charCodeAt" => Some(fn_ty(
            store,
            vec![param("search", str_), opt_param("position", num)],
            num,
        )),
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

fn lookup_number_member(store: &mut TypeStore, name: &str) -> Option<TypeId> {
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

fn lookup_boolean_member(store: &mut TypeStore, name: &str) -> Option<TypeId> {
    match name {
        "toString" => Some(fn_ty(store, vec![], TypeStore::STRING)),
        "valueOf" => Some(fn_ty(store, vec![], TypeStore::BOOLEAN)),
        _ => None,
    }
}

fn lookup_array_member(store: &mut TypeStore, elem: TypeId, name: &str) -> Option<TypeId> {
    let num = TypeStore::NUMBER;
    let str_ = TypeStore::STRING;
    let bool_ = TypeStore::BOOLEAN;
    let void = TypeStore::VOID;
    let arr = store.array(elem);
    match name {
        "length" => Some(store.refined_number(crate::domain::NumDomain::non_negative_int())),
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
                param("value", elem),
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
        "map" | "flatMap" => {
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
        _ => None,
    }
}

fn lookup_promise_member(store: &mut TypeStore, inner: TypeId, name: &str) -> Option<TypeId> {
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

fn lookup_map_member(store: &mut TypeStore, k: TypeId, v: TypeId, name: &str) -> Option<TypeId> {
    let map_ty = store.intern(Ty::Map(k, v));
    match name {
        "size" => Some(store.refined_number(crate::domain::NumDomain::non_negative_int())),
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
                vec![param("value", v), opt_param("key", k)],
                TypeStore::VOID,
            );
            Some(fn_ty(store, vec![param("callback", cb)], TypeStore::VOID))
        }
        _ => None,
    }
}

fn lookup_set_member(store: &mut TypeStore, v: TypeId, name: &str) -> Option<TypeId> {
    let set_ty = store.intern(Ty::Set(v));
    match name {
        "size" => Some(store.refined_number(crate::domain::NumDomain::non_negative_int())),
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

const STRING_MEMBERS: &[&str] = &[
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

const NUMBER_MEMBERS: &[&str] = &[
    "toFixed",
    "toString",
    "toPrecision",
    "toExponential",
    "valueOf",
];

const BOOLEAN_MEMBERS: &[&str] = &["toString", "valueOf"];

const ARRAY_MEMBERS: &[&str] = &[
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
];

const PROMISE_MEMBERS: &[&str] = &["then", "catch", "finally"];
const MAP_MEMBERS: &[&str] = &[
    "size", "get", "set", "has", "delete", "clear", "keys", "values", "entries", "forEach",
];
const SET_MEMBERS: &[&str] = &[
    "size", "add", "has", "delete", "clear", "keys", "values", "entries", "forEach",
];
const FUNCTION_MEMBERS: &[&str] = &["length", "name", "call", "apply", "bind"];
const OBJECT_PROTO_MEMBERS: &[&str] = &["toString", "valueOf", "hasOwnProperty"];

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
        let ty = crate::stdlib_bridge::materialize_stdlib_global(store, &name, env)
            .map_or(TypeStore::UNKNOWN, |(t, _)| t);
        map.insert(name, ty);
    }
    let mut entries: Vec<(Box<str>, TypeId)> = map.into_iter().collect();
    entries.sort_by(|a, b| a.0.cmp(&b.0));
    entries
}

pub fn list_properties(store: &mut TypeStore, ty: TypeId) -> Vec<(Box<str>, TypeId)> {
    let mut out = Vec::new();
    collect_properties(store, ty, &mut out, 0);
    out.sort_by(|a, b| a.0.cmp(&b.0));
    out.dedup_by(|a, b| a.0 == b.0);
    out
}

fn merge_stdlib_props(store: &mut TypeStore, iface_name: &str, out: &mut Vec<(Box<str>, TypeId)>) {
    let existing: std::collections::HashSet<Box<str>> =
        out.iter().map(|(n, _)| n.clone()).collect();
    for (name, ty) in crate::stdlib_bridge::collect_stdlib_properties(store, iface_name) {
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
            for &name in STRING_MEMBERS {
                if let Some(mty) = lookup_string_member(store, name) {
                    out.push((name.into(), mty));
                }
            }
            merge_stdlib_props(store, "String", out);
        }
        Ty::Number | Ty::NumberLiteral(_) | Ty::RefinedNumber(_) => {
            for &name in NUMBER_MEMBERS {
                if let Some(mty) = lookup_number_member(store, name) {
                    out.push((name.into(), mty));
                }
            }
            merge_stdlib_props(store, "Number", out);
        }
        Ty::Boolean | Ty::BoolLiteral(_) => {
            for &name in BOOLEAN_MEMBERS {
                if let Some(mty) = lookup_boolean_member(store, name) {
                    out.push((name.into(), mty));
                }
            }
            merge_stdlib_props(store, "Boolean", out);
        }
        Ty::Array(elem) => {
            for &name in ARRAY_MEMBERS {
                if let Some(mty) = lookup_array_member(store, elem, name) {
                    out.push((name.into(), mty));
                }
            }
            merge_stdlib_props(store, "Array", out);
        }
        Ty::Tuple(items) => {
            let elem = store.union(items);
            for &name in ARRAY_MEMBERS {
                if let Some(mty) = lookup_array_member(store, elem, name) {
                    out.push((name.into(), mty));
                }
            }
            merge_stdlib_props(store, "Array", out);
        }
        Ty::Promise(inner) => {
            for &name in PROMISE_MEMBERS {
                if let Some(mty) = lookup_promise_member(store, inner, name) {
                    out.push((name.into(), mty));
                }
            }
            merge_stdlib_props(store, "Promise", out);
        }
        Ty::Map(k, v) => {
            for &name in MAP_MEMBERS {
                if let Some(mty) = lookup_map_member(store, k, v, name) {
                    out.push((name.into(), mty));
                }
            }
            merge_stdlib_props(store, "Map", out);
        }
        Ty::Set(v) => {
            for &name in SET_MEMBERS {
                if let Some(mty) = lookup_set_member(store, v, name) {
                    out.push((name.into(), mty));
                }
            }
            merge_stdlib_props(store, "Set", out);
        }
        Ty::Object(obj) => {
            for p in &obj.properties {
                out.push((p.name.clone(), p.ty));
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
            for &name in OBJECT_PROTO_MEMBERS {
                if let Some(mty) = lookup_object_proto_member(store, name) {
                    out.push((name.into(), mty));
                }
            }
        }
        Ty::Function(_) | Ty::Overloaded(_) => {
            for &name in FUNCTION_MEMBERS {
                if let Some(mty) = lookup_member_on_type(store, ty, name) {
                    out.push((name.into(), mty));
                }
            }
        }
        _ => {}
    }
}
