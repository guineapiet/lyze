use crate::stdlib_bridge::ensure_stdlib_nominal;
use crate::ty::{CallableTy, FnSig, PropTy, PropVisibility, TypeId, TypeStore};

use super::super::{fn_rest, fn_ty, opt_param, param, prop};
use super::export_entries;

pub(super) fn build_extra_module_entries(
    store: &mut TypeStore,
    name: &str,
) -> Option<Vec<(Box<str>, TypeId)>> {
    let str_ = TypeStore::STRING;
    let num = TypeStore::NUMBER;
    let bool_ = TypeStore::BOOLEAN;
    let void = TypeStore::VOID;
    let unknown = TypeStore::UNKNOWN;
    let any = TypeStore::ANY;
    let obj_any = store.open_object(Vec::new(), None, None);
    let str_or_obj = store.union([obj_any, str_]);

    match name {
        "stream" => {
            let fn_any = fn_rest(store, vec![], any, any);
            let stream_inst = store.object(vec![
                prop("pipe", fn_any),
                prop("on", fn_any),
                prop("once", fn_any),
                prop("off", fn_any),
                prop("emit", fn_any),
                prop("read", fn_any),
                prop("write", fn_any),
                prop("end", fn_any),
                prop("destroy", fn_any),
                prop("pause", fn_any),
                prop("resume", fn_any),
                prop("readable", bool_),
                prop("writable", bool_),
                prop("destroyed", bool_),
            ]);
            let stream_ctor = store.callable(CallableTy {
                call_sigs: vec![],
                ctor_sigs: vec![FnSig::simple(
                    vec![opt_param("options", obj_any)],
                    None,
                    stream_inst,
                )],
                is_abstract_ctor: false,
                static_props: vec![],
                prototype_ty: Some(stream_inst),
                nominal: None,
                open: true,
            });
            let pipeline = fn_rest(store, vec![], any, any);
            let void_fn = fn_ty(store, vec![], void);
            let finished = fn_ty(
                store,
                vec![
                    param("stream", obj_any),
                    opt_param("optionsOrCallback", unknown),
                    opt_param("callback", unknown),
                ],
                void_fn,
            );
            let default_obj = store.object(vec![
                prop("Readable", stream_ctor),
                prop("Writable", stream_ctor),
                prop("Duplex", stream_ctor),
                prop("Transform", stream_ctor),
                prop("PassThrough", stream_ctor),
                prop("Stream", stream_ctor),
                prop("pipeline", pipeline),
                prop("finished", finished),
            ]);
            Some(export_entries(vec![
                ("Readable", stream_ctor),
                ("Writable", stream_ctor),
                ("Duplex", stream_ctor),
                ("Transform", stream_ctor),
                ("PassThrough", stream_ctor),
                ("Stream", stream_ctor),
                ("pipeline", pipeline),
                ("finished", finished),
                ("default", default_obj),
            ]))
        }
        "stream/promises" => {
            let p_void = store.promise(void);
            let pipeline = fn_rest(store, vec![], any, p_void);
            let finished = fn_ty(
                store,
                vec![param("stream", obj_any), opt_param("options", obj_any)],
                p_void,
            );
            let default_obj =
                store.object(vec![prop("pipeline", pipeline), prop("finished", finished)]);
            Some(export_entries(vec![
                ("pipeline", pipeline),
                ("finished", finished),
                ("default", default_obj),
            ]))
        }
        "timers" => {
            let cb = fn_rest(store, vec![], any, void);
            let set_timeout = fn_rest(
                store,
                vec![param("callback", cb), opt_param("delay", num)],
                any,
                any,
            );
            let set_immediate = fn_rest(store, vec![param("callback", cb)], any, any);
            let clear_fn = fn_ty(store, vec![opt_param("timeout", unknown)], void);
            let default_obj = store.object(vec![
                prop("setTimeout", set_timeout),
                prop("setInterval", set_timeout),
                prop("setImmediate", set_immediate),
                prop("clearTimeout", clear_fn),
                prop("clearInterval", clear_fn),
                prop("clearImmediate", clear_fn),
            ]);
            Some(export_entries(vec![
                ("setTimeout", set_timeout),
                ("setInterval", set_timeout),
                ("setImmediate", set_immediate),
                ("clearTimeout", clear_fn),
                ("clearInterval", clear_fn),
                ("clearImmediate", clear_fn),
                ("default", default_obj),
            ]))
        }
        "timers/promises" => {
            let abort_signal = ensure_stdlib_nominal(store, "AbortSignal");
            let sig_opt = store.union([abort_signal, TypeStore::UNDEFINED]);
            let bool_opt = store.union([bool_, TypeStore::UNDEFINED]);
            let timer_opts = store.object(vec![
                PropTy {
                    name: "signal".into(),
                    ty: sig_opt,
                    optional: true,
                    readonly: false,
                    visibility: PropVisibility::Public,
                },
                PropTy {
                    name: "ref".into(),
                    ty: bool_opt,
                    optional: true,
                    readonly: false,
                    visibility: PropVisibility::Public,
                },
            ]);
            let p_any = store.promise(any);
            let async_iter_any = store.make_async_iterable_iterator(any);
            let set_timeout = fn_ty(
                store,
                vec![
                    opt_param("delay", num),
                    opt_param("value", unknown),
                    opt_param("options", timer_opts),
                ],
                p_any,
            );
            let set_immediate = fn_ty(
                store,
                vec![
                    opt_param("value", unknown),
                    opt_param("options", timer_opts),
                ],
                p_any,
            );
            let set_interval = fn_ty(
                store,
                vec![
                    opt_param("delay", num),
                    opt_param("value", unknown),
                    opt_param("options", timer_opts),
                ],
                async_iter_any,
            );
            let default_obj = store.object(vec![
                prop("setTimeout", set_timeout),
                prop("setImmediate", set_immediate),
                prop("setInterval", set_interval),
            ]);
            Some(export_entries(vec![
                ("setTimeout", set_timeout),
                ("setImmediate", set_immediate),
                ("setInterval", set_interval),
                ("default", default_obj),
            ]))
        }
        "vm" => {
            let run_in_ctx = fn_ty(
                store,
                vec![
                    param("code", str_),
                    param("contextifiedObject", obj_any),
                    opt_param("options", str_or_obj),
                ],
                any,
            );
            let run_in_new_ctx = fn_ty(
                store,
                vec![
                    param("code", str_),
                    opt_param("sandbox", obj_any),
                    opt_param("options", str_or_obj),
                ],
                any,
            );
            let run_in_this_ctx = fn_ty(
                store,
                vec![param("code", str_), opt_param("options", str_or_obj)],
                any,
            );
            let create_ctx = fn_ty(
                store,
                vec![opt_param("sandbox", obj_any), opt_param("options", obj_any)],
                obj_any,
            );
            let is_ctx = fn_ty(store, vec![param("sandbox", obj_any)], bool_);
            let script_run_ctx = fn_ty(
                store,
                vec![
                    param("contextifiedObject", obj_any),
                    opt_param("options", obj_any),
                ],
                any,
            );
            let script_run_new = fn_ty(
                store,
                vec![opt_param("sandbox", obj_any), opt_param("options", obj_any)],
                any,
            );
            let script_run_this = fn_ty(store, vec![opt_param("options", obj_any)], any);
            let script_inst = store.object(vec![
                prop("runInContext", script_run_ctx),
                prop("runInNewContext", script_run_new),
                prop("runInThisContext", script_run_this),
            ]);
            let script_ctor = store.callable(CallableTy {
                call_sigs: vec![],
                ctor_sigs: vec![FnSig::simple(
                    vec![param("code", str_), opt_param("options", str_or_obj)],
                    None,
                    script_inst,
                )],
                is_abstract_ctor: false,
                static_props: vec![],
                prototype_ty: Some(script_inst),
                nominal: None,
                open: false,
            });
            let default_obj = store.object(vec![
                prop("Script", script_ctor),
                prop("createContext", create_ctx),
                prop("runInContext", run_in_ctx),
                prop("runInNewContext", run_in_new_ctx),
                prop("runInThisContext", run_in_this_ctx),
                prop("isContext", is_ctx),
            ]);
            Some(export_entries(vec![
                ("Script", script_ctor),
                ("createContext", create_ctx),
                ("runInContext", run_in_ctx),
                ("runInNewContext", run_in_new_ctx),
                ("runInThisContext", run_in_this_ctx),
                ("isContext", is_ctx),
                ("default", default_obj),
            ]))
        }
        _ => None,
    }
}
