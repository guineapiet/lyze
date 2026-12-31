use crate::stdlib_bridge::ensure_stdlib_nominal;
use crate::ty::{CallableTy, FnSig, PropTy, PropVisibility, TypeId, TypeStore};

use super::super::{EnvKind, fn_rest, fn_ty, opt_param, param, populate_builtins, prop};
use super::{build_buffer_instance_ty, export_entries};

pub(super) fn build_core_module_entries(
    store: &mut TypeStore,
    name: &str,
) -> Option<Vec<(Box<str>, TypeId)>> {
    let str_ = TypeStore::STRING;
    let num = TypeStore::NUMBER;
    let bool_ = TypeStore::BOOLEAN;
    let void = TypeStore::VOID;
    let unknown = TypeStore::UNKNOWN;
    let any = TypeStore::ANY;
    let str_arr = store.array(str_);
    match name {
        "path" => {
            let join_fn = fn_rest(store, vec![], str_, str_);
            let str_1 = fn_ty(store, vec![param("p", str_)], str_);
            let basename_fn = fn_ty(
                store,
                vec![param("p", str_), opt_param("suffix", str_)],
                str_,
            );
            let relative_fn = fn_ty(store, vec![param("from", str_), param("to", str_)], str_);
            let is_abs = fn_ty(store, vec![param("p", str_)], bool_);
            let parsed = store.object(vec![
                prop("root", str_),
                prop("dir", str_),
                prop("base", str_),
                prop("ext", str_),
                prop("name", str_),
            ]);
            let parse_fn = fn_ty(store, vec![param("p", str_)], parsed);
            let format_fn = fn_ty(store, vec![param("pathObject", unknown)], str_);
            let mut props = vec![
                prop("join", join_fn),
                prop("resolve", join_fn),
                prop("dirname", str_1),
                prop("basename", basename_fn),
                prop("extname", str_1),
                prop("relative", relative_fn),
                prop("normalize", str_1),
                prop("isAbsolute", is_abs),
                prop("parse", parse_fn),
                prop("format", format_fn),
                prop("sep", str_),
                prop("delimiter", str_),
            ];
            let sub = store.object(props.clone());
            props.push(prop("posix", sub));
            props.push(prop("win32", sub));
            let default_obj = store.object(props);
            Some(export_entries(vec![
                ("join", join_fn),
                ("resolve", join_fn),
                ("dirname", str_1),
                ("basename", basename_fn),
                ("extname", str_1),
                ("relative", relative_fn),
                ("normalize", str_1),
                ("isAbsolute", is_abs),
                ("parse", parse_fn),
                ("format", format_fn),
                ("sep", str_),
                ("delimiter", str_),
                ("posix", sub),
                ("win32", sub),
                ("default", default_obj),
            ]))
        }
        "url" => {
            let url_inst = ensure_stdlib_nominal(store, "URL");
            let url_params_inst = ensure_stdlib_nominal(store, "URLSearchParams");
            let url_or_str = store.union([str_, url_inst]);
            let file_url_to_path = fn_ty(store, vec![param("url", url_or_str)], str_);
            let path_to_file_url = fn_ty(store, vec![param("path", str_)], url_inst);
            let url_ctor = store.callable(CallableTy {
                call_sigs: vec![],
                ctor_sigs: vec![FnSig::simple(
                    vec![param("url", str_), opt_param("base", url_or_str)],
                    None,
                    url_inst,
                )],
                is_abstract_ctor: false,
                static_props: vec![],
                prototype_ty: None,
                nominal: None,
                open: false,
            });
            let params_ctor = store.callable(CallableTy {
                call_sigs: vec![],
                ctor_sigs: vec![FnSig::simple(
                    vec![opt_param("init", unknown)],
                    None,
                    url_params_inst,
                )],
                is_abstract_ctor: false,
                static_props: vec![],
                prototype_ty: None,
                nominal: None,
                open: false,
            });
            let default_obj = store.object(vec![
                prop("fileURLToPath", file_url_to_path),
                prop("pathToFileURL", path_to_file_url),
                prop("URL", url_ctor),
                prop("URLSearchParams", params_ctor),
            ]);
            Some(export_entries(vec![
                ("fileURLToPath", file_url_to_path),
                ("pathToFileURL", path_to_file_url),
                ("URL", url_ctor),
                ("URLSearchParams", params_ctor),
                ("default", default_obj),
            ]))
        }
        "assert" | "assert/strict" => {
            let assert_1 = fn_ty(
                store,
                vec![param("value", unknown), opt_param("message", unknown)],
                void,
            );
            let assert_2 = fn_ty(
                store,
                vec![
                    param("actual", unknown),
                    param("expected", unknown),
                    opt_param("message", unknown),
                ],
                void,
            );
            let assert_fn_msg = fn_ty(
                store,
                vec![
                    param("block", unknown),
                    opt_param("error", unknown),
                    opt_param("message", unknown),
                ],
                void,
            );
            let p_void = store.promise(void);
            let assert_async = fn_ty(
                store,
                vec![
                    param("asyncFn", unknown),
                    opt_param("error", unknown),
                    opt_param("message", unknown),
                ],
                p_void,
            );
            let fail_fn = fn_ty(store, vec![opt_param("message", unknown)], TypeStore::NEVER);
            let match_fn = fn_ty(
                store,
                vec![
                    param("value", str_),
                    param("regexp", unknown),
                    opt_param("message", unknown),
                ],
                void,
            );
            let if_err = fn_ty(store, vec![param("value", unknown)], void);
            let static_props = vec![
                prop("ok", assert_1),
                prop("equal", assert_2),
                prop("strictEqual", assert_2),
                prop("notEqual", assert_2),
                prop("notStrictEqual", assert_2),
                prop("deepEqual", assert_2),
                prop("deepStrictEqual", assert_2),
                prop("notDeepEqual", assert_2),
                prop("throws", assert_fn_msg),
                prop("rejects", assert_async),
                prop("doesNotThrow", assert_fn_msg),
                prop("doesNotReject", assert_async),
                prop("fail", fail_fn),
                prop("match", match_fn),
                prop("doesNotMatch", match_fn),
                prop("ifError", if_err),
            ];
            let default_callable = store.callable(CallableTy {
                call_sigs: vec![FnSig::simple(
                    vec![param("value", unknown), opt_param("message", unknown)],
                    None,
                    void,
                )],
                ctor_sigs: vec![],
                is_abstract_ctor: false,
                static_props,
                prototype_ty: None,
                nominal: None,
                open: false,
            });
            Some(export_entries(vec![
                ("ok", assert_1),
                ("equal", assert_2),
                ("strictEqual", assert_2),
                ("notEqual", assert_2),
                ("notStrictEqual", assert_2),
                ("deepEqual", assert_2),
                ("deepStrictEqual", assert_2),
                ("notDeepEqual", assert_2),
                ("throws", assert_fn_msg),
                ("rejects", assert_async),
                ("doesNotThrow", assert_fn_msg),
                ("doesNotReject", assert_async),
                ("fail", fail_fn),
                ("match", match_fn),
                ("doesNotMatch", match_fn),
                ("ifError", if_err),
                ("default", default_callable),
            ]))
        }
        "child_process" => {
            let obj_any = store.open_object(Vec::new(), None, None);
            let event_name = store.union([str_, TypeStore::SYMBOL]);
            let listener_fn = fn_rest(store, vec![], any, void);
            let cp_on = fn_ty(
                store,
                vec![param("event", event_name), param("listener", listener_fn)],
                any,
            );
            let cp_emit = fn_rest(store, vec![param("event", event_name)], unknown, bool_);
            let str_or_num = store.union([str_, num]);
            let cp_kill = fn_ty(store, vec![opt_param("signal", str_or_num)], bool_);
            let num_or_undef = store.union([num, TypeStore::UNDEFINED]);
            let num_or_null = store.union([num, TypeStore::NULL]);
            let str_or_null = store.union([str_, TypeStore::NULL]);
            let child_proc = store.object(vec![
                prop("pid", num_or_undef),
                prop("stdin", any),
                prop("stdout", any),
                prop("stderr", any),
                prop("killed", bool_),
                prop("exitCode", num_or_null),
                prop("kill", cp_kill),
                prop("on", cp_on),
                prop("once", cp_on),
                prop("off", cp_on),
                prop("emit", cp_emit),
            ]);
            let spawn_fn = store.overloaded(vec![
                FnSig::simple(
                    vec![
                        param("command", str_),
                        param("args", str_arr),
                        opt_param("options", obj_any),
                    ],
                    None,
                    child_proc,
                ),
                FnSig::simple(
                    vec![param("command", str_), opt_param("options", obj_any)],
                    None,
                    child_proc,
                ),
            ]);
            let spawn_sync_ret = store.object(vec![
                prop("pid", num),
                prop("output", any),
                prop("stdout", any),
                prop("stderr", any),
                prop("status", num_or_null),
                prop("signal", str_or_null),
                prop("error", any),
            ]);
            let spawn_sync_fn = store.overloaded(vec![
                FnSig::simple(
                    vec![
                        param("command", str_),
                        param("args", str_arr),
                        opt_param("options", obj_any),
                    ],
                    None,
                    spawn_sync_ret,
                ),
                FnSig::simple(
                    vec![param("command", str_), opt_param("options", obj_any)],
                    None,
                    spawn_sync_ret,
                ),
            ]);
            let exec_fn = fn_ty(
                store,
                vec![
                    param("command", str_),
                    opt_param("options", unknown),
                    opt_param("callback", unknown),
                ],
                child_proc,
            );
            let exec_sync = fn_ty(
                store,
                vec![param("command", str_), opt_param("options", unknown)],
                any,
            );
            let default_obj = store.object(vec![
                prop("spawn", spawn_fn),
                prop("exec", exec_fn),
                prop("execFile", spawn_fn),
                prop("execSync", exec_sync),
                prop("spawnSync", spawn_sync_fn),
                prop("fork", spawn_fn),
            ]);
            Some(export_entries(vec![
                ("spawn", spawn_fn),
                ("exec", exec_fn),
                ("execFile", spawn_fn),
                ("execSync", exec_sync),
                ("spawnSync", spawn_sync_fn),
                ("fork", spawn_fn),
                ("default", default_obj),
            ]))
        }
        "events" => {
            let event_name = store.union([str_, TypeStore::SYMBOL]);
            let listener_fn = fn_rest(store, vec![], any, void);
            let ee_on = fn_ty(
                store,
                vec![param("event", event_name), param("listener", listener_fn)],
                any,
            );
            let ee_emit = fn_rest(store, vec![param("event", event_name)], unknown, bool_);
            let ee_clear = fn_ty(store, vec![opt_param("event", event_name)], any);
            let ee_count = fn_ty(store, vec![param("event", event_name)], num);
            let ee_inst = store.object(vec![
                prop("on", ee_on),
                prop("once", ee_on),
                prop("off", ee_on),
                prop("emit", ee_emit),
                prop("addListener", ee_on),
                prop("removeListener", ee_on),
                prop("removeAllListeners", ee_clear),
                prop("listenerCount", ee_count),
            ]);
            let p_any = store.promise(any);
            let static_once = fn_ty(
                store,
                vec![param("emitter", unknown), param("eventName", unknown)],
                p_any,
            );
            let static_on = fn_ty(
                store,
                vec![param("emitter", unknown), param("eventName", unknown)],
                any,
            );
            let static_listener_count = fn_ty(
                store,
                vec![param("emitter", unknown), param("eventName", unknown)],
                num,
            );
            let any_arr = store.array(any);
            let static_get_listeners = fn_ty(
                store,
                vec![param("emitter", unknown), param("eventName", unknown)],
                any_arr,
            );
            let ee_base_props = vec![
                prop("once", static_once),
                prop("on", static_on),
                prop("listenerCount", static_listener_count),
                prop("getEventListeners", static_get_listeners),
                prop("defaultMaxListeners", num),
                prop("captureRejectionSymbol", TypeStore::SYMBOL),
                prop("errorMonitor", TypeStore::SYMBOL),
            ];
            let ee_self = store.callable(CallableTy {
                call_sigs: vec![],
                ctor_sigs: vec![FnSig::simple(vec![], None, ee_inst)],
                is_abstract_ctor: false,
                static_props: ee_base_props.clone(),
                prototype_ty: Some(ee_inst),
                nominal: None,
                open: true,
            });
            let mut static_props = ee_base_props;
            static_props.push(prop("EventEmitter", ee_self));
            let ee_ctor = store.callable(CallableTy {
                call_sigs: vec![],
                ctor_sigs: vec![FnSig::simple(vec![], None, ee_inst)],
                is_abstract_ctor: false,
                static_props,
                prototype_ty: Some(ee_inst),
                nominal: None,
                open: true,
            });
            Some(export_entries(vec![
                ("EventEmitter", ee_ctor),
                ("default", ee_ctor),
            ]))
        }
        "os" => {
            let str_0 = fn_ty(store, vec![], str_);
            let num_0 = fn_ty(store, vec![], num);
            let any_arr = store.array(any);
            let cpus = fn_ty(store, vec![], any_arr);
            let default_obj = store.object(vec![
                prop("platform", str_0),
                prop("arch", str_0),
                prop("cpus", cpus),
                prop("homedir", str_0),
                prop("tmpdir", str_0),
                prop("EOL", str_),
                prop("totalmem", num_0),
                prop("freemem", num_0),
            ]);
            Some(export_entries(vec![
                ("platform", str_0),
                ("arch", str_0),
                ("cpus", cpus),
                ("homedir", str_0),
                ("tmpdir", str_0),
                ("EOL", str_),
                ("totalmem", num_0),
                ("freemem", num_0),
                ("default", default_obj),
            ]))
        }
        "util" => {
            let any_fn = fn_rest(store, vec![], any, any);
            let p_any = store.promise(any);
            let promisified = fn_rest(store, vec![], any, p_any);
            let promisify = fn_ty(store, vec![param("fn", any_fn)], promisified);
            let inspect = fn_ty(
                store,
                vec![param("object", unknown), opt_param("options", unknown)],
                str_,
            );
            let format = fn_rest(store, vec![opt_param("format", unknown)], unknown, str_);
            let enc_inst = ensure_stdlib_nominal(store, "TextEncoder");
            let dec_inst = ensure_stdlib_nominal(store, "TextDecoder");
            let enc_ctor = store.callable(CallableTy {
                call_sigs: vec![],
                ctor_sigs: vec![FnSig::simple(vec![], None, enc_inst)],
                is_abstract_ctor: false,
                static_props: vec![],
                prototype_ty: None,
                nominal: None,
                open: false,
            });
            let dec_ctor = store.callable(CallableTy {
                call_sigs: vec![],
                ctor_sigs: vec![FnSig::simple(
                    vec![opt_param("label", str_), opt_param("options", unknown)],
                    None,
                    dec_inst,
                )],
                is_abstract_ctor: false,
                static_props: vec![],
                prototype_ty: None,
                nominal: None,
                open: false,
            });
            let default_obj = store.object(vec![
                prop("promisify", promisify),
                prop("inspect", inspect),
                prop("format", format),
                prop("TextEncoder", enc_ctor),
                prop("TextDecoder", dec_ctor),
            ]);
            Some(export_entries(vec![
                ("promisify", promisify),
                ("inspect", inspect),
                ("format", format),
                ("TextEncoder", enc_ctor),
                ("TextDecoder", dec_ctor),
                ("default", default_obj),
            ]))
        }
        "crypto" => {
            let uint8_ty = ensure_stdlib_nominal(store, "Uint8Array");
            let buf_ty = build_buffer_instance_ty(store, uint8_ty, num, str_, bool_);
            let uuid = fn_ty(store, vec![], str_);
            let rand_bytes = fn_ty(store, vec![param("size", num)], buf_ty);
            let digest_fn = fn_ty(store, vec![opt_param("encoding", str_)], any);
            let hash_obj = store.object(vec![
                PropTy {
                    name: "update".into(),
                    ty: any,
                    optional: false,
                    readonly: false,
                    visibility: PropVisibility::Public,
                },
                prop("digest", digest_fn),
            ]);
            let create_hash = fn_ty(store, vec![param("algorithm", str_)], hash_obj);
            let create_hmac = fn_ty(
                store,
                vec![param("algorithm", str_), param("key", unknown)],
                hash_obj,
            );
            let timing_safe = fn_ty(
                store,
                vec![param("a", uint8_ty), param("b", uint8_ty)],
                bool_,
            );
            let default_obj = store.object(vec![
                prop("randomUUID", uuid),
                prop("randomBytes", rand_bytes),
                prop("createHash", create_hash),
                prop("createHmac", create_hmac),
                prop("timingSafeEqual", timing_safe),
            ]);
            Some(export_entries(vec![
                ("randomUUID", uuid),
                ("randomBytes", rand_bytes),
                ("createHash", create_hash),
                ("createHmac", create_hmac),
                ("timingSafeEqual", timing_safe),
                ("default", default_obj),
            ]))
        }
        "buffer" => {
            let uint8_ty = ensure_stdlib_nominal(store, "Uint8Array");
            let uint8_arr = store.array(uint8_ty);
            let buf_ty = build_buffer_instance_ty(store, uint8_ty, num, str_, bool_);
            let buf_from = fn_ty(
                store,
                vec![param("data", unknown), opt_param("encoding", str_)],
                buf_ty,
            );
            let buf_alloc = fn_ty(
                store,
                vec![
                    param("size", num),
                    opt_param("fill", unknown),
                    opt_param("encoding", str_),
                ],
                buf_ty,
            );
            let buf_alloc_unsafe = fn_ty(store, vec![param("size", num)], buf_ty);
            let buf_concat = fn_ty(
                store,
                vec![param("list", uint8_arr), opt_param("totalLength", num)],
                buf_ty,
            );
            let buf_byte_len = fn_ty(
                store,
                vec![param("string", unknown), opt_param("encoding", str_)],
                num,
            );
            let buf_is_enc = fn_ty(store, vec![param("encoding", str_)], bool_);
            let buf_cmp = fn_ty(
                store,
                vec![param("buf1", uint8_ty), param("buf2", uint8_ty)],
                num,
            );
            let buf_is_buf = fn_ty(store, vec![param("obj", unknown)], bool_);
            let buf_ctor = store.object(vec![
                prop("from", buf_from),
                prop("alloc", buf_alloc),
                prop("allocUnsafe", buf_alloc_unsafe),
                prop("allocUnsafeSlow", buf_alloc_unsafe),
                prop("concat", buf_concat),
                prop("byteLength", buf_byte_len),
                prop("isEncoding", buf_is_enc),
                prop("compare", buf_cmp),
                prop("isBuffer", buf_is_buf),
            ]);
            let default_obj = store.object(vec![prop("Buffer", buf_ctor)]);
            Some(export_entries(vec![
                ("Buffer", buf_ctor),
                ("default", default_obj),
            ]))
        }
        "process" => {
            let builtins = populate_builtins(store, EnvKind::NodeCjs);
            let proc_ty = builtins.globals.get("process").copied().unwrap_or(any);
            Some(export_entries(vec![("default", proc_ty)]))
        }
        "test" => {
            let p_void = store.promise(void);
            let test_fn = fn_ty(
                store,
                vec![
                    param("name", str_),
                    opt_param("optionsOrFn", unknown),
                    opt_param("fn", unknown),
                ],
                p_void,
            );
            let hook_fn = fn_ty(
                store,
                vec![param("fn", unknown), opt_param("options", unknown)],
                void,
            );
            let default_obj = store.object(vec![
                prop("test", test_fn),
                prop("describe", test_fn),
                prop("it", test_fn),
                prop("before", hook_fn),
                prop("after", hook_fn),
                prop("beforeEach", hook_fn),
                prop("afterEach", hook_fn),
            ]);
            Some(export_entries(vec![
                ("test", test_fn),
                ("describe", test_fn),
                ("it", test_fn),
                ("before", hook_fn),
                ("after", hook_fn),
                ("beforeEach", hook_fn),
                ("afterEach", hook_fn),
                ("default", default_obj),
            ]))
        }
        _ => None,
    }
}
