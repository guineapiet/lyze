use crate::stdlib_bridge::ensure_stdlib_nominal;
use crate::ty::{
    CallableTy, ExportedNamespace, FnSig, PropTy, PropVisibility, Ty, TypeId, TypeStore, export_ty,
};

use super::{fn_rest, fn_ty, opt_param, param, prop};

pub(super) fn build_buffer_instance_ty(
    store: &mut TypeStore,
    uint8_ty: TypeId,
    num: TypeId,
    str_: TypeId,
    bool_: TypeId,
) -> TypeId {
    let uint8_nom = match store.get(uint8_ty) {
        Ty::Object(o) => o.nominal,
        _ => None,
    };
    let byte_ty = store.refined_number(crate::ty::int_range(0, 255));
    let buf_nom = store.new_stdlib_nominal("Buffer", uint8_nom);
    let buf_ty = store.object_full(vec![], None, Some(buf_nom));
    let to_str = fn_ty(
        store,
        vec![
            opt_param("encoding", str_),
            opt_param("start", num),
            opt_param("end", num),
        ],
        str_,
    );
    let write_fn = fn_ty(
        store,
        vec![
            param("string", str_),
            opt_param("offset", num),
            opt_param("length", num),
            opt_param("encoding", str_),
        ],
        num,
    );
    let equals_fn = fn_ty(store, vec![param("other", uint8_ty)], bool_);
    let slice_fn = fn_ty(
        store,
        vec![opt_param("start", num), opt_param("end", num)],
        buf_ty,
    );
    let copy_fn = fn_ty(
        store,
        vec![
            param("target", uint8_ty),
            opt_param("targetStart", num),
            opt_param("sourceStart", num),
            opt_param("sourceEnd", num),
        ],
        num,
    );
    let read_fn = fn_ty(store, vec![opt_param("offset", num)], num);
    let write_uint = fn_ty(
        store,
        vec![param("value", num), opt_param("offset", num)],
        num,
    );
    let num_arr = store.array(num);
    let json_obj = store.object(vec![prop("type", str_), prop("data", num_arr)]);
    let to_json = fn_ty(store, vec![], json_obj);
    let search_val = store.union([str_, num, uint8_ty]);
    let index_of = fn_ty(
        store,
        vec![
            param("value", search_val),
            opt_param("byteOffset", num),
            opt_param("encoding", str_),
        ],
        num,
    );
    let includes_fn = fn_ty(
        store,
        vec![
            param("value", search_val),
            opt_param("byteOffset", num),
            opt_param("encoding", str_),
        ],
        bool_,
    );
    let num_or_undef = store.union([num, TypeStore::UNDEFINED]);
    let at_fn = fn_ty(store, vec![param("index", num)], num_or_undef);
    let fill_fn = fn_ty(
        store,
        vec![
            param("value", search_val),
            opt_param("offset", num),
            opt_param("end", num),
            opt_param("encoding", str_),
        ],
        buf_ty,
    );
    let set_fn = fn_ty(
        store,
        vec![param("array", uint8_ty), opt_param("offset", num)],
        TypeStore::VOID,
    );
    let reverse_fn = fn_ty(store, vec![], buf_ty);
    let join_fn = fn_ty(store, vec![opt_param("separator", str_)], str_);
    let props = vec![
        prop("length", num),
        prop("byteLength", num),
        prop("byteOffset", num),
        prop("toString", to_str),
        prop("write", write_fn),
        prop("equals", equals_fn),
        prop("subarray", slice_fn),
        prop("slice", slice_fn),
        prop("copy", copy_fn),
        prop("indexOf", index_of),
        prop("lastIndexOf", index_of),
        prop("includes", includes_fn),
        prop("at", at_fn),
        prop("fill", fill_fn),
        prop("set", set_fn),
        prop("reverse", reverse_fn),
        prop("join", join_fn),
        prop("readUInt8", read_fn),
        prop("readUInt16BE", read_fn),
        prop("readUInt16LE", read_fn),
        prop("readUInt32BE", read_fn),
        prop("readUInt32LE", read_fn),
        prop("writeUInt8", write_uint),
        prop("writeUInt32BE", write_uint),
        prop("toJSON", to_json),
    ];
    let obj_ty = store.intern(Ty::Object(crate::ty::ObjectTy {
        properties: props,
        string_index: None,
        number_index: Some(byte_ty),
        nominal: Some(buf_nom),
        open: false,
        init_fields: Vec::new(),
    }));
    store.set_nominal_instance_ty(buf_nom, obj_ty);
    obj_ty
}

pub fn is_node_builtin_specifier(spec: &str) -> bool {
    let name = spec.strip_prefix("node:").unwrap_or(spec);
    matches!(
        name,
        "fs" | "fs/promises"
            | "path"
            | "url"
            | "assert"
            | "assert/strict"
            | "child_process"
            | "events"
            | "os"
            | "util"
            | "crypto"
            | "buffer"
            | "process"
            | "test"
    )
}

pub fn node_builtin_exports(spec: &str) -> Option<ExportedNamespace> {
    let name = spec.strip_prefix("node:").unwrap_or(spec);
    let mut store = TypeStore::new();
    let entries = build_node_module_entries(&mut store, name)?;
    let mut list: Vec<(Box<str>, std::sync::Arc<crate::ty::ExportedTy>)> = entries
        .into_iter()
        .map(|(k, ty)| (k, std::sync::Arc::new(export_ty(&store, ty))))
        .collect();
    list.sort_by(|a, b| a.0.cmp(&b.0));
    list.dedup_by(|a, b| a.0 == b.0);
    Some(std::sync::Arc::from(list))
}

fn export_entries(entries: Vec<(&str, TypeId)>) -> Vec<(Box<str>, TypeId)> {
    entries.into_iter().map(|(k, v)| (k.into(), v)).collect()
}

fn build_fs_promises_entries(store: &mut TypeStore) -> Vec<(Box<str>, TypeId)> {
    let str_ = TypeStore::STRING;
    let num = TypeStore::NUMBER;
    let bool_ = TypeStore::BOOLEAN;
    let void = TypeStore::VOID;
    let unknown = TypeStore::UNKNOWN;
    let any = TypeStore::ANY;
    let uint8_ty = ensure_stdlib_nominal(store, "Uint8Array");
    let buf_ty = build_buffer_instance_ty(store, uint8_ty, num, str_, bool_);
    let p_str = store.promise(str_);
    let p_buf = store.promise(buf_ty);
    let p_void = store.promise(void);
    let str_arr = store.array(str_);
    let p_str_arr = store.promise(str_arr);
    let bool_fn = fn_ty(store, vec![], bool_);
    let dirent_ty = store.object(vec![
        prop("name", str_),
        prop("isFile", bool_fn),
        prop("isDirectory", bool_fn),
        prop("isSymbolicLink", bool_fn),
    ]);
    let dirent_arr = store.array(dirent_ty);
    let p_dirent_arr = store.promise(dirent_arr);
    let enc_opts = store.object(vec![prop("encoding", str_)]);
    let enc_or_opts = store.union([str_, enc_opts]);
    let true_lit = store.bool_lit(true);
    let with_types_opts = store.object(vec![prop("withFileTypes", true_lit)]);
    let read_file_str = FnSig::simple(
        vec![param("path", unknown), param("encoding", enc_or_opts)],
        None,
        p_str,
    );
    let read_file_buf = FnSig::simple(
        vec![param("path", unknown), opt_param("options", unknown)],
        None,
        p_buf,
    );
    let read_file = store.overloaded(vec![read_file_str, read_file_buf]);
    let readdir_dirent = FnSig::simple(
        vec![param("path", unknown), param("options", with_types_opts)],
        None,
        p_dirent_arr,
    );
    let readdir_str = FnSig::simple(
        vec![param("path", unknown), opt_param("options", unknown)],
        None,
        p_str_arr,
    );
    let readdir = store.overloaded(vec![readdir_dirent, readdir_str]);
    let write_file = fn_ty(
        store,
        vec![
            param("path", unknown),
            param("data", unknown),
            opt_param("options", unknown),
        ],
        p_void,
    );
    let str_or_undef = store.union([str_, TypeStore::UNDEFINED]);
    let p_str_or_undef = store.promise(str_or_undef);
    let mkdir = fn_ty(
        store,
        vec![param("path", unknown), opt_param("options", unknown)],
        p_str_or_undef,
    );
    let rm_fn = fn_ty(
        store,
        vec![param("path", unknown), opt_param("options", unknown)],
        p_void,
    );
    let stat_ty = store.object(vec![
        prop("size", num),
        prop("mtimeMs", num),
        prop("isFile", bool_fn),
        prop("isDirectory", bool_fn),
        prop("isSymbolicLink", bool_fn),
    ]);
    let p_stat = store.promise(stat_ty);
    let stat_fn = fn_ty(
        store,
        vec![param("path", unknown), opt_param("options", unknown)],
        p_stat,
    );
    let copy_or_rename = fn_ty(
        store,
        vec![param("src", unknown), param("dest", unknown)],
        p_void,
    );
    let realpath = fn_ty(
        store,
        vec![param("path", unknown), opt_param("options", unknown)],
        p_str,
    );
    let default_obj = store.object(vec![
        prop("readFile", read_file),
        prop("writeFile", write_file),
        prop("appendFile", write_file),
        prop("readdir", readdir),
        prop("mkdir", mkdir),
        prop("rm", rm_fn),
        prop("rmdir", rm_fn),
        prop("unlink", rm_fn),
        prop("stat", stat_fn),
        prop("lstat", stat_fn),
        prop("access", rm_fn),
        prop("copyFile", copy_or_rename),
        prop("rename", copy_or_rename),
        prop("realpath", realpath),
        prop("mkdtemp", realpath),
    ]);
    let _ = any;
    export_entries(vec![
        ("readFile", read_file),
        ("writeFile", write_file),
        ("appendFile", write_file),
        ("readdir", readdir),
        ("mkdir", mkdir),
        ("rm", rm_fn),
        ("rmdir", rm_fn),
        ("unlink", rm_fn),
        ("stat", stat_fn),
        ("lstat", stat_fn),
        ("access", rm_fn),
        ("copyFile", copy_or_rename),
        ("rename", copy_or_rename),
        ("realpath", realpath),
        ("mkdtemp", realpath),
        ("default", default_obj),
    ])
}

fn build_node_module_entries(store: &mut TypeStore, name: &str) -> Option<Vec<(Box<str>, TypeId)>> {
    let str_ = TypeStore::STRING;
    let num = TypeStore::NUMBER;
    let bool_ = TypeStore::BOOLEAN;
    let void = TypeStore::VOID;
    let unknown = TypeStore::UNKNOWN;
    let any = TypeStore::ANY;
    let str_arr = store.array(str_);
    let bool_fn = fn_ty(store, vec![], bool_);
    match name {
        "fs/promises" => Some(build_fs_promises_entries(store)),
        "fs" => {
            let promises_entries = build_fs_promises_entries(store);
            let promises_default = promises_entries
                .iter()
                .find(|(k, _)| &**k == "default")
                .map_or(any, |(_, v)| *v);
            let uint8_ty = ensure_stdlib_nominal(store, "Uint8Array");
            let buf_ty = build_buffer_instance_ty(store, uint8_ty, num, str_, bool_);
            let enc_opts = store.object(vec![prop("encoding", str_)]);
            let enc_or_opts = store.union([str_, enc_opts]);
            let read_sync = store.overloaded(vec![
                FnSig::simple(
                    vec![param("path", unknown), param("encoding", enc_or_opts)],
                    None,
                    str_,
                ),
                FnSig::simple(
                    vec![param("path", unknown), opt_param("options", unknown)],
                    None,
                    buf_ty,
                ),
            ]);
            let write_sync = fn_ty(
                store,
                vec![
                    param("path", unknown),
                    param("data", unknown),
                    opt_param("options", unknown),
                ],
                void,
            );
            let exists_sync = fn_ty(store, vec![param("path", unknown)], bool_);
            let readdir_sync = fn_ty(
                store,
                vec![param("path", unknown), opt_param("options", unknown)],
                str_arr,
            );
            let str_or_undef = store.union([str_, TypeStore::UNDEFINED]);
            let mkdir_sync = fn_ty(
                store,
                vec![param("path", unknown), opt_param("options", unknown)],
                str_or_undef,
            );
            let rm_sync = fn_ty(
                store,
                vec![param("path", unknown), opt_param("options", unknown)],
                void,
            );
            let stat_ty = store.object(vec![
                prop("size", num),
                prop("mtimeMs", num),
                prop("isFile", bool_fn),
                prop("isDirectory", bool_fn),
                prop("isSymbolicLink", bool_fn),
            ]);
            let stat_sync = fn_ty(
                store,
                vec![param("path", unknown), opt_param("options", unknown)],
                stat_ty,
            );
            let stream_fn = fn_ty(
                store,
                vec![param("path", unknown), opt_param("options", unknown)],
                any,
            );
            let default_obj = store.object(vec![
                prop("readFileSync", read_sync),
                prop("writeFileSync", write_sync),
                prop("existsSync", exists_sync),
                prop("readdirSync", readdir_sync),
                prop("mkdirSync", mkdir_sync),
                prop("rmSync", rm_sync),
                prop("statSync", stat_sync),
                prop("createReadStream", stream_fn),
                prop("createWriteStream", stream_fn),
                prop("promises", promises_default),
            ]);
            Some(export_entries(vec![
                ("readFileSync", read_sync),
                ("writeFileSync", write_sync),
                ("existsSync", exists_sync),
                ("readdirSync", readdir_sync),
                ("mkdirSync", mkdir_sync),
                ("rmSync", rm_sync),
                ("statSync", stat_sync),
                ("createReadStream", stream_fn),
                ("createWriteStream", stream_fn),
                ("promises", promises_default),
                ("default", default_obj),
            ]))
        }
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
            let spawn_fn = fn_ty(
                store,
                vec![
                    param("command", str_),
                    opt_param("args", str_arr),
                    opt_param("options", unknown),
                ],
                any,
            );
            let exec_fn = fn_ty(
                store,
                vec![
                    param("command", str_),
                    opt_param("options", unknown),
                    opt_param("callback", unknown),
                ],
                any,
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
                prop("spawnSync", spawn_fn),
                prop("fork", spawn_fn),
            ]);
            Some(export_entries(vec![
                ("spawn", spawn_fn),
                ("exec", exec_fn),
                ("execFile", spawn_fn),
                ("execSync", exec_sync),
                ("spawnSync", spawn_fn),
                ("fork", spawn_fn),
                ("default", default_obj),
            ]))
        }
        "events" => {
            let ee_on = fn_ty(
                store,
                vec![param("event", unknown), param("listener", unknown)],
                any,
            );
            let ee_emit = fn_rest(store, vec![param("event", unknown)], unknown, bool_);
            let ee_clear = fn_ty(store, vec![opt_param("event", unknown)], any);
            let ee_count = fn_ty(store, vec![param("event", unknown)], num);
            let ee_inst = store.object(vec![
                prop("on", ee_on),
                prop("once", ee_on),
                prop("off", ee_on),
                prop("emit", ee_emit),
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
            let promisify = fn_ty(store, vec![param("fn", unknown)], any);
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
            let builtins = super::populate_builtins(store, super::EnvKind::NodeCjs);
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
