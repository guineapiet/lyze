use crate::stdlib_bridge::ensure_stdlib_nominal;
use crate::ty::{FnSig, PropTy, PropVisibility, TypeId, TypeStore};

use super::super::{fn_ty, opt_param, param, prop};
use super::{build_buffer_instance_ty, export_entries};

pub(super) fn build_fs_promises_entries(store: &mut TypeStore) -> Vec<(Box<str>, TypeId)> {
    let str_ = TypeStore::STRING;
    let num = TypeStore::NUMBER;
    let bool_ = TypeStore::BOOLEAN;
    let void = TypeStore::VOID;
    let unknown = TypeStore::UNKNOWN;
    let any = TypeStore::ANY;
    let uint8_ty = ensure_stdlib_nominal(store, "Uint8Array");
    let url_ty = ensure_stdlib_nominal(store, "URL");
    let path_like = store.union([str_, uint8_ty, url_ty]);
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
        vec![param("path", path_like), param("encoding", enc_or_opts)],
        None,
        p_str,
    );
    let enc_opt_ty = store.union([str_, TypeStore::NULL, TypeStore::UNDEFINED]);
    let flag_opt_ty = store.union([str_, TypeStore::UNDEFINED]);
    let abort_signal = ensure_stdlib_nominal(store, "AbortSignal");
    let signal_opt_ty = store.union([abort_signal, TypeStore::UNDEFINED]);
    let read_opts_obj = store.object(vec![
        PropTy {
            name: "encoding".into(),
            ty: enc_opt_ty,
            optional: true,
            readonly: false,
            visibility: PropVisibility::Public,
        },
        PropTy {
            name: "flag".into(),
            ty: flag_opt_ty,
            optional: true,
            readonly: false,
            visibility: PropVisibility::Public,
        },
        PropTy {
            name: "signal".into(),
            ty: signal_opt_ty,
            optional: true,
            readonly: false,
            visibility: PropVisibility::Public,
        },
    ]);
    let read_opts_any = store.union([str_, read_opts_obj, TypeStore::NULL, TypeStore::UNDEFINED]);
    let read_file_buf = FnSig::simple(
        vec![
            param("path", path_like),
            opt_param("options", read_opts_any),
        ],
        None,
        p_buf,
    );
    let read_file = store.overloaded(vec![read_file_str, read_file_buf]);
    let readdir_dirent = FnSig::simple(
        vec![param("path", path_like), param("options", with_types_opts)],
        None,
        p_dirent_arr,
    );
    let readdir_str = FnSig::simple(
        vec![param("path", path_like), opt_param("options", unknown)],
        None,
        p_str_arr,
    );
    let readdir = store.overloaded(vec![readdir_dirent, readdir_str]);
    let write_file = fn_ty(
        store,
        vec![
            param("path", path_like),
            param("data", unknown),
            opt_param("options", unknown),
        ],
        p_void,
    );
    let str_or_undef = store.union([str_, TypeStore::UNDEFINED]);
    let p_str_or_undef = store.promise(str_or_undef);
    let mkdir = fn_ty(
        store,
        vec![param("path", path_like), opt_param("options", unknown)],
        p_str_or_undef,
    );
    let rm_fn = fn_ty(
        store,
        vec![param("path", path_like), opt_param("options", unknown)],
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
        vec![param("path", path_like), opt_param("options", unknown)],
        p_stat,
    );
    let copy_or_rename = fn_ty(
        store,
        vec![param("src", path_like), param("dest", path_like)],
        p_void,
    );
    let realpath = fn_ty(
        store,
        vec![param("path", path_like), opt_param("options", unknown)],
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

pub(super) fn build_fs_entries(store: &mut TypeStore) -> Vec<(Box<str>, TypeId)> {
    let str_ = TypeStore::STRING;
    let num = TypeStore::NUMBER;
    let bool_ = TypeStore::BOOLEAN;
    let void = TypeStore::VOID;
    let unknown = TypeStore::UNKNOWN;
    let any = TypeStore::ANY;
    let str_arr = store.array(str_);
    let bool_fn = fn_ty(store, vec![], bool_);
    let promises_entries = build_fs_promises_entries(store);
    let promises_default = promises_entries
        .iter()
        .find(|(k, _)| &**k == "default")
        .map_or(any, |(_, v)| *v);
    let uint8_ty = ensure_stdlib_nominal(store, "Uint8Array");
    let url_ty = ensure_stdlib_nominal(store, "URL");
    let path_like = store.union([str_, uint8_ty, url_ty]);
    let buf_ty = build_buffer_instance_ty(store, uint8_ty, num, str_, bool_);
    let enc_opts = store.object(vec![prop("encoding", str_)]);
    let enc_or_opts = store.union([str_, enc_opts]);
    let sync_enc_opt_ty = store.union([str_, TypeStore::NULL, TypeStore::UNDEFINED]);
    let sync_flag_opt_ty = store.union([str_, TypeStore::UNDEFINED]);
    let read_sync_opts_obj = store.object(vec![
        PropTy {
            name: "encoding".into(),
            ty: sync_enc_opt_ty,
            optional: true,
            readonly: false,
            visibility: PropVisibility::Public,
        },
        PropTy {
            name: "flag".into(),
            ty: sync_flag_opt_ty,
            optional: true,
            readonly: false,
            visibility: PropVisibility::Public,
        },
    ]);
    let read_sync_opts_any = store.union([
        str_,
        read_sync_opts_obj,
        TypeStore::NULL,
        TypeStore::UNDEFINED,
    ]);
    let read_sync = store.overloaded(vec![
        FnSig::simple(
            vec![param("path", path_like), param("encoding", enc_or_opts)],
            None,
            str_,
        ),
        FnSig::simple(
            vec![
                param("path", path_like),
                opt_param("options", read_sync_opts_any),
            ],
            None,
            buf_ty,
        ),
    ]);
    let write_sync = fn_ty(
        store,
        vec![
            param("path", path_like),
            param("data", unknown),
            opt_param("options", unknown),
        ],
        void,
    );
    let exists_sync = fn_ty(store, vec![param("path", path_like)], bool_);
    let readdir_sync = fn_ty(
        store,
        vec![param("path", path_like), opt_param("options", unknown)],
        str_arr,
    );
    let str_or_undef = store.union([str_, TypeStore::UNDEFINED]);
    let mkdir_sync = fn_ty(
        store,
        vec![param("path", path_like), opt_param("options", unknown)],
        str_or_undef,
    );
    let rm_sync = fn_ty(
        store,
        vec![param("path", path_like), opt_param("options", unknown)],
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
        vec![param("path", path_like), opt_param("options", unknown)],
        stat_ty,
    );
    let stream_fn = fn_ty(
        store,
        vec![param("path", path_like), opt_param("options", unknown)],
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
    export_entries(vec![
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
    ])
}
