mod core;
mod extra;
mod fs;

use crate::ty::{ExportedNamespace, Ty, TypeId, TypeStore, export_ty};

use super::{fn_ty, opt_param, param, prop};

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
            | "stream"
            | "stream/promises"
            | "timers"
            | "timers/promises"
            | "vm"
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

pub(super) fn export_entries(entries: Vec<(&str, TypeId)>) -> Vec<(Box<str>, TypeId)> {
    entries.into_iter().map(|(k, v)| (k.into(), v)).collect()
}

fn build_node_module_entries(store: &mut TypeStore, name: &str) -> Option<Vec<(Box<str>, TypeId)>> {
    match name {
        "fs/promises" => Some(fs::build_fs_promises_entries(store)),
        "fs" => Some(fs::build_fs_entries(store)),
        "stream" | "stream/promises" | "timers" | "timers/promises" | "vm" => {
            extra::build_extra_module_entries(store, name)
        }
        _ => core::build_core_module_entries(store, name),
    }
}
