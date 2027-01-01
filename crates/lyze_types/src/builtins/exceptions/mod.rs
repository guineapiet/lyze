pub(crate) mod range;
pub(crate) mod syntax;

use crate::ty::{FnSig, Ty, TypeId, TypeStore};

pub(crate) use self::range::{
    check_abort_timeout, check_bigint_arg, check_bigint_as_n, check_buffer_len,
    check_from_code_point, check_iterator_limit, check_new_array_len, check_number_range_method,
    check_string_repeat, check_with_index,
};
pub(crate) use self::syntax::{
    check_base64_literal, check_btoa_literal, check_hex_literal, check_intl_locale_literal,
    check_json_parse_literal, check_json_raw_literal, check_json_stringify_arg,
    check_regexp_literal, check_selector_literal, check_string_normalize,
    check_structured_clone_arg, check_uri_literal, check_url_literal,
};

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub(crate) enum RangeCheckResult {
    AlwaysThrows {
        err_name: &'static str,
        msg: &'static str,
    },
    MayThrow(&'static str),
    NeverThrows,
}

fn attach_effects(store: &mut TypeStore, ty: TypeId, throws: &[&str], rejects: &[&str]) -> TypeId {
    if throws.is_empty() && rejects.is_empty() {
        return ty;
    }
    let resolved_throws = resolve_err_types(store, throws);
    let resolved_rejects = resolve_err_types(store, rejects);
    if resolved_throws.is_empty() && resolved_rejects.is_empty() {
        return ty;
    }
    match store.get(ty).clone() {
        Ty::Callable(mut c) => {
            for sig in &mut c.call_sigs {
                merge_sig_effects(sig, &resolved_throws, &resolved_rejects);
            }
            for sig in &mut c.ctor_sigs {
                merge_sig_effects(sig, &resolved_throws, &resolved_rejects);
            }
            store.callable(c)
        }
        _ => ty,
    }
}

fn merge_sig_effects(sig: &mut FnSig, throws: &[TypeId], rejects: &[TypeId]) {
    if sig.throws.is_empty() && !throws.is_empty() {
        sig.throws = throws.to_vec();
    }
    if sig.rejects.is_empty() && !rejects.is_empty() {
        sig.rejects = rejects.to_vec();
    }
}

fn resolve_err_types(store: &TypeStore, names: &[&str]) -> Vec<TypeId> {
    let mut out = Vec::with_capacity(names.len());
    for &name in names {
        if let Some(nom) = store.stdlib_nominal_by_name(name)
            && let Some(inst) = store.nominal_instance_ty(nom)
        {
            out.push(inst);
        }
    }
    out
}

fn member_throws(iface_name: &str, member_name: &str) -> &'static [&'static str] {
    match (iface_name, member_name) {
        ("JSON", "parse" | "rawJSON") => &["SyntaxError"],
        ("Storage", "setItem") => &["QuotaExceededError"],
        ("DOMParser", "parseFromString") => &["TypeError"],
        ("TextDecoder", "decode") => &["TypeError"],
        ("History", "pushState" | "replaceState") => &["SecurityError", "DataCloneError"],
        ("CSSStyleSheet", "insertRule") => &["SyntaxError"],
        _ => &[],
    }
}

fn member_rejects(iface_name: &str, member_name: &str) -> &'static [&'static str] {
    match (iface_name, member_name) {
        ("Window", "fetch") => &["AbortError", "NotAllowedError", "TypeError"],
        ("Response" | "Request" | "Body", "json") => &["AbortError", "SyntaxError", "TypeError"],
        (
            "Response" | "Request" | "Body",
            "text" | "blob" | "arrayBuffer" | "formData" | "bytes",
        ) => &["AbortError", "TypeError"],
        (
            "SubtleCrypto",
            "digest" | "encrypt" | "decrypt" | "sign" | "verify" | "generateKey" | "importKey"
            | "exportKey" | "deriveKey" | "deriveBits" | "wrapKey" | "unwrapKey",
        ) => &["NotSupportedError", "TypeError", "DOMException"],
        ("Clipboard", "read" | "readText" | "write" | "writeText") => &["NotAllowedError"],
        ("Permissions", "query") => &["TypeError"],
        ("MediaDevices", "getUserMedia") => &[
            "AbortError",
            "NotAllowedError",
            "NotFoundError",
            "SecurityError",
            "TypeError",
        ],
        ("CacheStorage", "open") => &["TypeError", "QuotaExceededError"],
        ("Cache", "add" | "addAll" | "put") => &["TypeError", "QuotaExceededError"],
        ("ServiceWorkerContainer", "register") => &["SecurityError", "TypeError"],
        _ => &[],
    }
}

fn global_throws(global_name: &str) -> &'static [&'static str] {
    match global_name {
        "URL" => &["TypeError"],
        "atob" | "btoa" => &["InvalidCharacterError"],
        "decodeURI" | "decodeURIComponent" | "encodeURI" | "encodeURIComponent" => &["URIError"],
        "structuredClone" => &["DataCloneError"],
        "RegExp" => &["SyntaxError"],
        "WebSocket" => &["SyntaxError", "SecurityError"],
        _ => &[],
    }
}

fn global_rejects(global_name: &str) -> &'static [&'static str] {
    match global_name {
        "fetch" => &["AbortError", "NotAllowedError", "TypeError"],
        _ => &[],
    }
}

fn intl_ctor_throws(iface_name: &str, member_name: &str) -> &'static [&'static str] {
    if iface_name == "Intl"
        && matches!(
            member_name,
            "NumberFormat"
                | "DateTimeFormat"
                | "Collator"
                | "PluralRules"
                | "RelativeTimeFormat"
                | "ListFormat"
                | "Segmenter"
        )
    {
        &["RangeError"]
    } else {
        &[]
    }
}

pub(crate) fn apply_member_effects(
    store: &mut TypeStore,
    iface_name: &str,
    member_name: &str,
    ty: TypeId,
) -> TypeId {
    let throws = member_throws(iface_name, member_name);
    let throws = if throws.is_empty() {
        intl_ctor_throws(iface_name, member_name)
    } else {
        throws
    };
    let rejects = member_rejects(iface_name, member_name);
    let ty = attach_effects(store, ty, throws, rejects);
    if iface_name == "Intl"
        && !throws.is_empty()
        && let Ty::Object(obj) = store.get(ty).clone()
    {
        let resolved = resolve_err_types(store, throws);
        let mut sig = FnSig::simple(
            Vec::new(),
            Some(TypeStore::DYNAMIC_UNRESOLVED),
            TypeStore::DYNAMIC_UNRESOLVED,
        );
        sig.throws = resolved;
        return store.callable(crate::ty::CallableTy {
            call_sigs: Vec::new(),
            ctor_sigs: vec![sig],
            is_abstract_ctor: false,
            static_props: obj.properties,
            prototype_ty: None,
            nominal: obj.nominal,
            open: obj.open,
        });
    }
    ty
}

pub(crate) fn apply_global_effects(store: &mut TypeStore, global_name: &str, ty: TypeId) -> TypeId {
    let throws = global_throws(global_name);
    let rejects = global_rejects(global_name);
    attach_effects(store, ty, throws, rejects)
}
