use crate::domain::{NanState, NumDomain};
use crate::ty::{FnSig, Ty, TypeId, TypeStore};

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
        Ty::Function(mut sig) => {
            merge_sig_effects(&mut sig, &resolved_throws, &resolved_rejects);
            store.intern(Ty::Function(sig))
        }
        Ty::Overloaded(mut sigs) => {
            for sig in &mut sigs {
                merge_sig_effects(sig, &resolved_throws, &resolved_rejects);
            }
            store.intern(Ty::Overloaded(sigs))
        }
        Ty::Object(obj) => {
            if let Some(mut ctor) = obj.ctor_sig {
                merge_sig_effects(&mut ctor, &resolved_throws, &resolved_rejects);
                store.object_with_ctor(obj.properties, obj.index_signature, obj.nominal, Some(ctor))
            } else {
                ty
            }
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
        if let Some(nom) = store.nominal_by_name(name)
            && let Some(inst) = store.nominal_instance_ty(nom)
        {
            out.push(inst);
        }
    }
    out
}

fn member_throws(iface_name: &str, member_name: &str) -> &'static [&'static str] {
    match (iface_name, member_name) {
        ("JSON", "parse") => &["SyntaxError"],
        ("JSON", "stringify") => &["TypeError"],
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
        && obj.ctor_sig.is_none()
    {
        let resolved = resolve_err_types(store, throws);
        let mut sig = FnSig::simple(Vec::new(), Some(TypeStore::UNKNOWN), TypeStore::UNKNOWN);
        sig.throws = resolved;
        return store.object_with_ctor(
            obj.properties,
            obj.index_signature,
            obj.nominal,
            Some(Box::new(sig)),
        );
    }
    ty
}

pub(crate) fn apply_global_effects(store: &mut TypeStore, global_name: &str, ty: TypeId) -> TypeId {
    let throws = global_throws(global_name);
    let rejects = global_rejects(global_name);
    attach_effects(store, ty, throws, rejects)
}

fn num_bounds(nd: &NumDomain) -> Option<(f64, f64)> {
    let first = nd.intervals.first()?;
    let last = nd.intervals.last()?;
    Some((first.lo.val.as_f64(), last.hi.val.as_f64()))
}

fn is_nan_only(nd: &NumDomain) -> bool {
    nd.intervals.is_empty() && matches!(nd.nan, NanState::Explicit)
}

fn check_closed_range(nd: &NumDomain, lo: f64, hi: f64, msg: &'static str) -> RangeCheckResult {
    if is_nan_only(nd) {
        return RangeCheckResult::AlwaysThrows {
            err_name: "RangeError",
            msg,
        };
    }
    let Some((min, max)) = num_bounds(nd) else {
        return RangeCheckResult::MayThrow("RangeError");
    };
    if !min.is_finite() || !max.is_finite() {
        if (min.is_infinite() && min > 0.0 && max.is_infinite() && max > 0.0)
            || (min.is_infinite() && min < 0.0 && max.is_infinite() && max < 0.0)
        {
            return RangeCheckResult::AlwaysThrows {
                err_name: "RangeError",
                msg,
            };
        }
        return RangeCheckResult::MayThrow("RangeError");
    }
    if max < lo || min > hi {
        return RangeCheckResult::AlwaysThrows {
            err_name: "RangeError",
            msg,
        };
    }
    if min >= lo && max <= hi && matches!(nd.nan, NanState::Absent) {
        return RangeCheckResult::NeverThrows;
    }
    RangeCheckResult::MayThrow("RangeError")
}

pub(crate) fn check_number_range_method(
    method: &str,
    arg_nd: Option<NumDomain>,
    has_arg: bool,
) -> Option<RangeCheckResult> {
    if !has_arg {
        return match method {
            "toFixed" | "toPrecision" | "toString" => Some(RangeCheckResult::NeverThrows),
            _ => None,
        };
    }
    let Some(nd) = arg_nd else {
        return match method {
            "toFixed" | "toPrecision" | "toString" => {
                Some(RangeCheckResult::MayThrow("RangeError"))
            }
            _ => None,
        };
    };
    match method {
        "toFixed" => Some(check_closed_range(
            &nd,
            0.0,
            100.0,
            "toFixed() digits argument must be between 0 and 100",
        )),
        "toPrecision" => Some(check_closed_range(
            &nd,
            1.0,
            100.0,
            "toPrecision() argument must be between 1 and 100",
        )),
        "toString" => Some(check_closed_range(
            &nd,
            2.0,
            36.0,
            "toString() radix argument must be between 2 and 36",
        )),
        _ => None,
    }
}

pub(crate) fn check_new_array_len(
    arg_tys: &[TypeId],
    store: &TypeStore,
) -> Option<RangeCheckResult> {
    if arg_tys.len() != 1 {
        return Some(RangeCheckResult::NeverThrows);
    }
    let arg_ty = arg_tys[0];
    let nd = store.as_num_domain(arg_ty)?;
    let msg = "Invalid array length";
    if is_nan_only(&nd) {
        return Some(RangeCheckResult::AlwaysThrows {
            err_name: "RangeError",
            msg,
        });
    }
    let Some((min, max)) = num_bounds(&nd) else {
        return Some(RangeCheckResult::MayThrow("RangeError"));
    };
    if !min.is_finite() || !max.is_finite() {
        if (min.is_infinite() && min > 0.0 && max.is_infinite() && max > 0.0)
            || (min.is_infinite() && min < 0.0 && max.is_infinite() && max < 0.0)
        {
            return Some(RangeCheckResult::AlwaysThrows {
                err_name: "RangeError",
                msg,
            });
        }
        return Some(RangeCheckResult::MayThrow("RangeError"));
    }
    if max < 0.0 || min > 4_294_967_295.0 {
        return Some(RangeCheckResult::AlwaysThrows {
            err_name: "RangeError",
            msg,
        });
    }
    if min == max && min.fract() != 0.0 {
        return Some(RangeCheckResult::AlwaysThrows {
            err_name: "RangeError",
            msg,
        });
    }
    if nd.is_int && min >= 0.0 && max <= 4_294_967_295.0 && matches!(nd.nan, NanState::Absent) {
        return Some(RangeCheckResult::NeverThrows);
    }
    Some(RangeCheckResult::MayThrow("RangeError"))
}

pub(crate) fn check_bigint_arg(arg_ty: TypeId, store: &TypeStore) -> Option<RangeCheckResult> {
    let nd = store.as_num_domain(arg_ty)?;
    let msg = "Cannot convert non-integer number to BigInt";
    if is_nan_only(&nd) {
        return Some(RangeCheckResult::AlwaysThrows {
            err_name: "RangeError",
            msg,
        });
    }
    let Some((min, max)) = num_bounds(&nd) else {
        return Some(RangeCheckResult::MayThrow("RangeError"));
    };
    if !min.is_finite() || !max.is_finite() {
        if (min.is_infinite() && min > 0.0 && max.is_infinite() && max > 0.0)
            || (min.is_infinite() && min < 0.0 && max.is_infinite() && max < 0.0)
        {
            return Some(RangeCheckResult::AlwaysThrows {
                err_name: "RangeError",
                msg,
            });
        }
        return Some(RangeCheckResult::MayThrow("RangeError"));
    }
    if min == max && min.fract() != 0.0 {
        return Some(RangeCheckResult::AlwaysThrows {
            err_name: "RangeError",
            msg,
        });
    }
    if nd.is_int && matches!(nd.nan, NanState::Absent) {
        return Some(RangeCheckResult::NeverThrows);
    }
    Some(RangeCheckResult::MayThrow("RangeError"))
}
