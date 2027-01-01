use crate::domain::{NanState, NumDomain};
use crate::ty::{Ty, TypeId, TypeStore};

use super::RangeCheckResult;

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

fn check_to_int_range(
    nd: &NumDomain,
    lo_excl: f64,
    hi_excl: f64,
    msg: &'static str,
) -> RangeCheckResult {
    if is_nan_only(nd) {
        return RangeCheckResult::NeverThrows;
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
    if max <= lo_excl || min >= hi_excl {
        return RangeCheckResult::AlwaysThrows {
            err_name: "RangeError",
            msg,
        };
    }
    if min > lo_excl && max < hi_excl {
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
            "toFixed" | "toExponential" | "toPrecision" | "toString" => {
                Some(RangeCheckResult::NeverThrows)
            }
            _ => None,
        };
    }
    let Some(nd) = arg_nd else {
        return match method {
            "toFixed" | "toExponential" | "toPrecision" | "toString" => {
                Some(RangeCheckResult::MayThrow("RangeError"))
            }
            _ => None,
        };
    };
    match method {
        "toFixed" => Some(check_to_int_range(
            &nd,
            -1.0,
            101.0,
            "toFixed() digits argument must be between 0 and 100",
        )),
        "toExponential" => Some(check_to_int_range(
            &nd,
            -1.0,
            101.0,
            "toExponential() argument must be between 0 and 100",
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

pub(crate) fn check_string_repeat(arg_ty: TypeId, store: &TypeStore) -> Option<RangeCheckResult> {
    let nd = store.as_num_domain(arg_ty)?;
    Some(check_to_int_range(
        &nd,
        -1.0,
        2_147_483_648.0,
        "Invalid count value for String.prototype.repeat()",
    ))
}

pub(crate) fn check_from_code_point(arg_tys: &[TypeId], store: &TypeStore) -> RangeCheckResult {
    if arg_tys.is_empty() {
        return RangeCheckResult::NeverThrows;
    }
    let msg = "Invalid code point";
    let mut all_safe = true;
    for &ty in arg_tys {
        let Some(nd) = store.as_num_domain(ty) else {
            all_safe = false;
            continue;
        };
        if is_nan_only(&nd) {
            return RangeCheckResult::AlwaysThrows {
                err_name: "RangeError",
                msg,
            };
        }
        let Some((min, max)) = num_bounds(&nd) else {
            all_safe = false;
            continue;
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
            all_safe = false;
            continue;
        }
        if max < 0.0 || min > 0x10_FFFF as f64 {
            return RangeCheckResult::AlwaysThrows {
                err_name: "RangeError",
                msg,
            };
        }
        if min == max && min.fract() != 0.0 {
            return RangeCheckResult::AlwaysThrows {
                err_name: "RangeError",
                msg,
            };
        }
        if !(nd.is_int
            && min >= 0.0
            && max <= 0x10_FFFF as f64
            && matches!(nd.nan, NanState::Absent))
        {
            all_safe = false;
        }
    }
    if all_safe {
        RangeCheckResult::NeverThrows
    } else {
        RangeCheckResult::MayThrow("RangeError")
    }
}

pub(crate) fn check_iterator_limit(arg_ty: TypeId, store: &TypeStore) -> RangeCheckResult {
    let Some(nd) = store.as_num_domain(arg_ty) else {
        return RangeCheckResult::MayThrow("RangeError");
    };
    let msg = "Iterator limit must be a non-negative number";
    if is_nan_only(&nd) {
        return RangeCheckResult::AlwaysThrows {
            err_name: "RangeError",
            msg,
        };
    }
    let Some((min, max)) = num_bounds(&nd) else {
        return RangeCheckResult::MayThrow("RangeError");
    };
    if max < 0.0 {
        return RangeCheckResult::AlwaysThrows {
            err_name: "RangeError",
            msg,
        };
    }
    if min >= 0.0 && matches!(nd.nan, NanState::Absent) {
        return RangeCheckResult::NeverThrows;
    }
    RangeCheckResult::MayThrow("RangeError")
}

pub(crate) fn check_new_array_len(
    arg_tys: &[TypeId],
    store: &TypeStore,
) -> Option<RangeCheckResult> {
    if arg_tys.len() != 1 {
        return Some(RangeCheckResult::NeverThrows);
    }
    let nd = store.as_num_domain(arg_tys[0])?;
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

pub(crate) fn check_buffer_len(arg_ty: TypeId, store: &TypeStore) -> Option<RangeCheckResult> {
    let nd = store.as_num_domain(arg_ty)?;
    let msg = "Invalid typed array or buffer length";
    if is_nan_only(&nd) {
        return Some(RangeCheckResult::NeverThrows);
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
    if max <= -1.0 {
        return Some(RangeCheckResult::AlwaysThrows {
            err_name: "RangeError",
            msg,
        });
    }
    if min > -1.0 {
        return Some(RangeCheckResult::NeverThrows);
    }
    Some(RangeCheckResult::MayThrow("RangeError"))
}

pub(crate) fn check_with_index(idx_ty: TypeId, len: usize, store: &TypeStore) -> RangeCheckResult {
    let Some(nd) = store.as_num_domain(idx_ty) else {
        return RangeCheckResult::MayThrow("RangeError");
    };
    let msg = "Invalid index for .with()";
    if is_nan_only(&nd) {
        return if len > 0 {
            RangeCheckResult::NeverThrows
        } else {
            RangeCheckResult::AlwaysThrows {
                err_name: "RangeError",
                msg,
            }
        };
    }
    let Some((min, max)) = num_bounds(&nd) else {
        return RangeCheckResult::MayThrow("RangeError");
    };
    let l = len as f64;
    if !min.is_finite() || !max.is_finite() {
        return RangeCheckResult::AlwaysThrows {
            err_name: "RangeError",
            msg,
        };
    }
    if max < -l || min >= l {
        return RangeCheckResult::AlwaysThrows {
            err_name: "RangeError",
            msg,
        };
    }
    if min >= -l && max < l {
        return RangeCheckResult::NeverThrows;
    }
    RangeCheckResult::MayThrow("RangeError")
}

pub(crate) fn check_bigint_as_n(bits_ty: TypeId, store: &TypeStore) -> RangeCheckResult {
    let Some(nd) = store.as_num_domain(bits_ty) else {
        return RangeCheckResult::MayThrow("RangeError");
    };
    let msg = "Invalid bit count for BigInt.asIntN/asUintN";
    if is_nan_only(&nd) {
        return RangeCheckResult::NeverThrows;
    }
    let Some((min, max)) = num_bounds(&nd) else {
        return RangeCheckResult::MayThrow("RangeError");
    };
    if !min.is_finite() || !max.is_finite() {
        return RangeCheckResult::AlwaysThrows {
            err_name: "RangeError",
            msg,
        };
    }
    if max <= -1.0 {
        return RangeCheckResult::AlwaysThrows {
            err_name: "RangeError",
            msg,
        };
    }
    if min > -1.0 {
        return RangeCheckResult::NeverThrows;
    }
    RangeCheckResult::MayThrow("RangeError")
}

pub(crate) fn is_valid_bigint_string(s: &str) -> bool {
    let trimmed = s.trim();
    if trimmed.is_empty() {
        return true;
    }
    let bytes = trimmed.as_bytes();
    if bytes.len() >= 2 && bytes[0] == b'0' {
        match bytes[1] {
            b'x' | b'X' => {
                return bytes.len() > 2 && bytes[2..].iter().all(|b| b.is_ascii_hexdigit());
            }
            b'o' | b'O' => {
                return bytes.len() > 2 && bytes[2..].iter().all(|b| matches!(b, b'0'..=b'7'));
            }
            b'b' | b'B' => {
                return bytes.len() > 2 && bytes[2..].iter().all(|b| matches!(b, b'0' | b'1'));
            }
            _ => {}
        }
    }
    let rest = trimmed
        .strip_prefix('+')
        .or_else(|| trimmed.strip_prefix('-'))
        .unwrap_or(trimmed);
    !rest.is_empty() && rest.bytes().all(|b| b.is_ascii_digit())
}

pub(crate) fn check_bigint_arg(arg_ty: TypeId, store: &TypeStore) -> Option<RangeCheckResult> {
    if let Ty::StringLiteral(s) = store.get(arg_ty) {
        return if is_valid_bigint_string(s) {
            Some(RangeCheckResult::NeverThrows)
        } else {
            Some(RangeCheckResult::AlwaysThrows {
                err_name: "SyntaxError",
                msg: "Cannot convert string literal to BigInt",
            })
        };
    }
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

pub(crate) fn check_abort_timeout(arg_ty: TypeId, store: &TypeStore) -> RangeCheckResult {
    match store.get(arg_ty) {
        Ty::String
        | Ty::StringLiteral(_)
        | Ty::RefinedString(_)
        | Ty::Symbol
        | Ty::RefinedSymbol(_)
        | Ty::BigInt
        | Ty::RefinedBigInt(_) => {
            return RangeCheckResult::AlwaysThrows {
                err_name: "TypeError",
                msg: "AbortSignal.timeout() delay argument must be a number",
            };
        }
        _ => {}
    }
    let Some(nd) = store.as_num_domain(arg_ty) else {
        return RangeCheckResult::MayThrow("RangeError");
    };
    let msg = "AbortSignal.timeout() delay must be an integer between 0 and 4294967295";
    if is_nan_only(&nd) {
        return RangeCheckResult::AlwaysThrows {
            err_name: "RangeError",
            msg,
        };
    }
    let Some((min, max)) = num_bounds(&nd) else {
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
    if max < 0.0 || min > 4_294_967_295.0 {
        return RangeCheckResult::AlwaysThrows {
            err_name: "RangeError",
            msg,
        };
    }
    if min >= 0.0 && max <= 4_294_967_295.0 && matches!(nd.nan, NanState::Absent) {
        return RangeCheckResult::NeverThrows;
    }
    RangeCheckResult::MayThrow("RangeError")
}
