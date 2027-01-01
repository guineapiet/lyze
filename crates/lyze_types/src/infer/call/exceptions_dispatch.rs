use lyze_hir::{Expr, ExprId};

use crate::builtins::exceptions::{
    RangeCheckResult, check_base64_literal, check_bigint_as_n, check_btoa_literal,
    check_buffer_len, check_from_code_point, check_hex_literal, check_intl_locale_literal,
    check_iterator_limit, check_json_parse_literal, check_json_raw_literal,
    check_json_stringify_arg, check_regexp_literal, check_selector_literal, check_string_normalize,
    check_string_repeat, check_structured_clone_arg, check_uri_literal, check_url_literal,
    check_with_index,
};
use crate::infer::{FlowEnv, InferCtx};
use crate::ty::{Ty, TypeId, TypeStore};

impl<'a> InferCtx<'a> {
    pub(super) fn try_check_builtin_syntax_or_range(
        &mut self,
        expr_id: ExprId,
        target: &super::special::MethodTarget<'_>,
        call_args: &[lyze_hir::CallArg],
        args: &[ExprId],
        env: &mut FlowEnv,
    ) -> Option<TypeId> {
        let &super::special::MethodTarget {
            callee,
            receiver,
            recv_ty,
            prop,
        } = target;
        if !matches!(
            prop,
            "repeat"
                | "normalize"
                | "fromCodePoint"
                | "asIntN"
                | "asUintN"
                | "fromBase64"
                | "fromHex"
                | "setFromBase64"
                | "setFromHex"
                | "parse"
                | "rawJSON"
                | "stringify"
                | "querySelector"
                | "querySelectorAll"
                | "matches"
                | "closest"
                | "take"
                | "drop"
                | "with"
                | "any"
        ) || call_args.iter().any(|a| a.is_spread())
        {
            return None;
        }
        let arg_tys: Vec<TypeId> = args
            .iter()
            .map(|&a| self.infer_expr(a, env, None))
            .collect();
        let never_ty = self.check_builtin_syntax_or_range_member(
            expr_id, receiver, recv_ty, prop, &arg_tys, env,
        )?;
        if let Some(mty) = crate::builtins::lookup_member_on_type(&mut self.store, recv_ty, prop) {
            self.record_expr(callee, mty);
        }
        Some(never_ty)
    }

    pub(super) fn check_builtin_syntax_or_range_member(
        &mut self,
        expr_id: ExprId,
        receiver: ExprId,
        recv_ty: TypeId,
        prop: &str,
        arg_tys: &[TypeId],
        env: &FlowEnv,
    ) -> Option<TypeId> {
        let arg0 = arg_tys.first().copied();
        if matches!(
            self.store.get(recv_ty),
            Ty::String | Ty::StringLiteral(_) | Ty::RefinedString(_)
        ) {
            if prop == "repeat"
                && let Some(a0) = arg0
                && let Some(check) = check_string_repeat(a0, &self.store)
            {
                self.record_range_check(expr_id, check);
                if matches!(check, RangeCheckResult::AlwaysThrows { .. }) {
                    return Some(TypeStore::NEVER);
                }
            }
            if prop == "normalize"
                && let Some(a0) = arg0
            {
                let check = check_string_normalize(a0, &self.store);
                self.record_range_check(expr_id, check);
                if matches!(check, RangeCheckResult::AlwaysThrows { .. }) {
                    return Some(TypeStore::NEVER);
                }
            }
        }
        if let Expr::Ident { ref_id } = self.hir.exprs[receiver.0 as usize]
            && self.hir.references[ref_id.0 as usize].resolved.is_none()
        {
            let name = self.hir.references[ref_id.0 as usize].name.as_ref();
            if name == "String" && prop == "fromCodePoint" {
                let check = check_from_code_point(arg_tys, &self.store);
                self.record_range_check(expr_id, check);
                if matches!(check, RangeCheckResult::AlwaysThrows { .. }) {
                    return Some(TypeStore::NEVER);
                }
            }
            if name == "BigInt"
                && matches!(prop, "asIntN" | "asUintN")
                && let Some(a0) = arg0
            {
                let check = check_bigint_as_n(a0, &self.store);
                self.record_range_check(expr_id, check);
                if matches!(check, RangeCheckResult::AlwaysThrows { .. }) {
                    return Some(TypeStore::NEVER);
                }
            }
            if name == "Uint8Array"
                && matches!(prop, "fromBase64" | "fromHex")
                && let Some(a0) = arg0
                && let Ty::StringLiteral(s) = self.store.get(a0).clone()
            {
                let check = if prop == "fromBase64" {
                    check_base64_literal(&s)
                } else {
                    check_hex_literal(&s)
                };
                if matches!(check, RangeCheckResult::AlwaysThrows { .. }) {
                    self.record_range_check(expr_id, check);
                    return Some(TypeStore::NEVER);
                }
            }
            if name == "JSON" {
                if prop == "parse"
                    && let Some(a0) = arg0
                    && let Ty::StringLiteral(s) = self.store.get(a0).clone()
                {
                    let check = check_json_parse_literal(&s);
                    self.record_range_check(expr_id, check);
                    if matches!(check, RangeCheckResult::AlwaysThrows { .. }) {
                        return Some(TypeStore::NEVER);
                    }
                }
                if prop == "rawJSON"
                    && let Some(a0) = arg0
                    && let Ty::StringLiteral(s) = self.store.get(a0).clone()
                {
                    let check = check_json_raw_literal(&s);
                    self.record_range_check(expr_id, check);
                    if matches!(check, RangeCheckResult::AlwaysThrows { .. }) {
                        return Some(TypeStore::NEVER);
                    }
                    if matches!(check, RangeCheckResult::NeverThrows) {
                        self.call_throws
                            .insert(expr_id, crate::summary::CallThrowInfo::Never);
                    }
                }
                if prop == "stringify"
                    && let Some(a0) = arg0
                {
                    let check = check_json_stringify_arg(a0, &self.store);
                    if matches!(check, RangeCheckResult::AlwaysThrows { .. }) {
                        self.record_range_check(expr_id, check);
                        return Some(TypeStore::NEVER);
                    }
                }
            }
            if name == "document"
                && matches!(prop, "querySelector" | "querySelectorAll")
                && let Some(a0) = arg0
                && let Ty::StringLiteral(s) = self.store.get(a0).clone()
            {
                let check = check_selector_literal(&s);
                if matches!(check, RangeCheckResult::AlwaysThrows { .. }) {
                    self.record_range_check(expr_id, check);
                    return Some(TypeStore::NEVER);
                }
            }
            if name == "Promise"
                && prop == "any"
                && let Some(a0) = arg0
                && let Ty::Tuple(items) = self.store.get(a0)
                && items.is_empty()
                && let Some(nom) = self.store.stdlib_nominal_by_name("AggregateError")
                && let Some(agg) = self.store.nominal_instance_ty(nom)
            {
                self.expr_rejects.insert(expr_id, vec![agg]);
            }
        }
        if matches!(prop, "take" | "drop")
            && let Ty::Object(obj) = self.store.get(recv_ty).clone()
            && (crate::builtins::iterator::extract_iterator_elem(&self.store, &obj).is_some()
                || obj.nominal.is_some_and(|n| {
                    matches!(
                        self.store.nominal_name(n),
                        "IteratorObject" | "IterableIterator" | "Generator" | "Iterator"
                    )
                }))
            && let Some(a0) = arg0
        {
            let check = check_iterator_limit(a0, &self.store);
            self.record_range_check(expr_id, check);
            if matches!(check, RangeCheckResult::AlwaysThrows { .. }) {
                return Some(TypeStore::NEVER);
            }
        }
        if prop == "with"
            && let Some(a0) = arg0
        {
            let exact_len = match self.store.get(recv_ty) {
                Ty::Tuple(items) => Some(items.len()),
                Ty::Array(_) => self
                    .expr_alloc_id(receiver, env)
                    .and_then(|alloc| {
                        if let Some(crate::heap::HeapFact::Array(af)) = env.heap.get(alloc)
                            && af.len.intervals.len() == 1
                        {
                            let iv = af.len.intervals[0];
                            let lo = iv.lo.val.as_f64();
                            let hi = iv.hi.val.as_f64();
                            if lo == hi && lo >= 0.0 && lo.is_finite() {
                                return Some(lo as usize);
                            }
                        }
                        None
                    })
                    .or_else(|| {
                        if let Expr::Array(elems) = &self.hir.exprs[receiver.0 as usize]
                            && !elems
                                .iter()
                                .any(|e| matches!(e, lyze_hir::ArrayItem::Spread(_)))
                        {
                            Some(elems.len())
                        } else {
                            None
                        }
                    }),
                _ => None,
            };
            if let Some(len) = exact_len {
                let check = check_with_index(a0, len, &self.store);
                self.record_range_check(expr_id, check);
                if matches!(check, RangeCheckResult::AlwaysThrows { .. }) {
                    return Some(TypeStore::NEVER);
                }
            }
        }
        if matches!(prop, "setFromBase64" | "setFromHex")
            && let Ty::Object(obj) = self.store.get(recv_ty)
            && obj
                .nominal
                .is_some_and(|n| self.store.nominal_name(n) == "Uint8Array")
            && let Some(a0) = arg0
            && let Ty::StringLiteral(s) = self.store.get(a0).clone()
        {
            let check = if prop == "setFromBase64" {
                check_base64_literal(&s)
            } else {
                check_hex_literal(&s)
            };
            if matches!(check, RangeCheckResult::AlwaysThrows { .. }) {
                self.record_range_check(expr_id, check);
                return Some(TypeStore::NEVER);
            }
        }
        if matches!(prop, "matches" | "closest")
            && let Some(a0) = arg0
            && let Ty::StringLiteral(s) = self.store.get(a0).clone()
        {
            let check = check_selector_literal(&s);
            if matches!(check, RangeCheckResult::AlwaysThrows { .. }) {
                self.record_range_check(expr_id, check);
                return Some(TypeStore::NEVER);
            }
        }
        None
    }

    pub(super) fn check_builtin_global_syntax(
        &mut self,
        expr_id: ExprId,
        name: &str,
        arg_tys: &[TypeId],
    ) -> bool {
        let Some(&arg0) = arg_tys.first() else {
            return false;
        };
        let check = match name {
            "btoa" => {
                let Ty::StringLiteral(s) = self.store.get(arg0).clone() else {
                    return false;
                };
                check_btoa_literal(&s)
            }
            "atob" => {
                let Ty::StringLiteral(s) = self.store.get(arg0).clone() else {
                    return false;
                };
                match check_base64_literal(&s) {
                    RangeCheckResult::AlwaysThrows { .. } => RangeCheckResult::AlwaysThrows {
                        err_name: "InvalidCharacterError",
                        msg: "atob() string is not correctly encoded base64",
                    },
                    other => other,
                }
            }
            "decodeURI" | "decodeURIComponent" | "encodeURI" | "encodeURIComponent" => {
                let Ty::StringLiteral(s) = self.store.get(arg0).clone() else {
                    return false;
                };
                check_uri_literal(&s)
            }
            "structuredClone" => check_structured_clone_arg(arg0, &self.store),
            _ => return false,
        };
        if matches!(check, RangeCheckResult::AlwaysThrows { .. }) {
            self.record_range_check(expr_id, check);
            return true;
        }
        if matches!(check, RangeCheckResult::NeverThrows) {
            self.call_throws
                .insert(expr_id, crate::summary::CallThrowInfo::Never);
        }
        false
    }

    pub(super) fn check_builtin_ctor_preconditions(
        &mut self,
        expr_id: ExprId,
        name: &str,
        arg_tys: &[TypeId],
    ) -> bool {
        let Some(&arg0) = arg_tys.first() else {
            return false;
        };
        if matches!(
            name,
            "ArrayBuffer"
                | "SharedArrayBuffer"
                | "Int8Array"
                | "Uint8Array"
                | "Uint8ClampedArray"
                | "Int16Array"
                | "Uint16Array"
                | "Int32Array"
                | "Uint32Array"
                | "Float16Array"
                | "Float32Array"
                | "Float64Array"
                | "BigInt64Array"
                | "BigUint64Array"
        ) && arg_tys.len() == 1
            && let Some(check) = check_buffer_len(arg0, &self.store)
        {
            self.record_range_check(expr_id, check);
            return matches!(check, RangeCheckResult::AlwaysThrows { .. });
        }
        if name == "URL" {
            if arg_tys.len() == 1
                && let Ty::StringLiteral(s) = self.store.get(arg0).clone()
            {
                let check = check_url_literal(&s);
                self.record_range_check(expr_id, check);
                if matches!(check, RangeCheckResult::AlwaysThrows { .. }) {
                    return true;
                }
            } else if arg_tys.len() == 2
                && matches!(self.store.get(arg0), Ty::StringLiteral(_))
                && let Ty::StringLiteral(base) = self.store.get(arg_tys[1]).clone()
            {
                let check = check_url_literal(&base);
                self.record_range_check(expr_id, check);
                if matches!(check, RangeCheckResult::AlwaysThrows { .. }) {
                    return true;
                }
            }
        }
        if name == "RegExp" {
            let pat = match self.store.get(arg0) {
                Ty::StringLiteral(s) => Some(s.to_owned()),
                _ => None,
            };
            let flags = arg_tys.get(1).and_then(|&t| match self.store.get(t) {
                Ty::StringLiteral(s) => Some(s.to_owned()),
                _ => None,
            });
            if pat.is_some() || flags.is_some() {
                let check = check_regexp_literal(pat.as_deref(), flags.as_deref());
                if matches!(check, RangeCheckResult::AlwaysThrows { .. }) {
                    self.record_range_check(expr_id, check);
                    return true;
                }
                let both_lit = pat.is_some() && (arg_tys.len() < 2 || flags.is_some());
                if both_lit && matches!(check, RangeCheckResult::NeverThrows) {
                    self.call_throws
                        .insert(expr_id, crate::summary::CallThrowInfo::Never);
                }
            }
        }
        if matches!(
            name,
            "NumberFormat"
                | "DateTimeFormat"
                | "Collator"
                | "PluralRules"
                | "RelativeTimeFormat"
                | "ListFormat"
                | "Segmenter"
        ) && let Ty::StringLiteral(s) = self.store.get(arg0).clone()
        {
            let check = check_intl_locale_literal(&s);
            if matches!(check, RangeCheckResult::AlwaysThrows { .. }) {
                self.record_range_check(expr_id, check);
                return true;
            }
        }
        false
    }
}
