use lyze_hir::{CallArg, Expr, ExprId};

use crate::builtins::{abort_signal_with_reason, lookup_member_on_type};
use crate::domain::{NumDomain, SymbolDomain};
use crate::ty::{FnSig, ParamTy, Ty, TypeId, TypeStore};

use crate::infer::{FlowEnv, InferCtx, TypeDiagCode};

use super::special::MethodTarget;

impl<'a> InferCtx<'a> {
    pub(super) fn try_infer_builtin_special_method(
        &mut self,
        expr_id: ExprId,
        target: MethodTarget<'_>,
        call_args: &[CallArg],
        args: &[ExprId],
        env: &mut FlowEnv,
        contextual: Option<TypeId>,
    ) -> Option<TypeId> {
        let MethodTarget {
            callee,
            receiver,
            recv_ty,
            prop,
        } = target;

        if let Some(res) =
            self.try_check_builtin_syntax_or_range(expr_id, &target, call_args, args, env)
        {
            return Some(res);
        }

        if let Some(res) = self.try_infer_object_or_dom_node_method(target, args, env) {
            return Some(res);
        }

        if prop == "createElementNS"
            && args.len() >= 2
            && (self.is_document_type(recv_ty)
                || matches!(
                    &self.hir.exprs[receiver.0 as usize],
                    Expr::Ident { ref_id }
                        if &*self.hir.references[ref_id.0 as usize].name == "document"
                            && self.hir.references[ref_id.0 as usize].resolved.is_none()
                ))
        {
            let mut arg_tys = Vec::with_capacity(args.len());
            for &arg in args {
                arg_tys.push(self.infer_expr(arg, env, None));
            }
            if let Some(mty) = lookup_member_on_type(&mut self.store, recv_ty, prop) {
                self.record_expr(callee, mty);
            }
            if let (Ty::StringLiteral(ns), Ty::StringLiteral(tag)) = (
                self.store.get(arg_tys[0]).clone(),
                self.store.get(arg_tys[1]).clone(),
            ) && &*ns == "http://www.w3.org/2000/svg"
            {
                if let Some(elem_ty) =
                    crate::stdlib_bridge::svg_tag_name_element_type(&mut self.store, &tag)
                {
                    return Some(elem_ty);
                }
                return Some(crate::stdlib_bridge::ensure_stdlib_nominal(
                    &mut self.store,
                    "SVGElement",
                ));
            }
            return Some(crate::stdlib_bridge::ensure_stdlib_nominal(
                &mut self.store,
                "Element",
            ));
        }

        if let Expr::Ident { ref_id } = self.hir.exprs[receiver.0 as usize]
            && &*self.hir.references[ref_id.0 as usize].name == "document"
            && self.hir.references[ref_id.0 as usize].resolved.is_none()
            && matches!(prop, "createElement" | "querySelector" | "getElementById")
            && let Some(&arg0) = args.first()
            && let Expr::Str(tag) = self.hir.exprs[arg0.0 as usize].clone()
        {
            let _ = self.infer_expr(arg0, env, None);
            for &extra in args.iter().skip(1) {
                let _ = self.infer_expr(extra, env, None);
            }
            if let Some(mty) = lookup_member_on_type(&mut self.store, recv_ty, prop) {
                self.record_expr(callee, mty);
            }
            if prop == "getElementById" {
                if let Some(elem_ty) = self.lookup_html_id_type(&tag) {
                    return Some(elem_ty);
                }
            } else if prop == "querySelector"
                && let Some(id) = tag.strip_prefix('#')
                && !id.is_empty()
                && !id.contains([' ', '.', '>', '+', '~', '[', ':', ','])
                && let Some(elem_ty) = self.lookup_html_id_type(id)
            {
                return Some(elem_ty);
            } else if prop != "getElementById"
                && let Some(elem_ty) =
                    crate::stdlib_bridge::tag_name_element_type(&mut self.store, &tag)
            {
                if prop == "createElement" {
                    return Some(elem_ty);
                }
                return Some(self.store.union([elem_ty, TypeStore::NULL]));
            }
        }

        if prop == "getContext"
            && self.is_canvas_type(recv_ty)
            && let Some(&arg0) = args.first()
            && let Expr::Str(kind) = self.hir.exprs[arg0.0 as usize].clone()
        {
            let _ = self.infer_expr(arg0, env, None);
            for &extra in args.iter().skip(1) {
                let _ = self.infer_expr(extra, env, None);
            }
            if let Some(mty) = lookup_member_on_type(&mut self.store, recv_ty, prop) {
                self.record_expr(callee, mty);
            }
            if let Some(ctx_ty) = self.canvas_context_type(&kind) {
                return Some(ctx_ty);
            }
        }

        if prop == "exec"
            && !args.is_empty()
            && let Some(ret) = self.try_infer_regex_exec(callee, receiver, recv_ty, prop, args, env)
        {
            return Some(ret);
        }

        if let Expr::Ident { ref_id } = self.hir.exprs[receiver.0 as usize]
            && &*self.hir.references[ref_id.0 as usize].name == "Date"
            && self.hir.references[ref_id.0 as usize].resolved.is_none()
            && prop == "now"
        {
            if let Some(mty) = lookup_member_on_type(&mut self.store, recv_ty, prop) {
                self.record_expr(callee, mty);
            }
            return Some(self.store.refined_number(NumDomain::closed(
                0.0,
                8_640_000_000_000_000.0,
                true,
                crate::domain::NanState::Absent,
            )));
        }

        if let Expr::Ident { ref_id } = self.hir.exprs[receiver.0 as usize]
            && &*self.hir.references[ref_id.0 as usize].name == "Symbol"
            && prop == "for"
            && let Some(&arg0) = args.first()
        {
            let arg_ty = self.infer_expr(arg0, env, None);
            if let Ty::StringLiteral(key) = self.store.get(arg_ty).clone() {
                return Some(self.store.refined_symbol(SymbolDomain::Registered(key)));
            }
            return Some(TypeStore::SYMBOL);
        }

        if self.is_json_ident(receiver)
            && let Some(ret) = self.try_infer_json_method(expr_id, callee, recv_ty, prop, args, env)
        {
            return Some(ret);
        }

        if let Expr::Ident { ref_id } = self.hir.exprs[receiver.0 as usize]
            && &*self.hir.references[ref_id.0 as usize].name == "Math"
            && self.hir.references[ref_id.0 as usize].resolved.is_none()
        {
            let mut arg_tys = Vec::with_capacity(call_args.len());
            for &arg in call_args {
                let raw = self.infer_expr(arg.expr_id(), env, None);
                let at = if arg.is_spread() {
                    self.unpack_spread_elem(raw)
                } else {
                    raw
                };
                arg_tys.push(at);
            }
            for (&arg, &at) in call_args.iter().zip(arg_tys.iter()) {
                if !self.store.is_assignable(at, TypeStore::NUMBER) {
                    self.emit(
                        TypeDiagCode::TypeMismatch,
                        arg.expr_id(),
                        format!(
                            "Argument of type `{}` is not assignable to parameter of type `number`",
                            self.store.display(at)
                        ),
                        None,
                    );
                }
            }
            if let Some(mty) = lookup_member_on_type(&mut self.store, recv_ty, prop) {
                self.record_expr(callee, mty);
            }
            let first_nd = arg_tys.first().and_then(|&t| self.store.as_num_domain(t));
            if let Some(nd) = first_nd.as_ref()
                && !nd.is_bottom()
                && nd.nan == crate::domain::NanState::Absent
                && !nd.intervals.is_empty()
            {
                let always_nan = match prop {
                    "sqrt" | "log" | "log10" | "log2" => nd.intervals.iter().all(|iv| {
                        matches!(iv.hi.val, crate::domain::BoundVal::Finite(bits) if f64::from_bits(bits) < 0.0)
                    }),
                    "acos" | "asin" => nd.intervals.iter().all(|iv| {
                        let lo_gt_1 = matches!(iv.lo.val, crate::domain::BoundVal::Finite(bits) if f64::from_bits(bits) > 1.0);
                        let hi_lt_neg1 = matches!(iv.hi.val, crate::domain::BoundVal::Finite(bits) if f64::from_bits(bits) < -1.0);
                        lo_gt_1 || hi_lt_neg1
                    }),
                    _ => false,
                };
                if always_nan {
                    self.emit(
                        TypeDiagCode::NanArithmetic,
                        expr_id,
                        format!(
                            "Math.{prop} on `{}` always produces NaN",
                            self.store.display(arg_tys[0])
                        ),
                        None,
                    );
                    return Some(self.store.refined_number(NumDomain::explicit_nan()));
                }
            }
            let res_nd = match (prop, first_nd) {
                ("floor", Some(nd)) => Some(nd.math_floor()),
                ("ceil", Some(nd)) => Some(nd.math_ceil()),
                ("trunc", Some(nd)) => Some(nd.math_trunc()),
                ("round", Some(nd)) => Some(nd.math_round()),
                ("abs", Some(nd)) => Some(nd.math_abs()),
                ("sqrt", Some(nd)) => Some(nd.math_sqrt()),
                ("min", Some(first)) => {
                    let mut acc = first;
                    for &at in arg_tys.iter().skip(1) {
                        if let Some(nd) = self.store.as_num_domain(at) {
                            acc = acc.math_min(&nd);
                        } else {
                            return Some(TypeStore::NUMBER);
                        }
                    }
                    Some(acc)
                }
                ("max", Some(first)) => {
                    let mut acc = first;
                    for &at in arg_tys.iter().skip(1) {
                        if let Some(nd) = self.store.as_num_domain(at) {
                            acc = acc.math_max(&nd);
                        } else {
                            return Some(TypeStore::NUMBER);
                        }
                    }
                    Some(acc)
                }
                _ => None,
            };
            if let Some(nd) = res_nd {
                return Some(self.store.refined_number(nd));
            }
            if prop == "random" {
                return Some(self.store.refined_number(NumDomain::unit_open_hi()));
            }
            return Some(TypeStore::NUMBER);
        }

        if matches!(prop, "trim" | "trimStart" | "trimEnd")
            && let Some(sd) = self.store.as_str_domain(recv_ty)
        {
            if let Some(mty) = lookup_member_on_type(&mut self.store, recv_ty, prop) {
                self.record_expr(callee, mty);
            }
            let trimmed = sd.trim();
            return Some(self.store.refined_string(trimmed));
        }

        if matches!(
            self.store.get(recv_ty),
            Ty::Number | Ty::NumberLiteral(_) | Ty::RefinedNumber(_)
        ) && matches!(
            prop,
            "toFixed" | "toExponential" | "toPrecision" | "toString"
        ) {
            if let Some(mty) = lookup_member_on_type(&mut self.store, recv_ty, prop) {
                self.record_expr(callee, mty);
            }
            let arg_ty = args.first().map(|&a| self.infer_expr(a, env, None));
            for &extra in args.iter().skip(1) {
                let _ = self.infer_expr(extra, env, None);
            }
            let arg_nd = arg_ty.and_then(|t| self.store.as_num_domain(t));
            if let Some(check) = crate::builtins::exceptions::check_number_range_method(
                prop,
                arg_nd,
                !args.is_empty(),
            ) {
                self.record_range_check(expr_id, check);
                if matches!(
                    check,
                    crate::builtins::exceptions::RangeCheckResult::AlwaysThrows { .. }
                ) {
                    return Some(TypeStore::NEVER);
                }
            }
            return Some(TypeStore::STRING);
        }

        if let Expr::Ident { ref_id } = self.hir.exprs[receiver.0 as usize]
            && &*self.hir.references[ref_id.0 as usize].name == "AbortSignal"
            && self.hir.references[ref_id.0 as usize].resolved.is_none()
            && matches!(prop, "timeout" | "abort" | "any")
        {
            if let Some(mty) = lookup_member_on_type(&mut self.store, recv_ty, prop) {
                self.record_expr(callee, mty);
            }
            let mut arg_tys = Vec::with_capacity(args.len());
            for &arg in args {
                arg_tys.push(self.infer_expr(arg, env, None));
            }
            match prop {
                "timeout" => {
                    if let Some(&arg0) = args.first()
                        && let Some(&ms_ty) = arg_tys.first()
                    {
                        let check =
                            crate::builtins::exceptions::check_abort_timeout(ms_ty, &self.store);
                        self.record_range_check(expr_id, check);
                        if matches!(
                            check,
                            crate::builtins::exceptions::RangeCheckResult::AlwaysThrows { .. }
                        ) {
                            return Some(TypeStore::NEVER);
                        }
                        if !self.store.is_assignable(ms_ty, TypeStore::NUMBER) {
                            self.emit(
                                TypeDiagCode::TypeMismatch,
                                arg0,
                                format!(
                                    "Argument of type `{}` is not assignable to parameter of type `number`",
                                    self.store.display(ms_ty)
                                ),
                                None,
                            );
                        }
                    }
                    if let Some(nom) = self.store.stdlib_nominal_by_name("TimeoutError")
                        && let Some(timeout_err) = self.store.nominal_instance_ty(nom)
                    {
                        return Some(abort_signal_with_reason(&mut self.store, timeout_err));
                    }
                }
                "abort" => {
                    let reason = match arg_tys.first().copied() {
                        None => None,
                        Some(r) if matches!(self.store.get(r), Ty::Undefined | Ty::Void) => None,
                        Some(r) => Some(r),
                    };
                    if let Some(r) = reason {
                        return Some(abort_signal_with_reason(&mut self.store, r));
                    }
                    if let Some(nom) = self.store.stdlib_nominal_by_name("AbortError")
                        && let Some(abort_err) = self.store.nominal_instance_ty(nom)
                    {
                        return Some(abort_signal_with_reason(&mut self.store, abort_err));
                    }
                }
                "any" => {
                    if let Some(&signals_ty) = arg_tys.first() {
                        if let Some(&arg0) = args.first()
                            && !self.store.is_gradual(signals_ty)
                            && !matches!(self.store.get(signals_ty), Ty::Unknown)
                            && self.store.iterable_elem_ty(signals_ty).is_none()
                        {
                            self.emit(
                                TypeDiagCode::TypeMismatch,
                                arg0,
                                format!(
                                    "Argument of type `{}` is not assignable to parameter of type `Iterable<AbortSignal>`",
                                    self.store.display(signals_ty)
                                ),
                                None,
                            );
                        }
                        let items = match self.store.get(signals_ty).clone() {
                            Ty::Tuple(elems) => elems,
                            Ty::Array(elem) => match self.store.get(elem).clone() {
                                Ty::Union(members) => members,
                                _ => vec![elem],
                            },
                            _ => Vec::new(),
                        };
                        let mut reasons = Vec::new();
                        for item in items {
                            if let Some(r) = self.extract_signal_reason(item) {
                                reasons.push(r);
                            }
                        }
                        if !reasons.is_empty() {
                            let union_reason = self.store.union(reasons);
                            return Some(abort_signal_with_reason(&mut self.store, union_reason));
                        }
                    }
                    if let Some(nom) = self.store.stdlib_nominal_by_name("AbortSignal")
                        && let Some(base) = self.store.nominal_instance_ty(nom)
                    {
                        return Some(base);
                    }
                }
                _ => {}
            }
        }

        if let Expr::Ident { ref_id } = self.hir.exprs[receiver.0 as usize]
            && &*self.hir.references[ref_id.0 as usize].name == "Array"
            && self.hir.references[ref_id.0 as usize].resolved.is_none()
            && prop == "from"
            && let Some(&arg0) = args.first()
        {
            if let Some(mty) = lookup_member_on_type(&mut self.store, recv_ty, prop) {
                self.record_expr(callee, mty);
            }
            let arg0_ty = self.infer_expr(arg0, env, None);
            let elem_ty = self
                .store
                .iterable_elem_ty(arg0_ty)
                .unwrap_or_else(|| self.placeholder_ty());
            let out_elem = if let Some(&map_expr) = args.get(1) {
                let ctx_sig = FnSig::simple(
                    vec![
                        ParamTy {
                            name: "v".into(),
                            ty: elem_ty,
                            optional: false,
                        },
                        ParamTy {
                            name: "k".into(),
                            ty: TypeStore::NUMBER,
                            optional: true,
                        },
                    ],
                    None,
                    TypeStore::UNKNOWN,
                );
                let cb_ty =
                    if let Expr::Function(func) = self.hir.exprs[map_expr.0 as usize].clone() {
                        let ty = self.infer_sync_callback(&func, env, Some(&ctx_sig));
                        self.record_expr(map_expr, ty)
                    } else {
                        if let Expr::Ident { ref_id } = self.hir.exprs[map_expr.0 as usize]
                            && let Some(b) = self.hir.references[ref_id.0 as usize].resolved
                            && self.can_eagerly_infer_frame_fn(b)
                        {
                            self.infer_frame_fn_decl(b, env, false);
                        }
                        let ctx_cb = self.store.function(ctx_sig);
                        self.infer_expr(map_expr, env, Some(ctx_cb))
                    };
                for &extra in args.iter().skip(2) {
                    let _ = self.infer_expr(extra, env, None);
                }
                let cb_ret = match self.store.get(cb_ty) {
                    Ty::Callable(c) => c
                        .call_sigs
                        .first()
                        .map(|s| s.ret)
                        .unwrap_or_else(|| self.placeholder_ty()),
                    _ => self.placeholder_ty(),
                };
                let cb_ret = self.eval_callback_summary_ret(
                    expr_id,
                    map_expr,
                    cb_ty,
                    cb_ret,
                    &[elem_ty, TypeStore::NUMBER],
                );
                self.store.widen_union_literals(cb_ret)
            } else {
                elem_ty
            };
            return Some(self.store.array(out_elem));
        }

        if let Expr::Ident { ref_id } = self.hir.exprs[receiver.0 as usize]
            && &*self.hir.references[ref_id.0 as usize].name == "Promise"
            && self.hir.references[ref_id.0 as usize].resolved.is_none()
            && matches!(prop, "resolve" | "all" | "allSettled" | "race")
        {
            let ret = match prop {
                "resolve" => {
                    let inner = if let Some(&arg0) = args.first() {
                        let at = self.infer_expr(arg0, env, None);
                        let widened = self.store.widen_union_literals(at);
                        self.store.awaited(widened)
                    } else {
                        TypeStore::VOID
                    };
                    self.store.promise(inner)
                }
                "all" => {
                    let inner = if let Some(&arg0) = args.first() {
                        let at = self.infer_expr(arg0, env, None);
                        if let Ty::Tuple(items) = self.store.get(at).clone() {
                            let awaited_items: Vec<TypeId> =
                                items.into_iter().map(|i| self.store.awaited(i)).collect();
                            self.store.intern(Ty::Tuple(awaited_items))
                        } else {
                            let elem = self
                                .store
                                .iterable_elem_ty(at)
                                .unwrap_or(TypeStore::UNKNOWN);
                            let val_ty = self.store.awaited(elem);
                            self.store.array(val_ty)
                        }
                    } else {
                        self.store.array(TypeStore::UNKNOWN)
                    };
                    self.store.promise(inner)
                }
                "allSettled" => {
                    let val_ty = if let Some(&arg0) = args.first() {
                        let at = self.infer_expr(arg0, env, None);
                        let elem = self
                            .store
                            .iterable_elem_ty(at)
                            .unwrap_or(TypeStore::UNKNOWN);
                        self.store.awaited(elem)
                    } else {
                        TypeStore::UNKNOWN
                    };
                    let fulfilled_lit = self.store.string_lit("fulfilled");
                    let rejected_lit = self.store.string_lit("rejected");
                    let fulfilled = self.store.object(vec![
                        crate::ty::PropTy {
                            name: "status".into(),
                            ty: fulfilled_lit,
                            optional: false,
                            readonly: false,
                            visibility: crate::ty::PropVisibility::Public,
                        },
                        crate::ty::PropTy {
                            name: "value".into(),
                            ty: val_ty,
                            optional: false,
                            readonly: false,
                            visibility: crate::ty::PropVisibility::Public,
                        },
                    ]);
                    let rejected = self.store.object(vec![
                        crate::ty::PropTy {
                            name: "status".into(),
                            ty: rejected_lit,
                            optional: false,
                            readonly: false,
                            visibility: crate::ty::PropVisibility::Public,
                        },
                        crate::ty::PropTy {
                            name: "reason".into(),
                            ty: TypeStore::UNKNOWN,
                            optional: false,
                            readonly: false,
                            visibility: crate::ty::PropVisibility::Public,
                        },
                    ]);
                    let settled = self.store.union([fulfilled, rejected]);
                    let arr = self.store.array(settled);
                    self.store.promise(arr)
                }
                "race" => {
                    let val_ty = if let Some(&arg0) = args.first() {
                        let at = self.infer_expr(arg0, env, None);
                        let elem = self
                            .store
                            .iterable_elem_ty(at)
                            .unwrap_or(TypeStore::UNKNOWN);
                        self.store.awaited(elem)
                    } else {
                        TypeStore::UNKNOWN
                    };
                    self.store.promise(val_ty)
                }
                _ => return None,
            };
            let fn_sig_ty = self.store.function(FnSig::simple(vec![], None, ret));
            self.record_expr(callee, fn_sig_ty);
            return Some(ret);
        }

        if matches!(self.store.get(recv_ty), Ty::String | Ty::StringLiteral(_))
            && prop == "replace"
            && let Some(&search_expr) = args.first()
            && let Some(&cb_expr) = args.get(1)
            && let Expr::Function(func) = self.hir.exprs[cb_expr.0 as usize].clone()
        {
            if let Some(mty) = lookup_member_on_type(&mut self.store, recv_ty, prop) {
                self.record_expr(callee, mty);
            }
            let _ = self.infer_expr(search_expr, env, None);
            let ctx_sig = FnSig::simple(
                vec![ParamTy {
                    name: "match".into(),
                    ty: TypeStore::STRING,
                    optional: false,
                }],
                Some(TypeStore::UNKNOWN),
                TypeStore::STRING,
            );
            let cb_ty = self.infer_sync_callback(&func, env, Some(&ctx_sig));
            self.record_expr(cb_expr, cb_ty);
            return Some(TypeStore::STRING);
        }

        if let Some(ret) = self.try_infer_collection_hof(
            expr_id, callee, receiver, recv_ty, prop, args, env, contextual,
        ) {
            return Some(ret);
        }

        if let Expr::Ident { ref_id } = self.hir.exprs[receiver.0 as usize]
            && &*self.hir.references[ref_id.0 as usize].name == "crypto"
            && self.hir.references[ref_id.0 as usize].resolved.is_none()
            && prop == "randomUUID"
        {
            if let Some(mty) = lookup_member_on_type(&mut self.store, recv_ty, prop) {
                self.record_expr(callee, mty);
            }
            for &extra in args {
                let _ = self.infer_expr(extra, env, None);
            }
            return Some(TypeStore::STRING);
        }

        if let Ty::Promise(inner_ty) = self.store.get(recv_ty).clone()
            && matches!(prop, "then" | "catch" | "finally")
        {
            if let Some(mty) = lookup_member_on_type(&mut self.store, recv_ty, prop) {
                self.record_expr(callee, mty);
            }
            let recv_rejects = self.lookup_expr_rejects(receiver);
            let mut out_rejects: Vec<TypeId> = Vec::new();
            let cb_ret = if let Some(&cb_expr) = args.first() {
                let cb_param_ty = if prop == "then" {
                    inner_ty
                } else {
                    TypeStore::UNKNOWN
                };
                let ctx_sig = FnSig::simple(
                    vec![ParamTy {
                        name: "value".into(),
                        ty: cb_param_ty,
                        optional: false,
                    }],
                    None,
                    TypeStore::UNKNOWN,
                );
                let ctx_cb = self.store.function(ctx_sig.clone());
                let cb_ty = if prop == "then"
                    && !self.options.strict
                    && !self.suppress_diagnostics
                    && let Expr::Function(func) = self.hir.exprs[cb_expr.0 as usize].clone()
                    && self.fn_affects_uninit_placeholder(&func)
                {
                    let ty =
                        self.infer_deferred_callback(cb_expr, &func, env, Some(&ctx_sig), false);
                    self.record_expr(cb_expr, ty)
                } else {
                    if let Expr::Ident { ref_id } = self.hir.exprs[cb_expr.0 as usize]
                        && let Some(b) = self.hir.references[ref_id.0 as usize].resolved
                        && self.can_eagerly_infer_frame_fn(b)
                    {
                        self.infer_frame_fn_decl(b, env, false);
                    }
                    self.infer_expr(cb_expr, env, Some(ctx_cb))
                };
                if prop == "then"
                    && let Ty::Callable(c) = self.store.get(cb_ty).clone()
                    && let Some(sig) = c.call_sigs.first()
                    && let Some(p0) = sig.params.first()
                    && !self.store.is_gradual(cb_param_ty)
                    && !matches!(self.store.get(cb_param_ty), Ty::Unknown)
                    && !self.store.is_gradual(p0.ty)
                    && !matches!(self.store.get(p0.ty), Ty::Unknown)
                {
                    let ok = if p0.optional {
                        self.store.is_assignable_to_optional(cb_param_ty, p0.ty)
                    } else {
                        self.store.is_assignable(cb_param_ty, p0.ty)
                    };
                    if !ok {
                        self.emit(
                            TypeDiagCode::TypeMismatch,
                            cb_expr,
                            format!(
                                "Argument of type `{}` is not assignable to parameter `{}` of type `{}`",
                                self.store.display(cb_param_ty),
                                p0.name,
                                self.store.display(p0.ty)
                            ),
                            None,
                        );
                    }
                }
                if let Ty::Callable(c) = self.store.get(cb_ty)
                    && let Some(sig) = c.call_sigs.first()
                    && sig.this_ty.is_some()
                {
                    self.emit(
                        TypeDiagCode::UnboundMethod,
                        cb_expr,
                        format!("Passing method requiring `this` to `.{prop}()` drops `this`"),
                        Some("Bind with `.bind(obj)` or wrap in an arrow function".to_string()),
                    );
                }
                if let Ty::Callable(c) = self.store.get(cb_ty)
                    && let Some(sig) = c.call_sigs.first()
                {
                    out_rejects.extend(sig.throws.iter().copied());
                    out_rejects.extend(sig.rejects.iter().copied());
                    if prop == "then" {
                        self.eval_callback_summary_ret(
                            expr_id,
                            cb_expr,
                            cb_ty,
                            sig.ret,
                            &[cb_param_ty],
                        )
                    } else {
                        sig.ret
                    }
                } else {
                    self.placeholder_ty()
                }
            } else {
                inner_ty
            };
            let has_on_rejected = if prop == "then"
                && let Some(&rej_expr) = args.get(1)
            {
                let reason_ty = if recv_rejects.is_empty() {
                    TypeStore::UNKNOWN
                } else {
                    self.store.union(recv_rejects.clone())
                };
                let ctx_rej = self.store.function(FnSig::simple(
                    vec![ParamTy {
                        name: "reason".into(),
                        ty: reason_ty,
                        optional: false,
                    }],
                    None,
                    TypeStore::UNKNOWN,
                ));
                let rej_ty = self.infer_expr(rej_expr, env, Some(ctx_rej));
                if let Ty::Callable(c) = self.store.get(rej_ty)
                    && let Some(sig) = c.call_sigs.first()
                {
                    out_rejects.extend(sig.throws.iter().copied());
                    out_rejects.extend(sig.rejects.iter().copied());
                }
                true
            } else {
                false
            };
            let propagates = prop == "finally" || (prop == "then" && !has_on_rejected);
            if propagates && !recv_rejects.is_empty() {
                out_rejects.extend(recv_rejects);
            }
            if !out_rejects.is_empty() {
                let deduped = self.dedup_types_by_name(out_rejects);
                self.expr_rejects.insert(expr_id, deduped);
            }
            let awaited_ret = if prop == "finally" {
                inner_ty
            } else {
                self.store.awaited(cb_ret)
            };
            return Some(self.store.promise(awaited_ret));
        }

        None
    }
}
