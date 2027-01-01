mod construct;
mod construct_special;
mod construct_summary;
mod exceptions_dispatch;
mod fn_proto;
mod hof;
mod invoke;
mod json;
mod member;
mod object_builtins;
mod overload;
mod promisify;
mod regex;
mod sig;
mod special;
mod special_builtins;
mod variance;
mod weak_checks;

use lyze_hir::{CallArg, Expr, ExprId};

use crate::domain::{NumDomain, SymbolDomain};
use crate::ty::{FnCallKind, FnSig, Ty, TypeId, TypeStore};

use super::{FlowEnv, InferCtx, TypeDiagCode};

impl<'a> InferCtx<'a> {
    pub(super) fn infer_call(
        &mut self,
        expr_id: ExprId,
        callee: ExprId,
        args: &[CallArg],
        optional: bool,
        env: &mut FlowEnv,
        contextual: Option<TypeId>,
    ) -> TypeId {
        if let Some(prom_ret) = self.try_infer_util_promisify(callee, args, env) {
            return prom_ret;
        }
        if matches!(self.hir.exprs[callee.0 as usize], Expr::Super) {
            for &arg in args {
                let _ = self.infer_expr(arg.expr_id(), env, None);
            }
            if env.super_initialized.is_some() {
                env.super_initialized = Some(true);
            }
            let this_ty = self
                .this_stack
                .last()
                .copied()
                .unwrap_or(TypeStore::UNKNOWN);
            self.record_expr(callee, this_ty);
            return this_ty;
        }
        let pre_member = if let Expr::Member {
            object: receiver,
            prop,
            optional: mem_opt,
        } = self.hir.exprs[callee.0 as usize].clone()
        {
            let recv_ty = if mem_opt {
                self.infer_optional_chain_base(receiver, env)
            } else {
                if !self.is_unconditional_entry_flow() {
                    self.mark_unguarded_dynamic_param_use(receiver, env);
                }
                self.infer_expr(receiver, env, None)
            };
            if let Some(fp_ret) =
                self.try_infer_fn_proto_call(expr_id, callee, recv_ty, &prop, args, env)
            {
                return if mem_opt && self.store.is_nullable(recv_ty) {
                    self.store.union([fp_ret, TypeStore::UNDEFINED])
                } else {
                    fp_ret
                };
            }
            if let Some(special_ret) = self.try_infer_special_method(
                expr_id,
                special::MethodTarget {
                    callee,
                    receiver,
                    recv_ty,
                    prop: &prop,
                },
                args,
                env,
                contextual,
            ) {
                if matches!(
                    self.store.get(self.expr_types[callee.0 as usize]),
                    Ty::Unknown
                ) {
                    let recv_ty = self.expr_types[receiver.0 as usize];
                    if let Some(m_ty) =
                        crate::builtins::lookup_member_on_type(&mut self.store, recv_ty, &prop)
                    {
                        self.record_expr(callee, m_ty);
                    }
                }
                return if mem_opt && self.store.is_nullable(self.expr_types[receiver.0 as usize]) {
                    self.store.union([special_ret, TypeStore::UNDEFINED])
                } else {
                    special_ret
                };
            }
            Some((receiver, recv_ty, prop, mem_opt))
        } else {
            None
        };

        if let Expr::Ident { ref_id } = self.hir.exprs[callee.0 as usize]
            && self.hir.references[ref_id.0 as usize].resolved.is_none()
        {
            let name = self.hir.references[ref_id.0 as usize].name.clone();
            if &*name == "require" {
                for &arg in args {
                    let _ = self.infer_expr(arg.expr_id(), env, None);
                }
                if args.len() == 1
                    && !args[0].is_spread()
                    && let Expr::Str(spec) = &self.hir.exprs[args[0].expr_id().0 as usize]
                    && let Some(exported) = self.cjs_requires.get(spec.as_ref()).cloned()
                {
                    return crate::ty::import_ty(&mut self.store, &exported);
                }
                return TypeStore::DYNAMIC_UNRESOLVED;
            }
            if &*name == "String" {
                return self.try_infer_string_call(expr_id, callee, args, env);
            }
            if &*name == "Symbol" {
                let id = self.next_symbol_id;
                self.next_symbol_id = self.next_symbol_id.wrapping_add(1);
                for &arg in args {
                    let _ = self.infer_expr(arg.expr_id(), env, None);
                }
                if let Some(&g_ty) = self.builtins.globals.get(&*name) {
                    self.record_expr(callee, g_ty);
                }
                return self.store.refined_symbol(SymbolDomain::Unique(id));
            }
            if matches!(
                name.as_ref(),
                "btoa"
                    | "atob"
                    | "decodeURI"
                    | "decodeURIComponent"
                    | "encodeURI"
                    | "encodeURIComponent"
                    | "structuredClone"
            ) && args.len() == 1
            {
                let mut arg_tys = Vec::with_capacity(args.len());
                for &arg in args {
                    arg_tys.push(self.infer_expr(arg.expr_id(), env, None));
                }
                if self.check_builtin_global_syntax(expr_id, &name, &arg_tys) {
                    if let Some(&g_ty) = self.builtins.globals.get(&*name) {
                        self.record_expr(callee, g_ty);
                    }
                    return TypeStore::NEVER;
                }
            }
            if &*name == "BigInt" {
                let mut arg_tys = Vec::with_capacity(args.len());
                for &arg in args {
                    arg_tys.push(self.infer_expr(arg.expr_id(), env, None));
                }
                if let Some(&g_ty) = self.builtins.globals.get(&*name) {
                    self.record_expr(callee, g_ty);
                }
                if let Some(&arg0) = arg_tys.first()
                    && let Some(check) =
                        crate::builtins::exceptions::check_bigint_arg(arg0, &self.store)
                {
                    self.record_range_check(expr_id, check);
                    if matches!(
                        check,
                        crate::builtins::exceptions::RangeCheckResult::AlwaysThrows { .. }
                    ) {
                        return TypeStore::NEVER;
                    }
                }
                return TypeStore::BIGINT;
            }
            if matches!(&*name, "Number" | "parseInt") {
                if let Some(&g_ty) = self.builtins.globals.get(&*name) {
                    self.record_expr(callee, g_ty);
                }
                if let Some(&arg0) = args.first() {
                    let arg_ty = self.infer_expr(arg0.expr_id(), env, None);
                    for &extra in args.iter().skip(1) {
                        let _ = self.infer_expr(extra.expr_id(), env, None);
                    }
                    if let Some(sd) = self.store.as_str_domain(arg_ty) {
                        if &*name == "Number" {
                            return self.store.refined_number(sd.to_number_domain());
                        }
                        return self.store.refined_number(NumDomain::top_explicit_nan());
                    }
                    if let Some(nd) = self.store.as_num_domain(arg_ty) {
                        return self.store.refined_number(nd);
                    }
                    return self.store.refined_number(NumDomain::top_explicit_nan());
                }
                return self.store.number_lit(0.0f64.to_bits());
            }
        }

        let setup_fn_ty = if let Expr::Ident { ref_id } = self.hir.exprs[callee.0 as usize]
            && let Some(fn_b) = self.hir.references[ref_id.0 as usize].resolved
        {
            self.maybe_run_sync_setup_call(fn_b, env)
        } else {
            None
        };

        let mem_optional = pre_member.as_ref().is_some_and(|(_, _, _, m)| *m);
        let map_and_weak_info = pre_member
            .as_ref()
            .map(|(receiver, recv_ty, prop, _)| (*receiver, *recv_ty, prop.clone()));
        let callee_ty = if let Some((receiver, recv_ty, prop, mem_opt)) = pre_member {
            if let Some(obj_path) = self.extract_access_path(receiver)
                && let Some(full_path) = obj_path.extend(prop.clone())
                && let Some(narrowed) = env.get_path(&full_path)
            {
                self.record_expr(callee, narrowed)
            } else {
                self.infer_member_callee(callee, receiver, recv_ty, &prop, mem_opt, env)
            }
        } else if let Expr::Function(func) = self.hir.exprs[callee.0 as usize].clone() {
            let has_jsdoc_params = self
                .hir
                .expr_jsdoc
                .iter()
                .find(|(e, _)| *e == callee)
                .is_some_and(|(_, j)| !j.params.is_empty());
            let ctx_sig = if !args.is_empty() && !has_jsdoc_params {
                let params: Vec<crate::ty::ParamTy> = args
                    .iter()
                    .enumerate()
                    .map(|(i, arg)| {
                        let raw = self.infer_expr(arg.expr_id(), env, None);
                        let ty = self.widen_iife_arg_ty(raw);
                        crate::ty::ParamTy {
                            name: func
                                .params
                                .get(i)
                                .and_then(|p| p.binding)
                                .map(|b| self.hir.bindings[b.0 as usize].name.clone())
                                .unwrap_or_else(|| format!("arg{i}").into()),
                            ty,
                            optional: false,
                        }
                    })
                    .collect();
                Some(FnSig::simple(params, None, TypeStore::UNKNOWN))
            } else {
                None
            };
            let ty = self.infer_sync_callback(&func, env, ctx_sig.as_ref());
            self.record_expr(callee, ty)
        } else if let Some(ty) = setup_fn_ty {
            self.record_expr(callee, ty)
        } else {
            self.infer_expr(callee, env, None)
        };
        let (callee_prop, callee_name) = match &self.hir.exprs[callee.0 as usize] {
            Expr::Member { prop, .. } => (Some(prop.as_ref()), None),
            Expr::Ident { ref_id } => (
                None,
                Some(self.hir.references[ref_id.0 as usize].name.as_ref()),
            ),
            _ => (None, None),
        };
        let is_deferred_call = !super::lifecycle::is_sync_callback_call(callee_prop);
        let is_entrypoint_call =
            super::lifecycle::is_entrypoint_callback_call(callee_prop, callee_name);
        if !optional {
            if !self.is_unconditional_entry_flow() {
                self.mark_unguarded_dynamic_param_use(callee, env);
            }
            self.check_certified_dynamic_use(expr_id, callee, callee_ty, env, "function call");
        }
        if optional && self.store.is_nullable(callee_ty) {
            let non_null = self.store.remove_nullish(callee_ty);
            if matches!(self.store.get(non_null), Ty::Never) {
                return TypeStore::UNDEFINED;
            }
            self.cond_eval_depth += 1;
            let inner = self.check_and_call(
                expr_id,
                callee,
                non_null,
                args,
                is_deferred_call,
                is_entrypoint_call,
                env,
                contextual,
            );
            self.cond_eval_depth -= 1;
            return self.store.union([inner, TypeStore::UNDEFINED]);
        }
        if !optional && self.is_strict_nullish_deref(callee_ty) {
            self.emit(
                TypeDiagCode::NullableAccess,
                callee,
                self.format_nullable_access("Value", callee_ty),
                Some("Check for null/undefined before calling or use `?.()`".to_string()),
            );
            let non_null = self.store.remove_nullish(callee_ty);
            if matches!(self.store.get(non_null), Ty::Never) {
                return TypeStore::UNDEFINED;
            }
            return self.check_and_call(
                expr_id,
                callee,
                non_null,
                args,
                is_deferred_call,
                is_entrypoint_call,
                env,
                contextual,
            );
        }
        if optional || mem_optional {
            self.cond_eval_depth += 1;
        }
        let call_ret = if let Some((receiver, _, ref prop)) = map_and_weak_info
            && self.store.is_gradual(callee_ty)
            && !args.is_empty()
            && !args[0].is_spread()
            && let Some(cb_sig) = self.forward_chain_callback_ctx(receiver, prop, 0)
            && let Expr::Function(func) = self.hir.exprs[args[0].expr_id().0 as usize].clone()
        {
            let cb_ty = self.infer_sync_callback(&func, env, Some(&cb_sig));
            self.record_expr(args[0].expr_id(), cb_ty);
            for a in args.iter().skip(1) {
                let _ = self.infer_expr(a.expr_id(), env, None);
            }
            callee_ty
        } else {
            self.check_and_call(
                expr_id,
                callee,
                callee_ty,
                args,
                is_deferred_call,
                is_entrypoint_call,
                env,
                contextual,
            )
        };
        if optional || mem_optional {
            self.cond_eval_depth -= 1;
        } else if self.is_unconditional_entry_flow() {
            let has_spread = args.iter().any(|a| a.is_spread());
            let arg_tys: Vec<TypeId> = args
                .iter()
                .map(|a| {
                    self.expr_types
                        .get(a.expr_id().0 as usize)
                        .copied()
                        .unwrap_or(TypeStore::UNKNOWN)
                })
                .collect();
            if let Some((receiver, _, prop)) = &map_and_weak_info {
                let arg_exprs: Vec<ExprId> = args.iter().map(|a| a.expr_id()).collect();
                let is_chain_recv = self.resolve_chain_node_for_expr(*receiver).is_some();
                if is_chain_recv {
                    self.record_chain_call_node(
                        expr_id, *receiver, prop, arg_exprs, arg_tys, has_spread, env,
                    );
                } else {
                    let _ = self.record_chain_call_node(
                        expr_id,
                        *receiver,
                        prop,
                        arg_exprs,
                        arg_tys.clone(),
                        has_spread,
                        env,
                    );
                    self.record_method_call_row_demand(*receiver, prop, &arg_tys, has_spread, env);
                    if matches!(
                        prop.as_ref(),
                        "map"
                            | "filter"
                            | "forEach"
                            | "some"
                            | "every"
                            | "find"
                            | "findLast"
                            | "flatMap"
                    ) && let Some(&cb_ty) = arg_tys.first()
                        && let Ty::Callable(c) = self.store.get(cb_ty).clone()
                        && let Some(sig) = c.call_sigs.first()
                        && let Some(p0) = sig.params.first()
                        && self.is_valid_demanded_param_ty(p0.ty)
                    {
                        let elem_d = self.normalize_demanded_param_ty(p0.ty, p0.optional);
                        let arr_d = self.store.array(elem_d);
                        self.record_chain_demand(*receiver, arr_d, false, env);
                    }
                }
            } else {
                self.record_callable_param_demand(callee, &arg_tys, has_spread, env);
            }
        }
        if let Some((receiver, recv_ty, prop)) = map_and_weak_info {
            self.check_weak_collection_method(recv_ty, &prop, args);
            if self.is_map_like_ty(recv_ty) {
                match prop.as_ref() {
                    "delete" => {
                        if let Some(recv_path) = self.extract_access_path(receiver) {
                            let kf = args
                                .first()
                                .and_then(|a| self.map_key_fact_from_expr(a.expr_id()));
                            env.clear_map_has_for_key(&recv_path, kf.as_ref());
                        }
                    }
                    "clear" => {
                        if let Some(recv_path) = self.extract_access_path(receiver) {
                            env.clear_map_has_for_recv(&recv_path);
                        }
                    }
                    "get" => {
                        return self.try_narrow_map_get_result(
                            receiver,
                            recv_ty,
                            &prop,
                            args.first().map(|a| a.expr_id()),
                            call_ret,
                            env,
                        );
                    }
                    _ => {}
                }
            }
        }
        call_ret
    }

    #[allow(clippy::too_many_arguments)]
    fn check_and_call(
        &mut self,
        expr_id: ExprId,
        callee: ExprId,
        callee_ty: TypeId,
        args: &[CallArg],
        is_deferred_call: bool,
        is_entrypoint_call: bool,
        env: &mut FlowEnv,
        contextual: Option<TypeId>,
    ) -> TypeId {
        let arg_ids: Vec<ExprId> = args.iter().map(|a| a.expr_id()).collect();
        let is_expected_throw = self.is_expected_throw_call(expr_id);
        let prev_exp = self.in_expected_throw;
        if is_expected_throw {
            self.in_expected_throw = true;
        }
        let ret = if self.store.is_gradual(callee_ty) {
            for &a in &arg_ids {
                if is_deferred_call
                    && let Expr::Function(func) = self.hir.exprs[a.0 as usize].clone()
                {
                    let ty = self.infer_deferred_callback(a, &func, env, None, is_entrypoint_call);
                    self.record_expr(a, ty);
                } else {
                    let _ = self.infer_expr(a, env, None);
                }
            }
            self.apply_reentrancy_widening_on_call(callee, &arg_ids, None, env);
            Some(callee_ty)
        } else if matches!(self.store.get(callee_ty), Ty::Unknown) {
            for &a in &arg_ids {
                if is_deferred_call
                    && let Expr::Function(func) = self.hir.exprs[a.0 as usize].clone()
                {
                    let ty = self.infer_deferred_callback(a, &func, env, None, is_entrypoint_call);
                    self.record_expr(a, ty);
                } else {
                    let _ = self.infer_expr(a, env, None);
                }
            }
            self.apply_reentrancy_widening_on_call(callee, &arg_ids, None, env);
            Some(TypeStore::UNKNOWN)
        } else {
            None
        };
        if let Some(ret_ty) = ret {
            self.in_expected_throw = prev_exp;
            return ret_ty;
        }
        self.in_expected_throw = prev_exp;

        match self.store.get(callee_ty).clone() {
            Ty::Callable(c) => {
                if c.call_sigs.is_empty() && !c.ctor_sigs.is_empty() {
                    let sig = &c.ctor_sigs[0];
                    if matches!(sig.call_kind, FnCallKind::ClassCtor { .. }) {
                        self.emit(
                            TypeDiagCode::ClassRequiresNew,
                            expr_id,
                            "Class constructor cannot be invoked without `new`".to_string(),
                            Some("Add `new` before the constructor call".to_string()),
                        );
                        let arg_tys: Vec<TypeId> = arg_ids
                            .iter()
                            .map(|&a| self.infer_expr(a, env, None))
                            .collect();
                        self.apply_reentrancy_widening_on_call(callee, &arg_ids, Some(sig), env);
                        return self.instantiate_sig_ret(sig, &arg_tys);
                    }
                    return self.call_fn_sig(
                        expr_id,
                        callee,
                        sig,
                        args,
                        is_deferred_call,
                        is_entrypoint_call,
                        env,
                        contextual,
                    );
                }
                if c.call_sigs.len() == 1 {
                    let sig = &c.call_sigs[0];
                    let has_opt = matches!(
                        self.hir.exprs[callee.0 as usize],
                        Expr::Member { optional: true, .. }
                    );
                    let mut opt_env = if has_opt {
                        let mut cloned = env.clone();
                        self.narrow_optional_callee_bases(callee, &mut cloned);
                        Some(cloned)
                    } else {
                        None
                    };
                    let call_env = opt_env.as_mut().unwrap_or(env);
                    self.call_fn_sig(
                        expr_id,
                        callee,
                        sig,
                        args,
                        is_deferred_call,
                        is_entrypoint_call,
                        call_env,
                        contextual,
                    )
                } else if !c.call_sigs.is_empty() {
                    self.call_overloaded_sigs(
                        expr_id,
                        callee,
                        &c.call_sigs,
                        args,
                        is_deferred_call,
                        is_entrypoint_call,
                        env,
                        contextual,
                    )
                } else {
                    for &a in &arg_ids {
                        let _ = self.infer_expr(a, env, None);
                    }
                    self.emit(
                        TypeDiagCode::NotCallable,
                        expr_id,
                        format!("Type `{}` is not callable", self.store.display(callee_ty)),
                        None,
                    );
                    TypeStore::ERROR
                }
            }
            Ty::Union(members) => {
                let active: Vec<TypeId> = members
                    .into_iter()
                    .filter(|&m| !matches!(self.store.get(m), Ty::Never))
                    .collect();
                if active.is_empty() {
                    return TypeStore::NEVER;
                }
                let all_callable = active.iter().all(|&m| {
                    matches!(
                        self.store.get(m),
                        Ty::Callable(_) | Ty::Any | Ty::Dynamic(_) | Ty::Error
                    ) || (!self.options.strict && matches!(self.store.get(m), Ty::Unknown))
                        || matches!(self.store.get(m), Ty::Object(o) if o.properties.iter().any(|p| p.name.as_ref() == "call"))
                });
                if !all_callable {
                    for &a in &arg_ids {
                        let _ = self.infer_expr(a, env, None);
                    }
                    self.emit(
                        TypeDiagCode::NotCallable,
                        expr_id,
                        format!("Type `{}` is not callable", self.store.display(callee_ty)),
                        None,
                    );
                    return TypeStore::ERROR;
                }
                let fn_sigs: Vec<FnSig> = active
                    .iter()
                    .filter_map(|&m| match self.store.get(m) {
                        Ty::Callable(c) if c.call_sigs.len() == 1 => Some(c.call_sigs[0].clone()),
                        _ => None,
                    })
                    .collect();
                let arg_tys: Vec<TypeId> = args
                    .iter()
                    .enumerate()
                    .map(|(i, &arg)| {
                        let a = arg.expr_id();
                        let ctx = if arg.is_spread() {
                            None
                        } else {
                            let ctx_parts: Vec<TypeId> = fn_sigs
                                .iter()
                                .filter_map(|sig| {
                                    sig.params.get(i).map(|p| p.ty).or(sig.rest_param)
                                })
                                .collect();
                            if ctx_parts.is_empty() {
                                None
                            } else {
                                Some(self.store.union(ctx_parts))
                            }
                        };
                        self.infer_call_arg_expr(callee, args, i, a, env, ctx)
                    })
                    .collect();
                let mut return_types = Vec::with_capacity(active.len());
                let single_fn = fn_sigs.len() == 1;
                for m in active {
                    match self.store.get(m).clone() {
                        Ty::Callable(c) if c.call_sigs.len() == 1 => {
                            let sig = &c.call_sigs[0];
                            if single_fn {
                                self.check_call_sig(expr_id, sig, args, &arg_tys, env);
                            }
                            return_types.push(self.instantiate_sig_ret(sig, &arg_tys));
                        }
                        Ty::Callable(c) if !c.call_sigs.is_empty() => {
                            let matched = c
                                .call_sigs
                                .iter()
                                .find(|sig| self.sig_matches_args(sig, &arg_tys))
                                .or_else(|| c.call_sigs.last());
                            let ret = matched.map_or(self.placeholder_ty(), |s| {
                                self.instantiate_sig_ret(s, &arg_tys)
                            });
                            return_types.push(ret);
                        }
                        Ty::Any | Ty::Dynamic(_) | Ty::Error | Ty::Unknown => {
                            return_types.push(m);
                        }
                        _ => {}
                    }
                }
                self.store.union(return_types)
            }
            _ => {
                for &a in &arg_ids {
                    let _ = self.infer_expr(a, env, None);
                }
                self.emit(
                    TypeDiagCode::NotCallable,
                    expr_id,
                    format!("Type `{}` is not callable", self.store.display(callee_ty)),
                    None,
                );
                TypeStore::ERROR
            }
        }
    }
}
