mod construct;
mod construct_special;
mod hof;
mod member;
mod regex;
mod sig;
mod special;
mod special_builtins;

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
            let recv_ty = self.infer_expr(receiver, env, None);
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

        let callee_ty = if let Some((receiver, recv_ty, prop, mem_opt)) = pre_member {
            if let Some(obj_path) = self.extract_access_path(receiver)
                && let Some(full_path) = obj_path.extend(prop.clone())
                && let Some(narrowed) = env.get_path(&full_path)
            {
                self.record_expr(callee, narrowed)
            } else {
                self.infer_member_with_obj(callee, receiver, recv_ty, &prop, mem_opt, env)
            }
        } else if let Expr::Function(func) = self.hir.exprs[callee.0 as usize].clone() {
            let ty = self.infer_sync_callback(&func, env, None);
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
        if optional && self.store.is_nullable(callee_ty) {
            let non_null = self.store.remove_nullish(callee_ty);
            if matches!(self.store.get(non_null), Ty::Never) {
                return TypeStore::UNDEFINED;
            }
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
                    let arg_tys: Vec<TypeId> = arg_ids
                        .iter()
                        .enumerate()
                        .map(|(idx, &a)| {
                            if is_deferred_call
                                && let Expr::Function(func) = self.hir.exprs[a.0 as usize].clone()
                            {
                                let ty = self.infer_deferred_callback(
                                    a,
                                    &func,
                                    env,
                                    None,
                                    is_entrypoint_call,
                                );
                                return self.record_expr(a, ty);
                            }
                            let ctx = if matches!(self.hir.exprs[a.0 as usize], Expr::Object(_)) {
                                c.call_sigs.iter().find_map(|s| {
                                    let p = s.params.get(idx)?;
                                    match self.store.get(p.ty) {
                                        Ty::Object(o)
                                            if o.properties
                                                .iter()
                                                .any(|pr| self.has_literal_type(pr.ty)) =>
                                        {
                                            Some(p.ty)
                                        }
                                        _ => None,
                                    }
                                })
                            } else {
                                None
                            };
                            self.infer_expr(a, env, ctx)
                        })
                        .collect();
                    self.apply_reentrancy_widening_on_call(callee, &arg_ids, None, env);
                    for sig in &c.call_sigs {
                        if self.sig_matches_args(sig, &arg_tys) {
                            return self.instantiate_sig_ret(sig, &arg_tys);
                        }
                    }
                    let has_spread = args.iter().any(|a| a.is_spread());
                    if !has_spread {
                        self.check_overload_fallback(&c.call_sigs, &arg_ids, &arg_tys);
                    }
                    if let Some(last) = c.call_sigs.last() {
                        self.instantiate_sig_ret(last, &arg_tys)
                    } else {
                        self.placeholder_ty()
                    }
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
                        self.infer_expr(a, env, ctx)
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

    #[allow(clippy::too_many_arguments)]
    fn call_fn_sig(
        &mut self,
        expr_id: ExprId,
        callee: ExprId,
        sig: &FnSig,
        args: &[CallArg],
        is_deferred_call: bool,
        is_entrypoint_call: bool,
        env: &mut FlowEnv,
        contextual: Option<TypeId>,
    ) -> TypeId {
        let arg_ids: Vec<ExprId> = args.iter().map(|a| a.expr_id()).collect();
        if matches!(sig.call_kind, FnCallKind::ClassCtor { .. }) {
            self.emit(
                TypeDiagCode::ClassRequiresNew,
                expr_id,
                "Class constructor cannot be invoked without `new`".to_string(),
                Some("Add `new` before the constructor call".to_string()),
            );
        } else if sig.this_ty.is_some()
            && !matches!(
                self.hir.exprs[callee.0 as usize],
                Expr::Member { .. } | Expr::Super
            )
        {
            self.emit(
                TypeDiagCode::UnboundMethod,
                expr_id,
                "Calling detached method without a `this` receiver".to_string(),
                Some("Call as `obj.method(...)`, bind with `.bind(obj)`, or wrap in an arrow function".to_string()),
            );
        }
        let is_expected_throw = self.is_expected_throw_call(expr_id);
        let prev_exp = self.in_expected_throw;
        if is_expected_throw {
            self.in_expected_throw = true;
        }
        let hydrated_params = sig
            .params
            .iter()
            .map(|p| crate::ty::ParamTy {
                name: p.name.clone(),
                ty: self.store.hydrate_nominal_object(p.ty),
                optional: p.optional,
            })
            .collect();
        let sig = &FnSig {
            params: hydrated_params,
            ..sig.clone()
        };
        let is_generic = self.store.sig_has_type_param(sig);
        let mut subst: Vec<Option<TypeId>> = Vec::new();
        let arg_tys: Vec<TypeId> = if is_generic {
            if let Some(ctx_ty) = contextual {
                self.store.unify_type_param(sig.ret, ctx_ty, &mut subst);
            }
            let mut results = vec![TypeStore::UNKNOWN; args.len()];
            let mut deferred_indices = Vec::new();
            for (i, &arg) in args.iter().enumerate() {
                let a = arg.expr_id();
                let is_fn_like = match &self.hir.exprs[a.0 as usize] {
                    Expr::Function(_) => true,
                    Expr::Object(props) => props.iter().any(|p| {
                        matches!(
                            p,
                            lyze_hir::ObjectProp::Prop { value, .. }
                                if matches!(self.hir.exprs[value.0 as usize], Expr::Function(_))
                        )
                    }),
                    _ => false,
                };
                if is_fn_like {
                    deferred_indices.push(i);
                    continue;
                }
                let pat = if arg.is_spread() {
                    None
                } else {
                    sig.params.get(i).map(|p| p.ty).or(sig.rest_param)
                };
                let ctx = pat.and_then(|p| {
                    if let Ty::TypeParam(idx) = self.store.get(p)
                        && !subst.get(*idx as usize).is_some_and(Option::is_some)
                    {
                        None
                    } else if self.store.contains_type_param(p) && subst.is_empty() {
                        None
                    } else {
                        Some(self.store.substitute_type_params(p, &subst))
                    }
                });
                let at = self.infer_expr(a, env, ctx);
                if let Some(p_ty) = pat {
                    self.store.unify_type_param_widen(p_ty, at, &mut subst);
                }
                results[i] = at;
            }
            for i in deferred_indices {
                let arg = args[i];
                let a = arg.expr_id();
                let pat = if arg.is_spread() {
                    None
                } else {
                    sig.params.get(i).map(|p| p.ty).or(sig.rest_param)
                };
                let ctx = pat.map(|p| self.store.substitute_type_params(p, &subst));
                let at = if is_deferred_call
                    && let Expr::Function(func) = self.hir.exprs[a.0 as usize].clone()
                {
                    let ctx_sig = ctx
                        .and_then(|c| super::lifecycle::extract_fn_param_sig_hint(c, &self.store));
                    let ty = self.infer_deferred_callback(
                        a,
                        &func,
                        env,
                        ctx_sig.as_ref(),
                        is_entrypoint_call,
                    );
                    self.record_expr(a, ty)
                } else {
                    self.infer_expr(a, env, ctx)
                };
                if let Some(p_ty) = pat {
                    self.store.unify_type_param_widen(p_ty, at, &mut subst);
                }
                results[i] = at;
            }
            results
        } else {
            args.iter()
                .enumerate()
                .map(|(i, &arg)| {
                    let a = arg.expr_id();
                    let ctx = if arg.is_spread() {
                        None
                    } else {
                        sig.params.get(i).map(|p| p.ty).or(sig.rest_param)
                    };
                    if is_deferred_call
                        && let Expr::Function(func) = self.hir.exprs[a.0 as usize].clone()
                    {
                        let ctx_sig = ctx.and_then(|c| {
                            super::lifecycle::extract_fn_param_sig_hint(c, &self.store)
                        });
                        let ty = self.infer_deferred_callback(
                            a,
                            &func,
                            env,
                            ctx_sig.as_ref(),
                            is_entrypoint_call,
                        );
                        return self.record_expr(a, ty);
                    }
                    self.infer_expr(a, env, ctx)
                })
                .collect()
        };
        self.in_expected_throw = prev_exp;
        let inst_sig = if is_generic {
            let params = sig
                .params
                .iter()
                .map(|p| crate::ty::ParamTy {
                    name: p.name.clone(),
                    ty: self.store.substitute_type_params(p.ty, &subst),
                    optional: p.optional,
                })
                .collect();
            let rest_param = sig
                .rest_param
                .map(|r| self.store.substitute_type_params(r, &subst));
            let ret = self.store.substitute_type_params(sig.ret, &subst);
            FnSig {
                params,
                rest_param,
                ret,
                throws: sig.throws.clone(),
                rejects: sig.rejects.clone(),
                summary: sig.summary.clone(),
                arity: sig.arity,
                call_kind: sig.call_kind,
                this_ty: sig.this_ty,
                returns_this: sig.returns_this,
                type_predicate: sig.type_predicate,
            }
        } else {
            sig.clone()
        };
        let sig_ref = &inst_sig;
        self.check_call_sig(expr_id, sig_ref, args, &arg_tys, env);
        self.apply_param_field_deltas(sig, &arg_ids, env);
        self.apply_reentrancy_widening_on_call(callee, &arg_ids, Some(sig), env);
        if let Expr::Member { object: recv, .. } = self.hir.exprs[callee.0 as usize] {
            self.apply_this_field_deltas(sig, recv, env);
        }
        if !sig.rejects.is_empty() {
            if let Some(refined) = self.refine_fetch_rejects(callee, &arg_tys) {
                let names: Vec<Box<str>> = self
                    .type_display_names(&refined)
                    .into_iter()
                    .map(|s| Box::from(s.as_str()))
                    .collect();
                self.expr_rejects.insert(expr_id, refined);
                self.call_rejects.insert(expr_id, names);
            } else {
                self.expr_rejects.insert(expr_id, sig.rejects.clone());
            }
        }
        if let Expr::Member { object: recv, .. } = self.hir.exprs[callee.0 as usize]
            && let Some(ret) =
                self.apply_method_call_with_typestate(expr_id, recv, sig, &arg_tys, env)
        {
            return ret;
        }
        let summary_ret = if sig.rejects.is_empty() {
            self.eval_fn_summary_call(expr_id, sig, &arg_ids, &arg_tys, env)
        } else {
            None
        };
        if sig.rejects.is_empty()
            && !sig.throws.is_empty()
            && !matches!(
                self.call_throws.get(&expr_id),
                Some(crate::summary::CallThrowInfo::Always(_))
            )
        {
            if let Some(summary) = sig.summary.as_deref() {
                let unmodeled: Vec<TypeId> = sig
                    .throws
                    .iter()
                    .copied()
                    .filter(|&t| {
                        let names = self.type_display_names(&[t]);
                        !names.iter().any(|n| {
                            summary
                                .throws
                                .iter()
                                .any(|gt| gt.err_shape.display_name() == n.as_str())
                        })
                    })
                    .collect();
                if !unmodeled.is_empty() {
                    self.record_declared_sync_throws(expr_id, &unmodeled);
                }
            } else {
                self.record_declared_sync_throws(expr_id, &sig.throws);
            }
        }
        if sig.returns_this
            && let Expr::Member { object: recv, .. } = self.hir.exprs[callee.0 as usize]
        {
            let recv_ty = if matches!(self.hir.exprs[recv.0 as usize], Expr::Super) {
                self.this_stack
                    .last()
                    .copied()
                    .unwrap_or(TypeStore::UNKNOWN)
            } else {
                self.expr_types
                    .get(recv.0 as usize)
                    .copied()
                    .unwrap_or(TypeStore::UNKNOWN)
            };
            let non_null_recv = self.store.remove_nullish(recv_ty);
            if matches!(self.store.get(non_null_recv), Ty::Object(o) if o.nominal.is_some())
                && self.store.is_assignable(non_null_recv, sig.ret)
            {
                return non_null_recv;
            }
        }
        if let Some(ret) = summary_ret
            && (!is_generic || !matches!(self.store.get(ret), Ty::Unknown | Ty::Dynamic(_)))
        {
            return ret;
        }
        if is_generic {
            return inst_sig.ret;
        }
        self.instantiate_sig_ret(sig, &arg_tys)
    }
}
