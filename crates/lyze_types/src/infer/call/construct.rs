use lyze_hir::{CallArg, Expr, ExprId};

use crate::heap::{HeapFact, InstanceTypestate};
use crate::ty::{FnSig, Ty, TypeId, TypeStore};

use crate::infer::{FlowEnv, InferCtx, TypeDiagCode};

impl<'a> InferCtx<'a> {
    fn infer_ctor_args_two_stage(
        &mut self,
        ctor_sig: &FnSig,
        args: &[ExprId],
        env: &mut FlowEnv,
        expected: Option<TypeId>,
    ) -> (FnSig, Vec<TypeId>) {
        let mut arg_tys = vec![TypeStore::UNKNOWN; args.len()];
        if !self.store.sig_has_type_param(ctor_sig) {
            for (i, &arg) in args.iter().enumerate() {
                let ctx = ctor_sig.params.get(i).map(|p| p.ty);
                arg_tys[i] = self.infer_expr(arg, env, ctx);
            }
            return (ctor_sig.clone(), arg_tys);
        }
        let mut subst = Vec::new();
        if let Some(exp) = expected {
            let pat_ret = match self.store.get(ctor_sig.ret) {
                Ty::Object(o) => o
                    .nominal
                    .and_then(|n| {
                        self.store
                            .hydrate_nominal(n)
                            .or_else(|| self.store.nominal_instance_ty(n))
                    })
                    .unwrap_or(ctor_sig.ret),
                _ => ctor_sig.ret,
            };
            let exp_h = match self.store.get(exp) {
                Ty::Object(o) => {
                    if o.properties.is_empty() {
                        o.nominal
                            .and_then(|n| {
                                self.store
                                    .hydrate_nominal(n)
                                    .or_else(|| self.store.nominal_instance_ty(n))
                            })
                            .unwrap_or(exp)
                    } else {
                        exp
                    }
                }
                _ => exp,
            };
            self.store.unify_type_param(pat_ret, exp_h, &mut subst);
        }
        for (i, &arg) in args.iter().enumerate() {
            if matches!(self.hir.exprs[arg.0 as usize], Expr::Function(_)) {
                continue;
            }
            let ctx = ctor_sig
                .params
                .get(i)
                .and_then(|p| self.store.contextual_generic_param_hint(p.ty, &subst, 0));
            let at = self.infer_expr(arg, env, ctx);
            arg_tys[i] = at;
            if let Some(p) = ctor_sig.params.get(i) {
                self.store.unify_type_param(p.ty, at, &mut subst);
            }
        }
        for (i, &arg) in args.iter().enumerate() {
            if !matches!(self.hir.exprs[arg.0 as usize], Expr::Function(_)) {
                continue;
            }
            let ctx = ctor_sig
                .params
                .get(i)
                .map(|p| self.store.substitute_type_params(p.ty, &subst));
            let at = self.infer_expr(arg, env, ctx);
            arg_tys[i] = at;
            if let Some(p) = ctor_sig.params.get(i) {
                self.store.unify_type_param(p.ty, at, &mut subst);
            }
        }
        let hydrated_ret = self.store.hydrate_nominal_object(ctor_sig.ret);
        let inst_ret = if subst.is_empty() {
            hydrated_ret
        } else {
            self.store.substitute_type_params(hydrated_ret, &subst)
        };
        let inst_params = ctor_sig
            .params
            .iter()
            .map(|p| crate::ty::ParamTy {
                name: p.name.clone(),
                ty: self.store.substitute_type_params(p.ty, &subst),
                optional: p.optional,
            })
            .collect();
        let inst_rest = ctor_sig
            .rest_param
            .map(|r| self.store.substitute_type_params(r, &subst));
        let mut inst_sig = ctor_sig.clone();
        inst_sig.params = inst_params;
        inst_sig.rest_param = inst_rest;
        inst_sig.ret = inst_ret;
        (inst_sig, arg_tys)
    }

    pub(in crate::infer) fn infer_new(
        &mut self,
        expr_id: ExprId,
        callee: ExprId,
        raw_args: &[CallArg],
        env: &mut FlowEnv,
        expected: Option<TypeId>,
    ) -> TypeId {
        let arg_ids: Vec<ExprId> = raw_args.iter().map(|a| a.expr_id()).collect();
        let args = arg_ids.as_slice();
        if let Expr::Ident { ref_id } = self.hir.exprs[callee.0 as usize] {
            let (resolved, name) = {
                let r = &self.hir.references[ref_id.0 as usize];
                (r.resolved, r.name.clone())
            };
            if resolved.is_none()
                && &*name == "Promise"
                && let Some(res) = self.try_infer_promise_new(callee, args, env, expected)
            {
                return res;
            }
            if resolved.is_none()
                && &*name == "Proxy"
                && let Some(res) = self.infer_proxy_new_with_context(callee, args, env)
            {
                return res;
            }
        }
        if let Expr::Ident { ref_id } = self.hir.exprs[callee.0 as usize] {
            let (resolved, name) = {
                let r = &self.hir.references[ref_id.0 as usize];
                (r.resolved, r.name.clone())
            };
            if let Some(b) = resolved
                && !self.is_fn_in_any_frame(b)
            {
                let callee_ty = self.infer_expr(callee, env, None);
                if let Ty::Callable(c) = self.store.get(callee_ty).clone()
                    && let Some(raw_sig) = c.ctor_sigs.first().cloned()
                {
                    let (inst_sig, arg_tys) =
                        self.infer_ctor_args_two_stage(&raw_sig, args, env, expected);
                    if let Some(&inst) = self.class_instances.get(&b) {
                        self.check_ctor_call_kind(expr_id, callee_ty);
                        let call_args: Vec<CallArg> =
                            args.iter().map(|&a| CallArg::Expr(a)).collect();
                        self.record_call_param_demands(&raw_sig, &inst_sig, raw_args, env);
                        let summary_always_throws = !raw_args.iter().any(|a| a.is_spread())
                            && inst_sig.summary.as_ref().is_some_and(|s| {
                                (!s.throws.is_empty()
                                    || inst_sig.arity == crate::ty::ArityMode::PlainJs)
                                    && s.can_return != crate::summary::GuardId::FALSE
                                    && matches!(
                                        crate::summary::eval_fn_summary(
                                            &mut self.store,
                                            s,
                                            &arg_tys,
                                            0,
                                        )
                                        .throw_state,
                                        crate::summary::ThrowState::Always(_)
                                    )
                            });
                        if !summary_always_throws {
                            self.check_call_sig(expr_id, &inst_sig, &call_args, &arg_tys, env);
                        }
                        if inst_sig.summary.is_some() {
                            let _ = self.eval_fn_summary_call(
                                expr_id,
                                &inst_sig,
                                inst_sig.ret,
                                args,
                                &arg_tys,
                                env,
                            );
                        }
                        let init_fields =
                            self.class_init_fields.get(&b).cloned().unwrap_or_default();
                        self.pending_expr_fact = Some((
                            expr_id,
                            HeapFact::Instance(InstanceTypestate::new(name, init_fields)),
                        ));
                        let mut ret_inst = if self.store.has_free_type_param(inst)
                            && !self.store.has_free_type_param(inst_sig.ret)
                        {
                            inst_sig.ret
                        } else {
                            inst
                        };
                        if !self.options.strict
                            && let Some(param_fields) =
                                self.class_param_truthy_non_null_fields.get(&b).cloned()
                        {
                            ret_inst = self.apply_param_truthy_non_null_fields(
                                ret_inst,
                                &param_fields,
                                &arg_tys,
                            );
                        }
                        ret_inst = self.specialize_ctor_param_fields(ret_inst, &arg_tys);
                        return ret_inst;
                    }
                    self.check_ctor_call_kind(expr_id, callee_ty);
                    let call_args: Vec<CallArg> = args.iter().map(|&a| CallArg::Expr(a)).collect();
                    self.record_call_param_demands(&raw_sig, &inst_sig, raw_args, env);
                    let summary_always_throws = !raw_args.iter().any(|a| a.is_spread())
                        && inst_sig.summary.as_ref().is_some_and(|s| {
                            (!s.throws.is_empty()
                                || inst_sig.arity == crate::ty::ArityMode::PlainJs)
                                && s.can_return != crate::summary::GuardId::FALSE
                                && matches!(
                                    crate::summary::eval_fn_summary(
                                        &mut self.store,
                                        s,
                                        &arg_tys,
                                        0
                                    )
                                    .throw_state,
                                    crate::summary::ThrowState::Always(_)
                                )
                        });
                    if !summary_always_throws {
                        self.check_call_sig(expr_id, &inst_sig, &call_args, &arg_tys, env);
                    }
                    if inst_sig.summary.is_some() {
                        let _ = self.eval_fn_summary_call(
                            expr_id,
                            &inst_sig,
                            inst_sig.ret,
                            args,
                            &arg_tys,
                            env,
                        );
                    }
                    let mut ret =
                        if matches!(self.store.get(inst_sig.ret), Ty::Void | Ty::Undefined) {
                            self.construct_from_ty(expr_id, callee_ty, args, &arg_tys, env)
                        } else {
                            inst_sig.ret
                        };
                    if let Ty::Object(obj) = self.store.get(ret)
                        && let Some(nom) = obj.nominal
                    {
                        if let Some(hydrated) = self.store.hydrate_nominal(nom) {
                            if !self.store.contains_type_param(hydrated) {
                                ret = hydrated;
                            } else if let Ty::Object(mut cur_obj) = self.store.get(ret).clone()
                                && cur_obj.init_fields.is_empty()
                                && let Ty::Object(h_obj) = self.store.get(hydrated).clone()
                                && !h_obj.init_fields.is_empty()
                            {
                                cur_obj.init_fields = h_obj.init_fields;
                                ret = self.store.intern(Ty::Object(cur_obj));
                            }
                        }
                        if !self.options.strict
                            && let Some(param_fields) = self
                                .store
                                .nominal_param_truthy_non_null_fields(nom)
                                .map(|s| s.to_vec())
                        {
                            ret = self.apply_param_truthy_non_null_fields(
                                ret,
                                &param_fields,
                                &arg_tys,
                            );
                        }
                        ret = self.specialize_ctor_param_fields(ret, &arg_tys);
                    }
                    if let Ty::Object(obj) = self.store.get(ret)
                        && !obj.init_fields.is_empty()
                    {
                        let nom_name = obj
                            .nominal
                            .map(|n| Box::from(self.store.nominal_name(n)))
                            .unwrap_or_else(|| Box::from("AnonymousClass"));
                        let init_fields = obj.init_fields.iter().cloned().collect();
                        self.pending_expr_fact = Some((
                            expr_id,
                            HeapFact::Instance(InstanceTypestate::new(nom_name, init_fields)),
                        ));
                    }
                    return ret;
                }
            }
        }
        if let Expr::Ident { ref_id } = self.hir.exprs[callee.0 as usize] {
            let (resolved, name) = {
                let r = &self.hir.references[ref_id.0 as usize];
                (r.resolved, r.name.clone())
            };
            if let Some(b) = resolved
                && let Some(&inst) = self.class_instances.get(&b)
            {
                for &a in args {
                    let _ = self.infer_expr(a, env, None);
                }
                let init_fields = self.class_init_fields.get(&b).cloned().unwrap_or_default();
                let ctor_ty = self.infer_expr(callee, env, None);
                self.check_ctor_call_kind(expr_id, ctor_ty);
                let arg_tys: Vec<TypeId> = args
                    .iter()
                    .map(|&a| self.expr_types[a.0 as usize])
                    .collect();
                if let Ty::Callable(c) = self.store.get(ctor_ty).clone()
                    && let Some(ctor_sig) = c.ctor_sigs.first()
                {
                    let call_args: Vec<CallArg> = args.iter().map(|&a| CallArg::Expr(a)).collect();
                    self.check_call_sig(expr_id, ctor_sig, &call_args, &arg_tys, env);
                }
                self.pending_expr_fact = Some((
                    expr_id,
                    HeapFact::Instance(InstanceTypestate::new(name, init_fields)),
                ));
                let mut ret_inst = inst;
                if !self.options.strict
                    && let Some(param_fields) =
                        self.class_param_truthy_non_null_fields.get(&b).cloned()
                {
                    ret_inst =
                        self.apply_param_truthy_non_null_fields(ret_inst, &param_fields, &arg_tys);
                }
                return ret_inst;
            }
            if resolved.is_none()
                && &*name == "Proxy"
                && let Some(res) = self.infer_proxy_new_with_context(callee, args, env)
            {
                return res;
            }
            if resolved.is_none()
                && let Some(&inst) = self.builtins.ctor_instances.get(&name)
            {
                let gty_opt = self.globals.get(&name).copied();
                let ctor_sigs: Vec<FnSig> = gty_opt
                    .and_then(|gty| match self.store.get(gty) {
                        Ty::Callable(c) => Some(c.ctor_sigs.clone()),
                        _ => None,
                    })
                    .unwrap_or_default();
                let _ = self.infer_expr(callee, env, None);
                let (inst_sig_opt, arg_tys) = if ctor_sigs.len() == 1 {
                    let (inst_sig, tys) =
                        self.infer_ctor_args_two_stage(&ctor_sigs[0], args, env, expected);
                    (Some(inst_sig), tys)
                } else if ctor_sigs.len() > 1 {
                    let tys = self.infer_overload_ctor_args(&ctor_sigs, args, env);
                    let matched = ctor_sigs
                        .iter()
                        .find(|s| self.sig_matches_args(s, &tys))
                        .cloned();
                    (matched, tys)
                } else {
                    let tys: Vec<TypeId> = args
                        .iter()
                        .map(|&a| self.infer_expr(a, env, None))
                        .collect();
                    (None, tys)
                };
                let emitted_weak_or_proxy = if matches!(
                    name.as_ref(),
                    "WeakMap" | "WeakSet" | "WeakRef" | "FinalizationRegistry" | "Proxy"
                ) {
                    self.check_weak_or_proxy_ctor(&name, args, &arg_tys)
                } else {
                    false
                };
                if &*name == "Array"
                    && let Some(check) =
                        crate::builtins::exceptions::check_new_array_len(&arg_tys, &self.store)
                {
                    self.record_range_check(expr_id, check);
                    if matches!(
                        check,
                        crate::builtins::exceptions::RangeCheckResult::AlwaysThrows { .. }
                    ) {
                        return TypeStore::NEVER;
                    }
                }
                if self.check_builtin_ctor_preconditions(expr_id, &name, &arg_tys) {
                    return TypeStore::NEVER;
                }
                if let Some(sig) = inst_sig_opt {
                    if !emitted_weak_or_proxy
                        && !matches!(
                            name.as_ref(),
                            "Array"
                                | "Map"
                                | "Set"
                                | "WeakMap"
                                | "WeakSet"
                                | "RegExp"
                                | "Date"
                                | "URL"
                                | "Error"
                                | "TypeError"
                                | "RangeError"
                                | "SyntaxError"
                                | "ReferenceError"
                                | "URIError"
                                | "EvalError"
                                | "AggregateError"
                        )
                    {
                        self.check_call_sig(expr_id, &sig, raw_args, &arg_tys, env);
                    }
                    if !sig.throws.is_empty()
                        && !matches!(
                            self.call_throws.get(&expr_id),
                            Some(crate::summary::CallThrowInfo::Never)
                        )
                    {
                        self.record_declared_sync_throws(expr_id, &sig.throws);
                    }
                    if !matches!(name.as_ref(), "Map" | "Set")
                        && self.store.contains_type_param(sig.ret)
                    {
                        return self.instantiate_sig_ret(&sig, &arg_tys);
                    }
                }
                if let Some(fact) = self.alloc_new_collection(&name, args, env) {
                    self.pending_expr_fact = Some((expr_id, fact));
                }
                if name.as_ref() == "Set" {
                    if let Some(&arg0_ty) = arg_tys.first()
                        && let Some(elem_ty) = self.store.iterable_elem_ty(arg0_ty)
                        && !matches!(self.store.get(elem_ty), Ty::Unknown | Ty::Never)
                    {
                        let widened = self.store.widen_union_literals(elem_ty);
                        return self.store.intern(Ty::Set(widened));
                    }
                    if args.is_empty()
                        && let Some(exp) = expected
                        && matches!(self.store.get(exp), Ty::Set(_))
                    {
                        return exp;
                    }
                }
                if name.as_ref() == "Map" {
                    if let Some(&arg0_ty) = arg_tys.first()
                        && let Some(elem_ty) = self.store.iterable_elem_ty(arg0_ty)
                        && let Ty::Tuple(items) = self.store.get(elem_ty).clone()
                        && items.len() >= 2
                    {
                        let k = self.store.widen_union_literals(items[0]);
                        let v = self.store.widen_union_literals(items[1]);
                        return self.store.intern(Ty::Map(k, v));
                    }
                    if args.is_empty()
                        && let Some(exp) = expected
                        && matches!(self.store.get(exp), Ty::Map(_, _))
                    {
                        return exp;
                    }
                }
                return inst;
            }
            if resolved.is_none()
                && let Some((gty, Some(inst))) = crate::stdlib_bridge::materialize_stdlib_global(
                    &mut self.store,
                    &name,
                    self.options.env,
                )
            {
                let ctor_sigs: Vec<FnSig> = match self.store.get(gty) {
                    Ty::Callable(c) => c.ctor_sigs.clone(),
                    _ => Vec::new(),
                };
                self.globals.insert(name.clone(), gty);
                self.builtins.ctor_instances.insert(name.clone(), inst);
                self.record_expr(callee, gty);
                let (inst_sig_opt, arg_tys) = if ctor_sigs.len() == 1 {
                    let (inst_sig, tys) =
                        self.infer_ctor_args_two_stage(&ctor_sigs[0], args, env, expected);
                    (Some(inst_sig), tys)
                } else if ctor_sigs.len() > 1 {
                    let tys = self.infer_overload_ctor_args(&ctor_sigs, args, env);
                    let matched = ctor_sigs
                        .iter()
                        .find(|s| self.sig_matches_args(s, &tys))
                        .cloned();
                    (matched, tys)
                } else {
                    let tys: Vec<TypeId> = args
                        .iter()
                        .map(|&a| self.infer_expr(a, env, None))
                        .collect();
                    (None, tys)
                };
                let emitted_weak_or_proxy = if matches!(
                    name.as_ref(),
                    "WeakMap" | "WeakSet" | "WeakRef" | "FinalizationRegistry" | "Proxy"
                ) {
                    self.check_weak_or_proxy_ctor(&name, args, &arg_tys)
                } else {
                    false
                };
                if self.check_builtin_ctor_preconditions(expr_id, &name, &arg_tys) {
                    return TypeStore::NEVER;
                }
                if let Some(sig) = inst_sig_opt {
                    if !emitted_weak_or_proxy {
                        self.check_call_sig(expr_id, &sig, raw_args, &arg_tys, env);
                    }
                    if !sig.throws.is_empty()
                        && !matches!(
                            self.call_throws.get(&expr_id),
                            Some(crate::summary::CallThrowInfo::Never)
                        )
                    {
                        self.record_declared_sync_throws(expr_id, &sig.throws);
                    }
                    if !matches!(name.as_ref(), "Map" | "Set")
                        && self.store.contains_type_param(sig.ret)
                    {
                        return self.instantiate_sig_ret(&sig, &arg_tys);
                    }
                }
                return inst;
            }
        }
        if let Expr::Ident { ref_id } = self.hir.exprs[callee.0 as usize]
            && let Some(b) = self.hir.references[ref_id.0 as usize].resolved
            && self.is_fn_in_any_frame(b)
        {
            self.infer_frame_fn_decl(b, env, false);
        }
        for &a in args {
            let _ = self.infer_expr(a, env, None);
        }
        let callee_ty = self.infer_expr(callee, env, None);
        if self.store.is_gradual(callee_ty) {
            return callee_ty;
        }
        let arg_tys: Vec<TypeId> = args
            .iter()
            .map(|&a| self.expr_types[a.0 as usize])
            .collect();
        if let Expr::Member { object, prop, .. } = self.hir.exprs[callee.0 as usize].clone()
            && let Expr::Ident { ref_id } = self.hir.exprs[object.0 as usize]
            && self.hir.references[ref_id.0 as usize].resolved.is_none()
            && self.hir.references[ref_id.0 as usize].name.as_ref() == "Intl"
            && self.check_builtin_ctor_preconditions(expr_id, &prop, &arg_tys)
        {
            return TypeStore::NEVER;
        }
        let mut ret = self.construct_from_ty(expr_id, callee_ty, args, &arg_tys, env);
        if let Ty::Object(obj) = self.store.get(ret)
            && let Some(nom) = obj.nominal
        {
            if let Some(hydrated) = self.store.hydrate_nominal(nom) {
                ret = hydrated;
            }
            if !self.options.strict
                && let Some(param_fields) = self
                    .store
                    .nominal_param_truthy_non_null_fields(nom)
                    .map(|s| s.to_vec())
            {
                ret = self.apply_param_truthy_non_null_fields(ret, &param_fields, &arg_tys);
            }
            ret = self.specialize_ctor_param_fields(ret, &arg_tys);
        }
        if let Ty::Object(obj) = self.store.get(ret)
            && !obj.init_fields.is_empty()
        {
            let nom_name = obj
                .nominal
                .map(|n| Box::from(self.store.nominal_name(n)))
                .unwrap_or_else(|| Box::from("AnonymousClass"));
            let init_fields = obj.init_fields.iter().cloned().collect();
            self.pending_expr_fact = Some((
                expr_id,
                HeapFact::Instance(InstanceTypestate::new(nom_name, init_fields)),
            ));
        }
        ret
    }

    fn apply_param_truthy_non_null_fields(
        &mut self,
        ret_inst: TypeId,
        param_fields: &[(u8, Box<str>)],
        arg_tys: &[TypeId],
    ) -> TypeId {
        let mut overrides: Vec<(Box<str>, TypeId)> = Vec::new();
        for (pidx, fname) in param_fields {
            if let Some(&arg_ty) = arg_tys.get(*pidx as usize)
                && !self.store.is_nullable(arg_ty)
                && !matches!(self.store.get(arg_ty), Ty::Unknown)
            {
                let falsy = self.store.keep_falsy(arg_ty);
                let prop_ty = if matches!(self.store.get(falsy), Ty::Never)
                    && let Ty::Object(obj) = self.store.get(ret_inst)
                {
                    obj.properties
                        .iter()
                        .find(|p| p.name == *fname)
                        .map(|p| p.ty)
                } else {
                    None
                };
                if let Some(pty) = prop_ty {
                    let non_null = self.store.remove_nullish(pty);
                    if non_null != pty && !matches!(self.store.get(non_null), Ty::Never) {
                        overrides.push((fname.clone(), non_null));
                    }
                }
            }
        }
        if !overrides.is_empty()
            && let Ty::Object(mut obj) = self.store.get(ret_inst).clone()
        {
            for (fname, non_null) in overrides {
                if let Some(p) = obj.properties.iter_mut().find(|p| p.name == fname) {
                    p.ty = non_null;
                }
            }
            return self.store.intern(Ty::Object(obj));
        }
        ret_inst
    }

    fn check_ctor_call_kind(&mut self, expr_id: ExprId, ctor_ty: TypeId) {
        if let Ty::Callable(c) = self.store.get(ctor_ty) {
            if c.ctor_sigs.is_empty() {
                self.emit(
                    TypeDiagCode::NotConstructible,
                    expr_id,
                    "This function is not a constructor".to_string(),
                    Some("Call it without `new`".to_string()),
                );
            } else if c.is_abstract_ctor && !self.in_expected_throw {
                self.emit(
                    TypeDiagCode::AbstractInstantiation,
                    expr_id,
                    "Cannot create an instance of an abstract class".to_string(),
                    Some("Instantiate a concrete subclass instead".to_string()),
                );
            }
        }
    }

    fn is_non_object_ctor_ret(&self, id: TypeId) -> bool {
        matches!(
            self.store.get(id),
            Ty::Void
                | Ty::Undefined
                | Ty::Null
                | Ty::Number
                | Ty::String
                | Ty::Boolean
                | Ty::BigInt
                | Ty::Symbol
                | Ty::NumberLiteral(_)
                | Ty::StringLiteral(_)
                | Ty::BoolLiteral(_)
                | Ty::RefinedNumber(_)
                | Ty::RefinedString(_)
                | Ty::RefinedBigInt(_)
                | Ty::RefinedSymbol(_)
        )
    }

    fn construct_from_ty(
        &mut self,
        expr_id: ExprId,
        callee_ty: TypeId,
        args: &[ExprId],
        arg_tys: &[TypeId],
        env: &mut FlowEnv,
    ) -> TypeId {
        match self.store.get(callee_ty).clone() {
            Ty::Union(members) => {
                let results: Vec<TypeId> = members
                    .into_iter()
                    .map(|m| self.construct_from_ty(expr_id, m, args, arg_tys, env))
                    .collect();
                self.store.union(results)
            }
            Ty::Callable(c) => {
                self.check_ctor_call_kind(expr_id, callee_ty);
                let Some(sig) = c.ctor_sigs.first() else {
                    return c
                        .prototype_ty
                        .unwrap_or_else(|| self.store.open_object(Vec::new(), None, None));
                };
                if sig.summary.is_some() {
                    let _ = self.eval_fn_summary_call(expr_id, sig, sig.ret, args, arg_tys, env);
                }
                let ret = self.instantiate_sig_ret(sig, arg_tys);
                let ret = if self.is_non_object_ctor_ret(ret) {
                    c.prototype_ty
                        .unwrap_or_else(|| self.store.open_object(Vec::new(), None, None))
                } else {
                    ret
                };
                self.specialize_ctor_param_fields(ret, arg_tys)
            }
            Ty::Unknown => TypeStore::UNKNOWN,
            _ if self.store.is_gradual(callee_ty) => callee_ty,
            _ => {
                self.emit(
                    TypeDiagCode::NotCallable,
                    expr_id,
                    format!(
                        "Type `{}` is not constructable",
                        self.store.display(callee_ty)
                    ),
                    None,
                );
                TypeStore::ERROR
            }
        }
    }

    fn specialize_ctor_param_fields(&mut self, ret: TypeId, arg_tys: &[TypeId]) -> TypeId {
        let Ty::Object(mut obj) = self.store.get(ret).clone() else {
            return ret;
        };
        let Some(nom) = obj.nominal else {
            return ret;
        };
        let Some(mappings) = self
            .store
            .nominal_ctor_param_fields(nom)
            .map(|s| s.to_vec())
        else {
            return ret;
        };
        let mut changed = false;
        for (field_name, pidx) in mappings {
            let Some(&raw_arg) = arg_tys.get(pidx) else {
                continue;
            };
            if self.store.is_gradual(raw_arg) || matches!(self.store.get(raw_arg), Ty::Unknown) {
                continue;
            }
            let widened = self.store.widen_union_literals(raw_arg);
            if let Some(prop) = obj.properties.iter_mut().find(|p| p.name == field_name) {
                if self.store.is_gradual(prop.ty) || matches!(self.store.get(prop.ty), Ty::Unknown)
                {
                    prop.ty = widened;
                    changed = true;
                }
            } else {
                obj.properties.push(crate::ty::PropTy {
                    name: field_name,
                    ty: widened,
                    optional: false,
                    readonly: false,
                    visibility: crate::ty::PropVisibility::Public,
                });
                changed = true;
            }
        }
        if changed {
            self.store.intern(Ty::Object(obj))
        } else {
            ret
        }
    }

    fn infer_overload_ctor_args(
        &mut self,
        sigs: &[FnSig],
        args: &[ExprId],
        env: &mut FlowEnv,
    ) -> Vec<TypeId> {
        let mut arg_tys = vec![TypeStore::UNKNOWN; args.len()];
        let mut fn_indices = Vec::new();
        for (i, &arg) in args.iter().enumerate() {
            if matches!(self.hir.exprs[arg.0 as usize], Expr::Function(_)) {
                fn_indices.push(i);
                continue;
            }
            arg_tys[i] = self.infer_expr(arg, env, None);
        }
        for i in fn_indices {
            let arg = args[i];
            let ctx = sigs.iter().find_map(|s| s.params.get(i).map(|p| p.ty));
            arg_tys[i] = self.infer_expr(arg, env, ctx);
        }
        arg_tys
    }
}
