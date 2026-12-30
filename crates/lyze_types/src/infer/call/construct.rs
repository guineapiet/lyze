use lyze_hir::{CallArg, Expr, ExprId};

use crate::heap::{HeapFact, InstanceTypestate};
use crate::summary::{CallThrowInfo, ThrowState, eval_fn_summary};
use crate::ty::{FnSig, Ty, TypeId, TypeStore, import_ty};

use crate::infer::narrow::NarrowTarget;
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
            let ctx = ctor_sig.params.get(i).and_then(|p| {
                if self.store.contains_type_param(p.ty) && subst.is_empty() {
                    None
                } else {
                    Some(self.store.substitute_type_params(p.ty, &subst))
                }
            });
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
            let ctx = ctor_sig.params.get(i).and_then(|p| {
                if self.store.contains_type_param(p.ty) && subst.is_empty() {
                    None
                } else {
                    Some(self.store.substitute_type_params(p.ty, &subst))
                }
            });
            let at = self.infer_expr(arg, env, ctx);
            arg_tys[i] = at;
            if let Some(p) = ctor_sig.params.get(i) {
                self.store.unify_type_param(p.ty, at, &mut subst);
            }
        }
        let inst_ret = self.store.substitute_type_params(ctor_sig.ret, &subst);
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
        args: &[CallArg],
        env: &mut FlowEnv,
        expected: Option<TypeId>,
    ) -> TypeId {
        let arg_ids: Vec<ExprId> = args.iter().map(|a| a.expr_id()).collect();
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
                        self.check_call_sig(expr_id, &inst_sig, &call_args, &arg_tys, env);
                        let init_fields =
                            self.class_init_fields.get(&b).cloned().unwrap_or_default();
                        self.pending_expr_fact = Some((
                            expr_id,
                            HeapFact::Instance(InstanceTypestate::new(name, init_fields)),
                        ));
                        let mut ret_inst = if self.store.contains_type_param(inst)
                            && !self.store.contains_type_param(inst_sig.ret)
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
                        return ret_inst;
                    }
                    self.check_ctor_call_kind(expr_id, callee_ty);
                    let call_args: Vec<CallArg> = args.iter().map(|&a| CallArg::Expr(a)).collect();
                    self.check_call_sig(expr_id, &inst_sig, &call_args, &arg_tys, env);
                    let mut ret =
                        if matches!(self.store.get(inst_sig.ret), Ty::Void | Ty::Undefined) {
                            self.construct_from_ty(expr_id, callee_ty, &arg_tys)
                        } else {
                            inst_sig.ret
                        };
                    if let Ty::Object(obj) = self.store.get(ret)
                        && let Some(nom) = obj.nominal
                    {
                        if let Some(hydrated) = self.store.hydrate_nominal(nom)
                            && !self.store.contains_type_param(hydrated)
                        {
                            ret = hydrated;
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
        for &a in args {
            let _ = self.infer_expr(a, env, None);
        }
        if let Expr::Ident { ref_id } = self.hir.exprs[callee.0 as usize] {
            let (resolved, name) = {
                let r = &self.hir.references[ref_id.0 as usize];
                (r.resolved, r.name.clone())
            };
            if let Some(b) = resolved
                && let Some(&inst) = self.class_instances.get(&b)
            {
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
                let _ = self.infer_expr(callee, env, None);
                if &*name == "Array" {
                    let arg_tys: Vec<TypeId> = args
                        .iter()
                        .map(|&a| self.expr_types[a.0 as usize])
                        .collect();
                    if let Some(check) =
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
                }
                let arg_tys: Vec<TypeId> = args
                    .iter()
                    .map(|&a| self.expr_types[a.0 as usize])
                    .collect();
                if let Some(&gty) = self.globals.get(&name) {
                    let ctor_sig = match self.store.get(gty) {
                        Ty::Callable(c) => c.ctor_sigs.first().cloned(),
                        _ => None,
                    };
                    if let Some(sig) = ctor_sig {
                        if !sig.throws.is_empty() {
                            self.record_declared_sync_throws(expr_id, &sig.throws);
                        }
                        if self.store.contains_type_param(sig.ret) {
                            return self.instantiate_sig_ret(&sig, &arg_tys);
                        }
                    }
                }
                if let Some(fact) = self.alloc_new_collection(&name, args, env) {
                    self.pending_expr_fact = Some((expr_id, fact));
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
                let arg_tys: Vec<TypeId> = args
                    .iter()
                    .map(|&a| self.expr_types[a.0 as usize])
                    .collect();
                let ctor_sig = match self.store.get(gty) {
                    Ty::Callable(c) => c.ctor_sigs.first().cloned(),
                    _ => None,
                };
                self.globals.insert(name.clone(), gty);
                self.builtins.ctor_instances.insert(name, inst);
                self.record_expr(callee, gty);
                if let Some(sig) = ctor_sig {
                    if !sig.throws.is_empty() {
                        self.record_declared_sync_throws(expr_id, &sig.throws);
                    }
                    if self.store.contains_type_param(sig.ret) {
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
        let callee_ty = self.infer_expr(callee, env, None);
        if self.store.is_gradual(callee_ty) {
            return callee_ty;
        }
        let arg_tys: Vec<TypeId> = args
            .iter()
            .map(|&a| self.expr_types[a.0 as usize])
            .collect();
        let mut ret = self.construct_from_ty(expr_id, callee_ty, &arg_tys);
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
        arg_tys: &[TypeId],
    ) -> TypeId {
        match self.store.get(callee_ty).clone() {
            Ty::Union(members) => {
                let results: Vec<TypeId> = members
                    .into_iter()
                    .map(|m| self.construct_from_ty(expr_id, m, arg_tys))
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
                let ret = self.instantiate_sig_ret(sig, arg_tys);
                if self.is_non_object_ctor_ret(ret) {
                    c.prototype_ty
                        .unwrap_or_else(|| self.store.open_object(Vec::new(), None, None))
                } else {
                    ret
                }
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

    pub(in crate::infer) fn record_range_check(
        &mut self,
        expr_id: ExprId,
        check: crate::builtins::exceptions::RangeCheckResult,
    ) {
        use crate::builtins::exceptions::RangeCheckResult;
        match check {
            RangeCheckResult::NeverThrows => {
                self.call_throws.insert(expr_id, CallThrowInfo::Never);
            }
            RangeCheckResult::MayThrow(err_name) => {
                let err_inst = self
                    .store
                    .stdlib_nominal_by_name(err_name)
                    .and_then(|nom| self.store.nominal_instance_ty(nom));
                if let Some((frame, _)) = self.throws_stack.last_mut()
                    && let Some(inst) = err_inst
                {
                    frame.push(inst);
                }
                self.call_throws
                    .insert(expr_id, CallThrowInfo::May(vec![Box::from(err_name)]));
                let suppressed = err_inst.is_some_and(|inst| self.is_declared_thrown(inst));
                if !suppressed && self.should_emit_may_throw() {
                    self.emit(
                        TypeDiagCode::MayThrow,
                        expr_id,
                        format!("Call may throw `{err_name}`"),
                        Some(
                            "Guard the arguments before calling or wrap in `try { ... } catch`"
                                .to_string(),
                        ),
                    );
                }
            }
            RangeCheckResult::AlwaysThrows { err_name, msg } => {
                self.record_thrown_error_names(&[err_name]);
                self.call_throws
                    .insert(expr_id, CallThrowInfo::Always(vec![Box::from(err_name)]));
                if self.in_try_catch_depth == 0 && !self.in_expected_throw {
                    self.emit(
                        TypeDiagCode::AlwaysThrows,
                        expr_id,
                        format!("Call always throws {err_name} (\"{msg}\")"),
                        None,
                    );
                }
            }
        }
    }

    pub(in crate::infer) fn should_emit_may_throw(&self) -> bool {
        self.in_try_catch_depth == 0
            && !self.in_expected_throw
            && (self.return_stack.is_empty() || self.in_entrypoint_callback)
    }

    pub(in crate::infer) fn emit_may_throw(
        &mut self,
        expr_id: ExprId,
        errs: &[crate::summary::ErrShape],
    ) {
        if !self.should_emit_may_throw() || errs.is_empty() {
            return;
        }
        let mut names: Vec<&str> = errs
            .iter()
            .filter(|e| {
                let name = e.display_name();
                let inst = self
                    .store
                    .stdlib_nominal_by_name(name)
                    .and_then(|nom| self.store.nominal_instance_ty(nom));
                !inst.is_some_and(|i| self.is_declared_thrown(i))
            })
            .map(|e| e.display_name())
            .collect();
        names.sort();
        names.dedup();
        if names.is_empty() {
            return;
        }
        self.emit(
            TypeDiagCode::MayThrow,
            expr_id,
            format!("Call may throw `{}`", names.join(" | ")),
            Some("Guard the arguments before calling or wrap in `try { ... } catch`".to_string()),
        );
    }

    pub(super) fn apply_param_field_deltas(
        &mut self,
        sig: &FnSig,
        args: &[ExprId],
        env: &mut FlowEnv,
    ) {
        let Some(summary) = sig.summary.as_deref() else {
            return;
        };
        if summary.param_field_deltas.is_empty() {
            return;
        }
        for (pidx, prop, exp_ty) in &summary.param_field_deltas {
            let Some(&arg_expr) = args.get(*pidx as usize) else {
                continue;
            };
            let delta_ty = import_ty(&mut self.store, exp_ty);
            let is_unknown_delta = matches!(self.store.get(delta_ty), Ty::Unknown);
            if let Some(target_path) = self.extract_access_path(arg_expr) {
                if let Some(b) = target_path.as_binding() {
                    let cur_obj = env.get_binding(b);
                    if is_unknown_delta
                        && let Some(existing) =
                            crate::builtins::lookup_member_on_type(&mut self.store, cur_obj, prop)
                        && !matches!(self.store.get(existing), Ty::Unknown)
                    {
                        continue;
                    }
                    let field_path = crate::infer::flow::AccessPath::member(
                        crate::infer::flow::AccessRoot::Binding(b),
                        prop.clone(),
                    );
                    env.invalidate_path_prefix(&field_path);
                    let updated = self.store.merge_object_prop(cur_obj, prop, delta_ty);
                    env.set_binding(b, updated);
                } else if !target_path.props.is_empty()
                    && let Some(outer_ty) = env.get_path(&target_path)
                {
                    if is_unknown_delta
                        && let Some(existing) =
                            crate::builtins::lookup_member_on_type(&mut self.store, outer_ty, prop)
                        && !matches!(self.store.get(existing), Ty::Unknown)
                    {
                        continue;
                    }
                    let updated = self.store.merge_object_prop(outer_ty, prop, delta_ty);
                    env.narrow_path(target_path, updated);
                }
            }
        }
    }

    pub(super) fn apply_this_field_deltas(
        &mut self,
        sig: &FnSig,
        recv_expr: ExprId,
        env: &mut FlowEnv,
    ) {
        let Some(summary) = sig.summary.as_deref() else {
            return;
        };
        if summary.this_field_deltas.is_empty() {
            return;
        }
        let Some(recv_path) = self.extract_access_path(recv_expr) else {
            return;
        };
        for (prop, exp_ty) in &summary.this_field_deltas {
            let delta_ty = import_ty(&mut self.store, exp_ty);
            if let Some(field_path) = recv_path.extend(prop.clone()) {
                env.invalidate_path_children(&field_path);
                env.narrow_path(field_path, delta_ty);
            }
        }
    }

    pub(super) fn eval_fn_summary_call(
        &mut self,
        expr_id: ExprId,
        sig: &FnSig,
        args: &[ExprId],
        arg_tys: &[TypeId],
        env: &mut FlowEnv,
    ) -> Option<TypeId> {
        let summary = sig.summary.as_ref()?;
        let eval_res = eval_fn_summary(&mut self.store, summary, arg_tys, 0);
        let info = CallThrowInfo::from_state(&eval_res.throw_state);
        self.call_throws.insert(expr_id, info);
        match &eval_res.throw_state {
            ThrowState::Always(errs) => {
                let mut err_names: Vec<&str> = errs.iter().map(|e| e.display_name()).collect();
                err_names.sort();
                err_names.dedup();
                self.record_thrown_error_names(&err_names);
                let is_unconditional_helper = if summary.can_return
                    == crate::summary::GuardId::FALSE
                {
                    true
                } else {
                    let abstract_args = vec![TypeStore::DYNAMIC_PARAM; arg_tys.len()];
                    let abstract_res = eval_fn_summary(&mut self.store, summary, &abstract_args, 0);
                    matches!(abstract_res.throw_state, ThrowState::Always(_))
                };
                let msg_hint = self.lookup_throw_message(expr_id, err_names.first().copied());
                if self.in_try_catch_depth == 0
                    && !self.in_expected_throw
                    && !is_unconditional_helper
                {
                    let label = if let Some(m) = msg_hint {
                        format!("Call always throws {} (\"{}\")", err_names.join(" | "), m)
                    } else {
                        format!("Call always throws {}", err_names.join(" | "))
                    };
                    self.emit(TypeDiagCode::AlwaysThrows, expr_id, label, None);
                }
                return Some(TypeStore::NEVER);
            }
            ThrowState::May(errs) => {
                if let Some((frame, _)) = self.throws_stack.last_mut() {
                    for e in errs {
                        if let Some(nom) = self.store.stdlib_nominal_by_name(e.display_name())
                            && let Some(inst) = self.store.nominal_instance_ty(nom)
                        {
                            frame.push(inst);
                        }
                    }
                }
                self.emit_may_throw(expr_id, &eval_res.domain_throws);
            }
            ThrowState::Never => {}
        }
        for (pidx, atom) in eval_res.post_narrowings {
            if let Some(&arg_expr) = args.get(pidx)
                && let Some(target) = self.extract_binding_or_member(arg_expr)
            {
                let target: NarrowTarget = target;
                self.apply_guard_atom_narrowing(&target, &atom, env);
            }
        }
        let eval_has_void = match self.store.get(eval_res.ret) {
            Ty::Void => true,
            Ty::Union(ms) => ms.iter().any(|&m| matches!(self.store.get(m), Ty::Void)),
            _ => false,
        };
        let sig_has_void_or_undef = match self.store.get(sig.ret) {
            Ty::Void | Ty::Undefined => true,
            Ty::Union(ms) => ms
                .iter()
                .any(|&m| matches!(self.store.get(m), Ty::Void | Ty::Undefined)),
            _ => false,
        };
        let eval_is_unknown_promise = matches!(
            (self.store.get(eval_res.ret), self.store.get(sig.ret)),
            (Ty::Promise(ei), Ty::Promise(si))
                if (matches!(self.store.get(*ei), Ty::Unknown) || self.store.is_gradual(*ei))
                    && !matches!(self.store.get(*si), Ty::Unknown)
        );
        if !eval_is_unknown_promise
            && !matches!(self.store.get(eval_res.ret), Ty::Unknown)
            && (!eval_has_void || sig_has_void_or_undef)
        {
            if let (Ty::Object(mut eval_obj), Ty::Object(sig_obj)) = (
                self.store.get(eval_res.ret).clone(),
                self.store.get(sig.ret).clone(),
            ) {
                let mut changed = false;
                for prop in &mut eval_obj.properties {
                    if matches!(self.store.get(prop.ty), Ty::Unknown)
                        && let Some(sig_prop) =
                            sig_obj.properties.iter().find(|sp| sp.name == prop.name)
                        && !matches!(self.store.get(sig_prop.ty), Ty::Unknown)
                        && !self.store.contains_type_param(sig_prop.ty)
                    {
                        prop.ty = sig_prop.ty;
                        changed = true;
                    }
                }
                if changed {
                    return Some(self.store.intern(Ty::Object(eval_obj)));
                }
            }
            return Some(eval_res.ret);
        }
        None
    }
}
