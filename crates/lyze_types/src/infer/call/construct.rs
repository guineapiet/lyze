use lyze_hir::{Expr, ExprId};

use crate::heap::{HeapFact, InstanceTypestate};
use crate::summary::{CallThrowInfo, ThrowState, eval_fn_summary};
use crate::ty::{FnSig, Ty, TypeId, TypeStore};

use crate::infer::narrow::NarrowTarget;
use crate::infer::{FlowEnv, InferCtx, TypeDiagCode};

impl<'a> InferCtx<'a> {
    pub(in crate::infer) fn infer_new(
        &mut self,
        expr_id: ExprId,
        callee: ExprId,
        args: &[ExprId],
        env: &mut FlowEnv,
    ) -> TypeId {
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
                let _ = self.infer_expr(callee, env, None);
                self.pending_expr_fact = Some((
                    expr_id,
                    HeapFact::Instance(InstanceTypestate::new(name, init_fields)),
                ));
                return inst;
            }
            if let Some(b) = resolved
                && let Some(&nom) = self.fn_prototypes.get(&b)
                && let Some(inst) = self.store.nominal_instance_ty(nom)
            {
                let _ = self.infer_expr(callee, env, None);
                return inst;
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
                        Ty::Function(sig) => Some(sig.clone()),
                        Ty::Object(obj) => obj.ctor_sig.as_deref().cloned(),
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
                    Ty::Function(sig) => Some(sig.clone()),
                    Ty::Object(obj) => obj.ctor_sig.as_deref().cloned(),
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
        let callee_ty = self.infer_expr(callee, env, None);
        if self.store.is_gradual(callee_ty) {
            return callee_ty;
        }
        let arg_tys: Vec<TypeId> = args
            .iter()
            .map(|&a| self.expr_types[a.0 as usize])
            .collect();
        let ret = self.construct_from_ty(expr_id, callee_ty, &arg_tys);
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
            Ty::Function(sig) => self.instantiate_sig_ret(&sig, arg_tys),
            Ty::Object(obj) if obj.ctor_sig.is_some() => match obj.ctor_sig.as_deref() {
                Some(sig) => self.instantiate_sig_ret(sig, arg_tys),
                None => TypeStore::UNKNOWN,
            },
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
                if let Some((frame, _)) = self.throws_stack.last_mut()
                    && let Some(nom) = self.store.nominal_by_name(err_name)
                    && let Some(inst) = self.store.nominal_instance_ty(nom)
                {
                    frame.push(inst);
                }
                self.call_throws
                    .insert(expr_id, CallThrowInfo::May(vec![Box::from(err_name)]));
                if self.should_emit_may_throw() {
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
                self.call_throws
                    .insert(expr_id, CallThrowInfo::Always(vec![Box::from(err_name)]));
                if !self.in_expected_throw {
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
        let mut names: Vec<&str> = errs.iter().map(|e| e.display_name()).collect();
        names.sort();
        names.dedup();
        self.emit(
            TypeDiagCode::MayThrow,
            expr_id,
            format!("Call may throw `{}`", names.join(" | ")),
            Some("Guard the arguments before calling or wrap in `try { ... } catch`".to_string()),
        );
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
                let err_names: Vec<&str> = errs.iter().map(|e| e.display_name()).collect();
                let msg_hint = self.lookup_throw_message(expr_id, err_names.first().copied());
                if !self.in_expected_throw {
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
                        if let Some(nom) = self.store.nominal_by_name(e.display_name())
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
        if !matches!(self.store.get(eval_res.ret), Ty::Unknown)
            && (!matches!(self.store.get(eval_res.ret), Ty::Void)
                || matches!(self.store.get(sig.ret), Ty::Void | Ty::Unknown))
        {
            return Some(eval_res.ret);
        }
        None
    }
}
