use lyze_hir::{CallArg, Expr, ExprId};

use crate::infer::{FlowEnv, InferCtx, TypeDiagCode};
use crate::ty::{FnSig, ParamTy, Ty, TypeId, TypeStore};

impl<'a> InferCtx<'a> {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn call_overloaded_sigs(
        &mut self,
        expr_id: ExprId,
        callee: ExprId,
        sigs: &[FnSig],
        args: &[CallArg],
        is_deferred_call: bool,
        is_entrypoint_call: bool,
        env: &mut FlowEnv,
        contextual: Option<TypeId>,
    ) -> TypeId {
        let arg_ids: Vec<ExprId> = args.iter().map(|a| a.expr_id()).collect();
        let mut arg_tys = vec![TypeStore::UNKNOWN; args.len()];
        let mut fn_indices = Vec::new();
        for (idx, &a) in arg_ids.iter().enumerate() {
            if matches!(self.hir.exprs[a.0 as usize], Expr::Function(_)) {
                fn_indices.push(idx);
                continue;
            }
            let ctx = if matches!(self.hir.exprs[a.0 as usize], Expr::Object(_)) {
                sigs.iter().find_map(|s| {
                    let p = s.params.get(idx)?;
                    match self.store.get(p.ty) {
                        Ty::Object(o)
                            if o.properties.iter().any(|pr| self.has_literal_type(pr.ty)) =>
                        {
                            Some(p.ty)
                        }
                        _ => None,
                    }
                })
            } else {
                None
            };
            arg_tys[idx] = self.infer_call_arg_expr(callee, args, idx, a, env, ctx);
        }
        let is_expected_throw = self.is_expected_throw_call(expr_id);
        let prev_exp = self.in_expected_throw;
        if is_expected_throw {
            self.in_expected_throw = true;
        }
        for idx in fn_indices {
            let a = arg_ids[idx];
            if let Expr::Function(func) = self.hir.exprs[a.0 as usize].clone() {
                let ctx_sig = self.extract_overload_callback_ctx(sigs, idx, &arg_tys);
                let ty = if is_deferred_call {
                    self.infer_deferred_callback(
                        a,
                        &func,
                        env,
                        ctx_sig.as_ref(),
                        is_entrypoint_call,
                    )
                } else {
                    self.infer_sync_callback(&func, env, ctx_sig.as_ref())
                };
                arg_tys[idx] = self.record_expr(a, ty);
            }
        }
        self.in_expected_throw = prev_exp;
        self.record_overload_param_demands(sigs, args, &arg_tys, env);
        if let Some(matched) = sigs.iter().find(|sig| {
            if self.store.sig_has_type_param(sig) {
                let mut subst = Vec::new();
                for (i, &at) in arg_tys.iter().enumerate() {
                    if let Some(pat) = sig.params.get(i).map(|p| p.ty).or(sig.rest_param) {
                        self.store.unify_type_param_widen(pat, at, &mut subst);
                    }
                }
                let inst = self.store.substitute_fn_sig(sig, &subst);
                self.sig_matches_args(&inst, &arg_tys)
            } else {
                self.sig_matches_args(sig, &arg_tys)
            }
        }) {
            return self.call_matched_overload_sig(
                expr_id, callee, matched, args, &arg_tys, env, contextual,
            );
        }
        self.apply_reentrancy_widening_on_call(callee, &arg_ids, None, env);
        let has_spread = args.iter().any(|a| a.is_spread());
        if !has_spread {
            self.check_overload_fallback(sigs, &arg_ids, &arg_tys, expr_id);
        }
        if let Some(last) = sigs.last() {
            self.instantiate_sig_ret(last, &arg_tys)
        } else {
            self.placeholder_ty()
        }
    }

    fn extract_overload_callback_ctx(
        &mut self,
        sigs: &[FnSig],
        cb_idx: usize,
        pass1_tys: &[TypeId],
    ) -> Option<FnSig> {
        let mut compatible: Vec<&FnSig> = sigs
            .iter()
            .filter(|s| {
                let min_req = s.params.iter().take_while(|p| !p.optional).count();
                if pass1_tys.len() < min_req {
                    return false;
                }
                if s.rest_param.is_none() && pass1_tys.len() > s.params.len() {
                    return false;
                }
                for (i, &at) in pass1_tys.iter().enumerate() {
                    if i == cb_idx || matches!(self.store.get(at), Ty::Unknown) {
                        continue;
                    }
                    let Some(p) = s.params.get(i) else {
                        if s.rest_param.is_some() {
                            continue;
                        }
                        return false;
                    };
                    let ok = if self.store.contains_type_param(p.ty) {
                        true
                    } else if p.optional {
                        self.store.is_assignable_to_optional(at, p.ty)
                    } else {
                        self.store.is_assignable(at, p.ty)
                    };
                    if !ok {
                        return false;
                    }
                }
                true
            })
            .collect();
        if compatible.is_empty() {
            compatible = sigs.iter().filter(|s| cb_idx < s.params.len()).collect();
        }
        let mut cb_sigs = Vec::new();
        for s in compatible {
            if let Some(p) = s.params.get(cb_idx) {
                let p_ty = if self.store.sig_has_type_param(s) {
                    let mut subst = Vec::new();
                    for (i, &at) in pass1_tys.iter().enumerate() {
                        if i != cb_idx
                            && !matches!(self.store.get(at), Ty::Unknown)
                            && let Some(sp) = s.params.get(i)
                        {
                            self.store.unify_type_param_widen(sp.ty, at, &mut subst);
                        }
                    }
                    self.store.substitute_type_params(p.ty, &subst)
                } else {
                    p.ty
                };
                if let Some(cs) =
                    crate::infer::lifecycle::extract_fn_param_sig_hint(p_ty, &self.store)
                {
                    cb_sigs.push(cs);
                }
            }
        }
        if cb_sigs.is_empty() {
            return None;
        }
        if cb_sigs.len() == 1 {
            return cb_sigs.pop();
        }
        let max_params = cb_sigs.iter().map(|s| s.params.len()).max().unwrap_or(0);
        let mut merged_params = Vec::with_capacity(max_params);
        for pi in 0..max_params {
            let tys: Vec<TypeId> = cb_sigs
                .iter()
                .filter_map(|s| s.params.get(pi).map(|p| p.ty))
                .collect();
            if tys.is_empty() {
                break;
            }
            let ty = self.store.union(tys);
            let optional = cb_sigs
                .iter()
                .any(|s| s.params.get(pi).is_none_or(|p| p.optional));
            let name = cb_sigs[0]
                .params
                .get(pi)
                .map(|p| p.name.clone())
                .unwrap_or_else(|| format!("arg{pi}").into());
            merged_params.push(ParamTy { name, ty, optional });
        }
        Some(FnSig::simple(merged_params, None, TypeStore::UNKNOWN))
    }

    #[allow(clippy::too_many_arguments)]
    fn call_matched_overload_sig(
        &mut self,
        expr_id: ExprId,
        callee: ExprId,
        sig: &FnSig,
        args: &[CallArg],
        arg_tys: &[TypeId],
        env: &mut FlowEnv,
        contextual: Option<TypeId>,
    ) -> TypeId {
        let arg_ids: Vec<ExprId> = args.iter().map(|a| a.expr_id()).collect();
        if sig.this_ty.is_some()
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
        let is_generic =
            self.store.sig_has_type_param(sig) && (sig.tp_count > 0 || self.poly_tp_offset == 0);
        let inst_sig = if is_generic {
            let mut subst = Vec::new();
            if let Some(ctx_ty) = contextual {
                self.store.unify_type_param(sig.ret, ctx_ty, &mut subst);
            }
            for (i, &at) in arg_tys.iter().enumerate() {
                if let Some(pat) = sig.params.get(i).map(|p| p.ty).or(sig.rest_param) {
                    self.store.unify_type_param_widen(pat, at, &mut subst);
                }
            }
            if sig.tp_count > 0 {
                let lo = sig.tp_base as usize;
                let hi = (sig.tp_base.saturating_add(sig.tp_count)) as usize;
                for (i, slot) in subst.iter_mut().enumerate() {
                    if i < lo || i >= hi {
                        *slot = None;
                    }
                }
            }
            self.store.substitute_fn_sig(sig, &subst)
        } else {
            sig.clone()
        };
        self.apply_param_field_deltas(sig, &arg_ids, env);
        self.apply_reentrancy_widening_on_call(callee, &arg_ids, Some(sig), env);
        if let Expr::Member { object: recv, .. } = self.hir.exprs[callee.0 as usize] {
            self.apply_this_field_deltas(sig, recv, env);
        }
        if !sig.rejects.is_empty() {
            if let Some(refined) = self.refine_fetch_rejects(callee, arg_tys) {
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
                self.apply_method_call_with_typestate(expr_id, recv, sig, arg_tys, env)
        {
            return ret;
        }
        let outcome = if sig.rejects.is_empty() {
            self.eval_fn_summary_call(expr_id, sig, inst_sig.ret, &arg_ids, arg_tys, env)
        } else {
            super::construct_summary::SummaryCallOutcome {
                ret: None,
                always_throws: false,
                may_throw_names: Vec::new(),
            }
        };
        if sig.rejects.is_empty() && !outcome.always_throws {
            self.emit_merged_call_throws(expr_id, sig, &outcome.may_throw_names);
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
        if let Some(ret) = outcome.ret {
            return ret;
        }
        if is_generic {
            inst_sig.ret
        } else {
            self.instantiate_sig_ret(sig, arg_tys)
        }
    }

    pub(super) fn emit_merged_call_throws(
        &mut self,
        expr_id: ExprId,
        sig: &FnSig,
        summary_may_names: &[Box<str>],
    ) {
        let mut combined: Vec<Box<str>> = summary_may_names.to_vec();
        if sig.summary.is_none()
            && matches!(
                self.call_throws.get(&expr_id),
                Some(crate::summary::CallThrowInfo::Never)
            )
        {
            return;
        }
        let include_ambient = self.options.strict_throws && !sig.ambient_throws.is_empty();
        let extra_src: Vec<TypeId> = if include_ambient {
            sig.throws
                .iter()
                .chain(sig.ambient_throws.iter())
                .copied()
                .collect()
        } else {
            sig.throws.clone()
        };
        if !extra_src.is_empty() {
            if let Some(summary) = sig.summary.as_deref() {
                let extra: Vec<TypeId> = extra_src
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
                if !extra.is_empty() {
                    if let Some((frame, _)) = self.throws_stack.last_mut() {
                        frame.extend(extra.iter().copied());
                    }
                    let names = self.type_display_names(&extra);
                    combined.extend(names.into_iter().map(|s| Box::from(s.as_str())));
                }
            } else {
                if let Some((frame, _)) = self.throws_stack.last_mut() {
                    frame.extend(extra_src.iter().copied());
                }
                let names = self.type_display_names(&extra_src);
                combined.extend(names.into_iter().map(|s| Box::from(s.as_str())));
            }
        }
        combined.sort();
        combined.dedup();
        if !combined.is_empty() {
            self.call_throws.insert(
                expr_id,
                crate::summary::CallThrowInfo::May(combined.clone()),
            );
            self.emit_may_throw_names(expr_id, &combined);
        }
    }

    pub(super) fn widen_iife_arg_ty(&mut self, ty: TypeId) -> TypeId {
        match self.store.get(ty).clone() {
            Ty::StringLiteral(_) => TypeStore::STRING,
            Ty::NumberLiteral(_) => TypeStore::NUMBER,
            Ty::BoolLiteral(_) => TypeStore::BOOLEAN,
            _ => ty,
        }
    }
}
