use lyze_hir::{CallArg, Expr, ExprId};

use crate::infer::{FlowEnv, InferCtx, TypeDiagCode};
use crate::ty::{FnCallKind, FnSig, Ty, TypeId, TypeStore};

fn summary_calls_param(s: &crate::summary::ExportedFnSummary, param_idx: usize, depth: u8) -> bool {
    if depth > 6 {
        return false;
    }
    s.nodes.iter().any(|n| match n {
        crate::summary::SymNode::CallCallee {
            callee_param: Some(pidx),
            ..
        } => *pidx as usize == param_idx,
        crate::summary::SymNode::CallCallee {
            summary_ref: Some(sub),
            args,
            ..
        } => args.iter().enumerate().any(|(sub_i, arg_sym)| {
            matches!(
                s.nodes.get(arg_sym.0 as usize),
                Some(crate::summary::SymNode::Param(pidx)) if *pidx as usize == param_idx
            ) && summary_calls_param(sub, sub_i, depth + 1)
        }),
        _ => false,
    })
}

impl<'a> InferCtx<'a> {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn call_fn_sig(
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
                Some(
                    "Call as `obj.method(...)`, bind with `.bind(obj)`, or wrap in an arrow function"
                        .to_string(),
                ),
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
        let has_tp = self.store.sig_has_type_param(sig);
        let callee_is_param =
            match &self.hir.exprs[callee.0 as usize] {
                Expr::Ident { ref_id } => self.hir.references[ref_id.0 as usize]
                    .resolved
                    .is_some_and(|b| {
                        let bkind = self.hir.bindings[b.0 as usize].kind;
                        bkind == lyze_hir::BindingKind::Param
                            || (matches!(
                                bkind,
                                lyze_hir::BindingKind::Const
                                    | lyze_hir::BindingKind::Let
                                    | lyze_hir::BindingKind::Var
                            ) && self.hir.stmts.iter().any(|st| {
                                if let lyze_hir::Stmt::VarDecl { declarators, .. } = st {
                                    declarators.iter().any(|d| {
                                        matches!(d.pattern, lyze_hir::Pattern::Ident(db) if db == b)
                                        && d.init.is_some_and(|init| {
                                            match &self.hir.exprs[init.0 as usize] {
                                                Expr::Ident { ref_id: r2 } => self.hir.references
                                                    [r2.0 as usize]
                                                    .resolved
                                                    .is_some_and(|b2| {
                                                        self.hir.bindings[b2.0 as usize].kind
                                                            == lyze_hir::BindingKind::Param
                                                    }),
                                                Expr::Member { object, .. } => matches!(
                                                    &self.hir.exprs[object.0 as usize],
                                                    Expr::Ident { ref_id: r2 }
                                                        if self.hir.references[r2.0 as usize]
                                                            .resolved
                                                            .is_some_and(|b2| {
                                                                self.hir.bindings[b2.0 as usize]
                                                                    .kind
                                                                    == lyze_hir::BindingKind::Param
                                                            })
                                                ),
                                                _ => false,
                                            }
                                        })
                                    })
                                } else {
                                    false
                                }
                            }))
                    }),
                Expr::Member { object, .. } => matches!(
                    &self.hir.exprs[object.0 as usize],
                    Expr::Ident { ref_id }
                        if self.hir.references[ref_id.0 as usize]
                            .resolved
                            .is_some_and(|b| {
                                self.hir.bindings[b.0 as usize].kind == lyze_hir::BindingKind::Param
                            })
                ),
                _ => false,
            };
        let is_generic =
            has_tp && (sig.tp_count > 0 || self.poly_tp_offset == 0 || !callee_is_param);
        let mut subst: Vec<Option<TypeId>> = Vec::new();
        let arg_tys: Vec<TypeId> = if is_generic {
            if let Some(ctx_ty) = contextual
                && !matches!(self.store.get(ctx_ty), Ty::Unknown)
            {
                self.store.unify_type_param(sig.ret, ctx_ty, &mut subst);
            }
            let mut results = vec![TypeStore::UNKNOWN; args.len()];
            let mut deferred_indices = Vec::new();
            let mut non_fn_indices = Vec::new();
            let mut next_fresh_tp = sig.tp_base.saturating_add(sig.tp_count);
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
                let ctx = pat.and_then(|p| self.store.contextual_generic_param_hint(p, &subst, 0));
                results[i] = self.infer_call_arg_expr(callee, args, i, a, env, ctx);
                non_fn_indices.push(i);
            }
            for &i in &non_fn_indices {
                let arg = args[i];
                let pat = if arg.is_spread() {
                    None
                } else {
                    sig.params.get(i).map(|p| p.ty).or(sig.rest_param)
                };
                let mut at = results[i];
                if let Some(p_ty) = pat {
                    if !arg.is_spread()
                        && let Some((_, cur_elem)) =
                            self.widening_eligible_unannotated_array(arg.expr_id(), env)
                        && let Some(written_elem) =
                            self.written_elem_ty_for_param(sig, i, p_ty, &results)
                        && !matches!(self.store.get(written_elem), Ty::Unknown | Ty::Never)
                    {
                        let widened_elem = if cur_elem == TypeStore::NEVER
                            || cur_elem == TypeStore::DYNAMIC_UNRESOLVED
                        {
                            written_elem
                        } else {
                            self.store.union([cur_elem, written_elem])
                        };
                        let widened_arr = self.store.array(widened_elem);
                        if self.store.contains_type_param(p_ty)
                            || self.store.is_assignable(widened_arr, p_ty)
                        {
                            at = widened_arr;
                        }
                    }
                    let unify_at = if let Ty::Callable(mut c) = self.store.get(at).clone()
                        && c.call_sigs.len() == 1
                        && c.call_sigs[0].tp_count > 0
                    {
                        let s0 = &c.call_sigs[0];
                        let fresh_base = next_fresh_tp.max(subst.len() as u8);
                        if fresh_base < 200 {
                            next_fresh_tp = fresh_base.saturating_add(s0.tp_count);
                            let max_tp = s0.tp_base.saturating_add(s0.tp_count) as usize;
                            let mut shift: Vec<Option<TypeId>> = (0..max_tp)
                                .map(|idx| Some(self.store.intern(Ty::TypeParam(idx as u8))))
                                .collect();
                            for off in 0..s0.tp_count {
                                let src = s0.tp_base.saturating_add(off) as usize;
                                let dst = fresh_base.saturating_add(off);
                                if src < shift.len() {
                                    shift[src] = Some(self.store.intern(Ty::TypeParam(dst)));
                                }
                            }
                            let shifted = self.store.substitute_fn_sig(s0, &shift);
                            c.call_sigs[0] = shifted;
                            c.call_sigs[0].tp_base = fresh_base;
                            self.store.callable(c)
                        } else {
                            at
                        }
                    } else {
                        at
                    };
                    self.store
                        .unify_type_param_widen(p_ty, unify_at, &mut subst);
                }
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
                let callee_is_sync_param = sig
                    .summary
                    .as_ref()
                    .is_some_and(|s| summary_calls_param(s, i, 0));
                let pat_has_tp_ret = pat.is_some_and(|p| match self.store.get(p) {
                    Ty::Callable(c) => c
                        .call_sigs
                        .first()
                        .is_some_and(|s| self.store.contains_type_param(s.ret)),
                    _ => false,
                });
                let pat_has_unbound_tp_param = pat.is_some_and(|p| match self.store.get(p) {
                    Ty::Callable(c) => c.call_sigs.first().is_some_and(|s| {
                        s.params.iter().any(|sp| {
                            matches!(
                                self.store.get(sp.ty),
                                Ty::TypeParam(idx)
                                    if subst
                                        .get(*idx as usize)
                                        .and_then(|v| *v)
                                        .is_none_or(|t| matches!(self.store.get(t), Ty::TypeParam(_)))
                            )
                        })
                    }),
                    _ => false,
                });
                let at = if is_deferred_call
                    && !callee_is_sync_param
                    && !pat_has_tp_ret
                    && let Expr::Function(func) = self.hir.exprs[a.0 as usize].clone()
                {
                    let ctx_sig = if pat_has_unbound_tp_param {
                        None
                    } else {
                        ctx.and_then(|c| {
                            super::super::lifecycle::extract_fn_param_sig_hint(c, &self.store)
                        })
                    };
                    let ty = self.infer_deferred_callback(
                        a,
                        &func,
                        env,
                        ctx_sig.as_ref(),
                        is_entrypoint_call,
                    );
                    self.record_expr(a, ty)
                } else if (callee_is_sync_param || pat_has_tp_ret)
                    && let Expr::Function(func) = self.hir.exprs[a.0 as usize].clone()
                {
                    let ctx_sig = if pat_has_unbound_tp_param {
                        None
                    } else {
                        ctx.and_then(|c| {
                            super::super::lifecycle::extract_fn_param_sig_hint(c, &self.store)
                        })
                    };
                    let ty = self.infer_sync_callback(&func, env, ctx_sig.as_ref());
                    self.record_expr(a, ty)
                } else {
                    self.infer_call_arg_expr(callee, args, i, a, env, ctx)
                };
                if let Some(p_ty) = pat {
                    let unify_at = if let Ty::Callable(mut c) = self.store.get(at).clone()
                        && c.call_sigs.len() == 1
                        && c.call_sigs[0].tp_count > 0
                    {
                        let s0 = &c.call_sigs[0];
                        let fresh_base = next_fresh_tp.max(subst.len() as u8);
                        if fresh_base < 200 {
                            next_fresh_tp = fresh_base.saturating_add(s0.tp_count);
                            let max_tp = s0.tp_base.saturating_add(s0.tp_count) as usize;
                            let mut shift: Vec<Option<TypeId>> = (0..max_tp)
                                .map(|idx| Some(self.store.intern(Ty::TypeParam(idx as u8))))
                                .collect();
                            for off in 0..s0.tp_count {
                                let src = s0.tp_base.saturating_add(off) as usize;
                                let dst = fresh_base.saturating_add(off);
                                if src < shift.len() {
                                    shift[src] = Some(self.store.intern(Ty::TypeParam(dst)));
                                }
                            }
                            let shifted = self.store.substitute_fn_sig(s0, &shift);
                            c.call_sigs[0] = shifted;
                            c.call_sigs[0].tp_base = fresh_base;
                            self.store.callable(c)
                        } else {
                            at
                        }
                    } else {
                        at
                    };
                    self.store
                        .unify_type_param_widen(p_ty, unify_at, &mut subst);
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
                    let callee_is_sync_param = sig
                        .summary
                        .as_ref()
                        .is_some_and(|s| summary_calls_param(s, i, 0));
                    if is_deferred_call
                        && !callee_is_sync_param
                        && let Expr::Function(func) = self.hir.exprs[a.0 as usize].clone()
                    {
                        let ctx_sig = ctx.and_then(|c| {
                            super::super::lifecycle::extract_fn_param_sig_hint(c, &self.store)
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
                    if callee_is_sync_param
                        && let Expr::Function(func) = self.hir.exprs[a.0 as usize].clone()
                    {
                        let ctx_sig = ctx.and_then(|c| {
                            super::super::lifecycle::extract_fn_param_sig_hint(c, &self.store)
                        });
                        let ty = self.infer_sync_callback(&func, env, ctx_sig.as_ref());
                        return self.record_expr(a, ty);
                    }
                    self.infer_call_arg_expr(callee, args, i, a, env, ctx)
                })
                .collect()
        };
        self.in_expected_throw = prev_exp;
        let inst_sig = if is_generic {
            let hi_bound = if sig.tp_count > 0 {
                sig.tp_base.saturating_add(sig.tp_count) as usize
            } else {
                subst.len()
            };
            if subst.len() > hi_bound {
                for _ in 0..3 {
                    let snap = subst.clone();
                    for (slot_idx, slot) in subst.iter_mut().enumerate() {
                        if let Some(t) = *slot
                            && self.store.contains_type_param(t)
                        {
                            let flat: Vec<Option<TypeId>> = (0..snap.len())
                                .map(|idx| {
                                    if idx == slot_idx {
                                        Some(self.store.intern(Ty::TypeParam(idx as u8)))
                                    } else {
                                        snap[idx].or_else(|| {
                                            Some(self.store.intern(Ty::TypeParam(idx as u8)))
                                        })
                                    }
                                })
                                .collect();
                            let next = self.store.substitute_type_params(t, &flat);
                            if next != t {
                                *slot = Some(next);
                            }
                        }
                    }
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
                if subst.len() < hi {
                    subst.resize(hi, None);
                }
                for slot in subst.iter_mut().take(hi).skip(lo) {
                    if slot.is_none() {
                        *slot = Some(if self.options.strict {
                            TypeStore::UNKNOWN
                        } else {
                            TypeStore::DYNAMIC_UNRESOLVED
                        });
                    }
                }
            }
            self.store.substitute_fn_sig(sig, &subst)
        } else {
            sig.clone()
        };
        let sig_ref = &inst_sig;
        self.record_call_param_demands(sig, sig_ref, args, env);
        let summary_always_throws = sig.rejects.is_empty()
            && !args.iter().any(|a| a.is_spread())
            && sig_ref.summary.as_ref().is_some_and(|s| {
                (!s.throws.is_empty() || sig.arity == crate::ty::ArityMode::PlainJs)
                    && s.can_return != crate::summary::GuardId::FALSE
                    && matches!(
                        crate::summary::eval_fn_summary(&mut self.store, s, &arg_tys, 0)
                            .throw_state,
                        crate::summary::ThrowState::Always(_)
                    )
            });
        if !self.options.strict
            && !args.iter().any(|a| a.is_spread())
            && let Expr::Ident { ref_id } = self.hir.exprs[callee.0 as usize]
            && let Some(fn_b) = self.hir.references[ref_id.0 as usize].resolved
            && !self.in_setup_fn_stack.contains(&fn_b)
        {
            let outer_reads = if let Some(func) = self
                .lifecycle_frames
                .iter()
                .rev()
                .find_map(|f| f.fn_decls.get(&fn_b))
            {
                super::super::lifecycle::deps::collect_fn_deps(self.hir, func)
                    .reads
                    .into_iter()
                    .filter(|&rb| (rb.0 as usize) < env.bindings.len())
                    .map(|rb| (rb, env.get_binding(rb)))
                    .collect()
            } else {
                Vec::new()
            };
            let slots = self.local_fn_call_args.entry(fn_b).or_default();
            if slots.len() < 16 {
                slots.push(super::super::lifecycle::LocalFnCallSite {
                    args: arg_tys.clone(),
                    outer_reads,
                });
            }
        }
        let diags_before_call_check = self.diagnostics.len();
        if !summary_always_throws {
            self.check_call_sig(expr_id, sig_ref, args, &arg_tys, env);
        }
        let call_check_emitted = self.diagnostics.len() > diags_before_call_check;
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
                self.apply_method_call_with_typestate(expr_id, recv, sig_ref, &arg_tys, env)
        {
            return ret;
        }
        let outcome = if sig.rejects.is_empty()
            && !(call_check_emitted
                && sig_ref
                    .summary
                    .as_ref()
                    .is_some_and(|s| s.throws.is_empty()))
        {
            self.eval_fn_summary_call(expr_id, sig_ref, inst_sig.ret, &arg_ids, &arg_tys, env)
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
        if let Some(ret) = outcome.ret
            && !self.store.has_free_type_param(ret)
            && (!is_generic || !matches!(self.store.get(ret), Ty::Unknown | Ty::Dynamic(_)))
            && !(matches!(self.store.get(inst_sig.ret), Ty::Promise(_))
                && !matches!(self.store.get(ret), Ty::Promise(_)))
        {
            return ret;
        }
        if is_generic || matches!(self.store.get(inst_sig.ret), Ty::Promise(_)) {
            return inst_sig.ret;
        }
        if has_tp && sig.tp_count == 0 && self.poly_tp_offset > 0 {
            return sig.ret;
        }
        self.instantiate_sig_ret(sig, &arg_tys)
    }
}
