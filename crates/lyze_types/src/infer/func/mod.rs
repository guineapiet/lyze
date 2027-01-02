use lyze_hir::{BindingKind, FunctionData, JsDocInfo};

use crate::ty::{ArityMode, FnCallKind, FnSig, Ty, TypeId, TypeStore};

use super::{FlowEnv, InferCtx, TypeDiagCode};

mod body_hydrate;
mod param_array_demands;
mod param_chain_demands;
mod param_demands;
mod param_early_return;
mod param_loop_demands;
mod param_row_demands;
mod params;
mod poly_generalize;
mod poly_hof;
mod poly_tp_remap;
mod seed;

pub(crate) use param_chain_demands::ChainDemandFrame;
pub(crate) use param_demands::ParamDemandFrame;

impl<'a> InferCtx<'a> {
    pub(super) fn closure_env(&mut self, env: &FlowEnv) -> FlowEnv {
        let mut captured = env.clone();
        for (i, binding) in self.hir.bindings.iter().enumerate() {
            let b_id = lyze_hir::BindingId(i as u32);
            let is_immutable =
                binding.kind == BindingKind::Const || !self.reassigned_bindings.contains(&b_id);
            if let Some(&base_ty) = self.base_binding_types.get(i)
                && base_ty != TypeStore::UNKNOWN
            {
                let cur_ty = env.bindings[i];
                let should_refresh = if !is_immutable {
                    let keep_setup_promoted = self.setup_call_depth > 0
                        && self.is_uninit_placeholder(b_id)
                        && cur_ty != TypeStore::UNKNOWN
                        && !self.store.is_nullable(cur_ty);
                    !keep_setup_promoted
                } else {
                    matches!(self.store.get(base_ty), Ty::Object(_) | Ty::Array(_))
                        && base_ty != cur_ty
                };
                if should_refresh {
                    captured.bindings[i] = base_ty;
                }
            }
            if !is_immutable
                && matches!(self.store.get(captured.bindings[i]), Ty::Null)
                && self.hir.bindings[i].scope != lyze_hir::ScopeId(0)
            {
                let cur = captured.bindings[i];
                captured.bindings[i] = self.store.union([cur, TypeStore::DYNAMIC_UNRESOLVED]);
            }
        }
        captured.path_upper_bounds.clear();
        captured.path_narrowings.retain(|p, _| match p.root {
            super::flow::AccessRoot::Binding(b) => {
                self.hir
                    .bindings
                    .get(b.0 as usize)
                    .is_some_and(|info| info.kind == BindingKind::Const)
                    || !self.reassigned_bindings.contains(&b)
            }
            super::flow::AccessRoot::This | super::flow::AccessRoot::Global(_) => false,
        });
        captured.super_initialized = None;
        captured.terminated = false;
        captured
    }

    pub(super) fn sync_closure_env(&self, env: &FlowEnv) -> FlowEnv {
        let mut captured = env.clone();
        captured.super_initialized = None;
        captured.terminated = false;
        captured
    }

    pub(super) fn infer_sync_callback(
        &mut self,
        func: &FunctionData,
        env: &FlowEnv,
        contextual_sig: Option<&FnSig>,
    ) -> TypeId {
        self.infer_function_inner(func, env, contextual_sig, None, true, false, false, false)
    }

    pub(super) fn infer_deferred_callback(
        &mut self,
        expr_id: lyze_hir::ExprId,
        func: &FunctionData,
        env: &FlowEnv,
        contextual_sig: Option<&FnSig>,
        is_entrypoint: bool,
    ) -> TypeId {
        let jsdoc = self.expr_jsdoc.get(&expr_id).copied();
        let (ty, sig) = self.build_callback_header(func, contextual_sig, jsdoc);
        if !self.suppress_diagnostics {
            self.queue_deferred_closure(expr_id, func, env, contextual_sig, &sig, is_entrypoint);
        }
        ty
    }

    pub(super) fn infer_entrypoint_function(
        &mut self,
        func: &FunctionData,
        env: &FlowEnv,
        contextual_sig: Option<&FnSig>,
    ) -> TypeId {
        self.infer_function_inner(func, env, contextual_sig, None, false, false, true, false)
    }

    pub(super) fn infer_function(
        &mut self,
        func: &FunctionData,
        env: &FlowEnv,
        contextual_sig: Option<&FnSig>,
        jsdoc: Option<&JsDocInfo>,
    ) -> TypeId {
        self.infer_function_inner(func, env, contextual_sig, jsdoc, false, false, false, false)
    }

    pub(super) fn infer_method(
        &mut self,
        func: &FunctionData,
        env: &FlowEnv,
        jsdoc: Option<&JsDocInfo>,
    ) -> TypeId {
        self.infer_function_inner(func, env, None, jsdoc, false, false, false, true)
    }

    pub(super) fn infer_method_with_ctx(
        &mut self,
        func: &FunctionData,
        env: &FlowEnv,
        contextual_sig: Option<&FnSig>,
        jsdoc: Option<&JsDocInfo>,
    ) -> TypeId {
        self.infer_function_inner(func, env, contextual_sig, jsdoc, false, false, false, true)
    }

    #[allow(clippy::too_many_arguments)]
    fn infer_function_inner(
        &mut self,
        func: &FunctionData,
        env: &FlowEnv,
        contextual_sig: Option<&FnSig>,
        jsdoc: Option<&JsDocInfo>,
        is_sync: bool,
        skip_temporal_drain: bool,
        is_entrypoint: bool,
        is_method: bool,
    ) -> TypeId {
        let fn_name = func
            .name
            .map(|b| self.hir.bindings[b.0 as usize].name.clone())
            .unwrap_or_default();
        let mut fn_env = if is_sync {
            self.sync_closure_env(env)
        } else {
            self.closure_env(env)
        };

        let empty_templates: &[Box<str>] = &[];
        let outer_base_tp: usize = self.template_bounds_stack.iter().map(Vec::len).sum();
        let fn_templates = jsdoc
            .map(|j| j.templates.as_slice())
            .unwrap_or(empty_templates);
        let fn_template_defs = jsdoc.map(|j| j.template_defs.as_slice()).unwrap_or(&[]);
        self.push_template_scope_with_defs(fn_templates, fn_template_defs);
        let (decl_tp_base, decl_tp_count) = if !fn_templates.is_empty() && outer_base_tp < 255 {
            (outer_base_tp as u8, fn_templates.len().min(64) as u8)
        } else {
            (0, 0)
        };
        let pushed_jsdoc_this = if let Some(this_expr) = jsdoc.and_then(|j| j.this_ty.as_ref()) {
            let this_ty = self.eval_type(this_expr);
            self.this_stack.push(this_ty);
            true
        } else {
            false
        };
        let jsdoc_throws: Vec<TypeId> = jsdoc
            .map(|j| j.throws.iter().map(|e| self.eval_type(e)).collect())
            .unwrap_or_default();

        let params::BuiltFnParams {
            mut params,
            mut rest_param,
            param_doc_exprs,
            body_expected_ret,
            type_predicate,
        } = self.build_fn_params_and_ret(func, &mut fn_env, contextual_sig, jsdoc);

        if self.options.interface_only {
            let (throws, rejects) = if func.is_async {
                (Vec::new(), self.dedup_types_by_name(jsdoc_throws))
            } else {
                (self.dedup_types_by_name(jsdoc_throws), Vec::new())
            };
            let raw_ret = body_expected_ret.unwrap_or_else(|| self.placeholder_ty());
            let ret = if func.is_async && !func.is_generator {
                let inner = self.store.awaited(raw_ret);
                self.store.promise(inner)
            } else {
                raw_ret
            };
            let is_abstract_stub = jsdoc.is_some_and(|j| j.is_abstract)
                && func.body.is_empty()
                && func.expr_body.is_none();
            let arity = if !is_abstract_stub && super::func_params::has_typed_jsdoc_params(jsdoc) {
                ArityMode::Declared
            } else {
                ArityMode::PlainJs
            };
            let call_kind =
                if func.is_arrow || func.is_async || (is_method && func.is_concise_method) {
                    FnCallKind::NonConstructible
                } else {
                    FnCallKind::Function
                };
            let this_field_deltas = self.extract_interface_this_field_deltas(func, &fn_env);
            let summary = if this_field_deltas.is_empty() {
                None
            } else {
                Some(std::sync::Arc::new(crate::summary::ExportedFnSummary {
                    nodes: Vec::new(),
                    bdd: crate::summary::BddArena {
                        atoms: Vec::new(),
                        nodes: Vec::new(),
                    },
                    returns: Vec::new(),
                    effects: Vec::new(),
                    can_return: crate::summary::GuardId::TRUE,
                    throws: Vec::new(),
                    post_guard: crate::summary::GuardId::TRUE,
                    pred_corr: None,
                    params: Vec::new(),
                    inferred_params: Vec::new(),
                    param_field_deltas: Vec::new(),
                    param_elem_writes: Vec::new(),
                    this_field_deltas,
                    is_async: func.is_async,
                    has_opaque_return: true,
                }))
            };
            let returns_this = is_method
                && !func.is_arrow
                && super::func_summary::fn_returns_this_with_lookup(
                    self.hir,
                    func,
                    &self.store,
                    self.current_class_nominal.last().copied(),
                );
            if pushed_jsdoc_this {
                self.this_stack.pop();
            }
            self.pop_template_scope(fn_templates);
            return self.store.function(FnSig {
                params,
                rest_param,
                ret,
                throws,
                ambient_throws: Vec::new(),
                rejects,
                summary,
                arity,
                call_kind,
                this_ty: None,
                returns_this,
                type_predicate,
                tp_base: decl_tp_base,
                tp_count: decl_tp_count,
            });
        }

        let expected_yield = if func.is_generator {
            jsdoc
                .and_then(|j| j.returns.as_ref())
                .and_then(|ret_expr| match ret_expr {
                    lyze_hir::TypeExpr::Named { name, args }
                        if matches!(
                            name.as_ref(),
                            "Generator"
                                | "AsyncGenerator"
                                | "Iterable"
                                | "IterableIterator"
                                | "AsyncIterable"
                                | "AsyncIterableIterator"
                        ) =>
                    {
                        args.first().map(|t| self.eval_type(t))
                    }
                    _ => None,
                })
        } else {
            None
        };
        let prev_generator = self.in_generator_fn;
        self.in_generator_fn = func.is_generator;
        if func.is_generator {
            self.yield_expected_stack.push(expected_yield);
            self.yielded_stack.push(Vec::new());
        }
        let prev_entrypoint = self.in_entrypoint_callback;
        self.in_entrypoint_callback = is_entrypoint;
        let prev_async = self.in_async_fn;
        self.in_async_fn = func.is_async;
        let prev_try_depth = self.in_try_catch_depth;
        if !is_sync {
            self.in_try_catch_depth = 0;
        }
        let pushed_declared_throws = !jsdoc_throws.is_empty();
        if pushed_declared_throws {
            self.declared_throws_stack.push(jsdoc_throws.clone());
        }
        let parent_unconditional = self.is_unconditional_entry_flow();
        self.return_stack.push(Vec::new());
        self.return_expected_stack.push(body_expected_ret);
        self.throws_stack.push((Vec::new(), false));
        self.lifecycle_frames
            .push(super::lifecycle::LifecycleFrame::default());
        self.in_fn_depth += 1;
        let prev_branch_depth = self.branch_depth;
        self.branch_depth = 0;
        let prev_cond_eval_depth = self.cond_eval_depth;
        self.cond_eval_depth = 0;
        let prev_probe_eval_depth = self.probe_eval_depth;
        self.probe_eval_depth = 0;
        self.push_param_demand_frame(func, &params, rest_param, &mut fn_env, parent_unconditional);
        if let Some(fn_b) = func.name
            && body_expected_ret.is_none()
            && !func.body.is_empty()
            && self.fn_calls_self(func, fn_b)
            && let Some(seed_ret) = self.syntactic_recursive_return_ty(&func.body)
        {
            let seed_sig = FnSig {
                params: params.clone(),
                rest_param,
                ret: seed_ret,
                throws: Vec::new(),
                ambient_throws: Vec::new(),
                rejects: Vec::new(),
                summary: None,
                arity: ArityMode::PlainJs,
                call_kind: FnCallKind::Function,
                this_ty: None,
                returns_this: false,
                type_predicate: None,
                tp_base: 0,
                tp_count: 0,
            };
            let seed_fn_ty = self.store.function(seed_sig);
            self.define_binding_both(&mut fn_env, fn_b, seed_fn_ty);
        }
        if let Some(exp_ret) = body_expected_ret
            && matches!(self.store.get(exp_ret), Ty::Array(_))
            && !func.body.is_empty()
        {
            for &sid in &func.body {
                if let lyze_hir::Stmt::Return(Some(ret_e)) = self.hir.stmts[sid.0 as usize]
                    && let lyze_hir::Expr::Ident { ref_id } = self.hir.exprs[ret_e.0 as usize]
                    && let Some(rb) = self.hir.references[ref_id.0 as usize].resolved
                    && !self
                        .jsdoc_map
                        .get(&rb)
                        .is_some_and(|j| j.type_ann.is_some())
                {
                    let is_empty_arr = func.body.iter().any(|&dsid| {
                        let lyze_hir::Stmt::VarDecl { declarators, .. } =
                            &self.hir.stmts[dsid.0 as usize]
                        else {
                            return false;
                        };
                        declarators.iter().any(|d| {
                            matches!(d.pattern, lyze_hir::Pattern::Ident(db) if db == rb)
                                && d.init.is_some_and(|ie| {
                                    matches!(&self.hir.exprs[ie.0 as usize], lyze_hir::Expr::Array(items) if items.is_empty())
                                })
                        })
                    });
                    if is_empty_arr {
                        self.annotated_var_types.insert(rb, exp_ret);
                    }
                }
            }
        }
        let my_poly_base = (outer_base_tp + self.poly_tp_offset as usize).min(200) as u8;
        let prev_poly_offset = self.poly_tp_offset;
        let mut reserved_prov: Vec<(lyze_hir::BindingId, usize, u8)> = Vec::new();
        if !fn_templates.is_empty() {
            self.poly_tp_offset = self
                .poly_tp_offset
                .saturating_add(fn_templates.len().min(64) as u8);
        }
        if !self.options.strict
            && body_expected_ret.is_none()
            && fn_templates.is_empty()
            && !func.is_generator
            && func.params.len() <= 16
        {
            let mut next_prov = my_poly_base;
            for (i, p) in func.params.iter().enumerate() {
                if !p.is_rest
                    && i < params.len()
                    && params[i].ty == TypeStore::DYNAMIC_PARAM
                    && let Some(b) = p.binding
                    && next_prov < 200
                {
                    reserved_prov.push((b, i, next_prov));
                    self.provisional_outer_param_tps.insert(b, next_prov);
                    next_prov += 1;
                }
            }
            self.poly_tp_offset = self
                .poly_tp_offset
                .saturating_add(reserved_prov.len() as u8);
        }
        if let Some(expr_body) = func.expr_body {
            let raw_ty = if body_expected_ret.is_none() {
                self.infer_return_expr_with_tuple(expr_body, &mut fn_env, None)
            } else {
                self.infer_expr(expr_body, &mut fn_env, body_expected_ret)
            };
            let ty = if func.is_async {
                self.store.awaited(raw_ty)
            } else {
                raw_ty
            };
            if let Some(exp) = body_expected_ret {
                self.hydrate_structural_members(ty, exp);
                if !self.store.is_assignable(ty, exp) {
                    self.emit(
                        TypeDiagCode::TypeMismatch,
                        expr_body,
                        format!(
                            "Type `{}` is not assignable to return type `{}`",
                            self.store.display(ty),
                            self.store.display(exp)
                        ),
                        None,
                    );
                }
            }
            if let Some(frame) = self.return_stack.last_mut() {
                frame.push(ty);
            }
            if func.is_async {
                let expr_rejects = self.lookup_expr_rejects(expr_body);
                if !expr_rejects.is_empty()
                    && let Some((frame, _)) = self.throws_stack.last_mut()
                {
                    frame.extend(expr_rejects);
                }
            }
        } else {
            self.infer_stmt_list(&func.body, &mut fn_env);
        }
        if skip_temporal_drain {
            let _ = self.lifecycle_frames.pop();
        } else {
            self.drain_lifecycle_frame(Some(&mut fn_env));
        }
        self.probe_eval_depth = prev_probe_eval_depth;
        self.cond_eval_depth = prev_cond_eval_depth;
        self.branch_depth = prev_branch_depth;
        self.in_fn_depth -= 1;
        let (collected_throws, _) = self.throws_stack.pop().unwrap_or_default();
        if pushed_declared_throws {
            self.declared_throws_stack.pop();
        }
        self.return_expected_stack.pop();
        let returns = self.return_stack.pop().unwrap_or_default();
        let yielded = if func.is_generator {
            self.yield_expected_stack.pop();
            self.yielded_stack.pop().unwrap_or_default()
        } else {
            Vec::new()
        };
        self.in_generator_fn = prev_generator;
        self.in_try_catch_depth = prev_try_depth;
        self.in_async_fn = prev_async;
        self.in_entrypoint_callback = prev_entrypoint;

        self.poly_tp_offset = prev_poly_offset;
        for &(b, _, _) in &reserved_prov {
            self.provisional_outer_param_tps.remove(&b);
        }
        let active_outer_prov_tps: rustc_hash::FxHashMap<lyze_hir::BindingId, u8> = self
            .provisional_outer_param_tps
            .iter()
            .filter_map(|(&b, &tp)| {
                let ok = self.param_demand_stack.iter().rev().any(|frame| {
                    frame.entries.iter().any(|e| {
                        e.binding == b && !e.has_unguarded_dynamic_use && e.demanded_ty.is_none()
                    })
                });
                if ok { Some((b, tp)) } else { None }
            })
            .collect();
        let compiled = crate::summary::compile_fn_summary_with_outer_tps(
            self.hir,
            &self.store,
            &self.expr_types,
            &self.fn_summaries,
            &self.external_fn_summaries,
            &self.throw_messages,
            &fn_name,
            func,
            &jsdoc_throws,
            &active_outer_prov_tps,
        );
        for (k, v) in compiled.throw_messages {
            self.throw_messages.insert(k, v);
        }
        let mut all_throws: Vec<TypeId> = jsdoc_throws;
        for name in &compiled.declared_throws {
            if let Some(nom) = self.store.stdlib_nominal_by_name(name)
                && let Some(inst) = self.store.nominal_instance_ty(nom)
                && !all_throws.contains(&inst)
            {
                all_throws.push(inst);
            }
        }
        all_throws.extend(collected_throws);
        let (throws, rejects) = if func.is_async {
            (Vec::new(), self.dedup_types_by_name(all_throws))
        } else {
            (self.dedup_types_by_name(all_throws), Vec::new())
        };
        let mut summary = compiled.summary;
        self.enrich_this_field_deltas(&func.body, Some(&fn_env), &mut summary.this_field_deltas);
        if self.wants_proof_cert() {
            let ret_ty = if returns.is_empty() {
                TypeStore::VOID
            } else {
                self.store.union(returns.clone())
            };
            let has_loop_body = super::proof_cert::stmts_contain_loop(self.hir, &func.body);
            self.record_summary_certificate(
                &fn_name,
                ret_ty,
                &summary,
                !returns.is_empty(),
                has_loop_body,
            );
        }
        let mut summary_box = Some(std::sync::Arc::new(summary));
        let chain_nodes_snapshot = self
            .chain_demand_stack
            .last()
            .map(|f| f.nodes.clone())
            .unwrap_or_default();
        let demand_entries =
            self.apply_param_demands_on_exit(&mut params, &mut rest_param, summary_box.as_deref());
        if let Some(b) = func.name {
            self.fn_summaries.insert(b, summary_box.clone());
        }

        if jsdoc.is_some() {
            for i in (0..params.len()).rev() {
                if params[i].optional {
                    continue;
                }
                let (binding, doc_expr) = &param_doc_exprs[i];
                if self.options.strict && doc_expr.is_some() {
                    break;
                }
                let forwarded_opt = binding.is_some_and(|b| {
                    super::func_params::param_only_forwarded_to_optional(
                        self.hir,
                        &self.store,
                        &self.expr_types,
                        func,
                        b,
                    )
                });
                if forwarded_opt {
                    params[i].optional = true;
                } else {
                    break;
                }
            }
        }

        let is_abstract_stub = jsdoc.is_some_and(|j| j.is_abstract)
            && func.body.is_empty()
            && func.expr_body.is_none();
        let raw_ret = if let Some(exp) = body_expected_ret {
            if let Ty::Object(exp_obj) = self.store.get(exp).clone()
                && returns.iter().any(
                    |&r| matches!(self.store.get(r), Ty::Callable(c) if !c.call_sigs.is_empty()),
                )
            {
                let mut call_sigs = Vec::new();
                for &r in &returns {
                    if let Ty::Callable(c) = self.store.get(r) {
                        for s in &c.call_sigs {
                            if !call_sigs.contains(s) {
                                call_sigs.push(s.clone());
                            }
                        }
                    }
                }
                self.store.callable(crate::ty::CallableTy {
                    call_sigs,
                    ctor_sigs: Vec::new(),
                    is_abstract_ctor: false,
                    static_props: exp_obj.properties,
                    prototype_ty: None,
                    nominal: exp_obj.nominal,
                    open: true,
                })
            } else if !self.options.strict
                && matches!(
                    self.store.get(exp),
                    Ty::Object(o) if o.open && o.nominal.is_none() && o.properties.is_empty() && o.string_index.is_none()
                )
                && !returns.is_empty()
                && returns.iter().all(|&r| {
                    matches!(self.store.get(r), Ty::Object(o) if o.nominal.is_some() || !o.properties.is_empty())
                })
            {
                self.store.union(returns)
            } else {
                exp
            }
        } else if returns.is_empty() {
            if is_abstract_stub {
                self.placeholder_ty()
            } else {
                TypeStore::VOID
            }
        } else {
            let concrete: Vec<TypeId> = returns
                .iter()
                .copied()
                .filter(|&r| r != TypeStore::UNKNOWN)
                .collect();
            let chosen = if concrete.is_empty() {
                returns
            } else {
                concrete
            };
            let widened: Vec<TypeId> = chosen
                .into_iter()
                .map(|r| match self.store.get(r) {
                    Ty::RefinedNumber(nd)
                        if !nd.is_bottom()
                            && !(nd.intervals.len() == 1
                                && matches!(
                                    nd.intervals[0].lo.val,
                                    crate::domain::BoundVal::NegInf
                                )
                                && matches!(
                                    nd.intervals[0].hi.val,
                                    crate::domain::BoundVal::PosInf
                                )
                                && !nd.is_int) =>
                    {
                        r
                    }
                    Ty::RefinedString(sd) if !sd.is_top() => r,
                    Ty::RefinedBigInt(_) => r,
                    _ => self.store.widen_union_literals(r),
                })
                .collect();
            self.store.union(widened)
        };
        let mut ret = if func.is_generator && body_expected_ret.is_none() {
            self.build_generator_return_ty(func.is_async, yielded)
        } else if func.is_generator
            && let Some(expected) = body_expected_ret
        {
            expected
        } else if func.is_async && !func.is_generator {
            let inner = self.store.awaited(raw_ret);
            self.store.promise(inner)
        } else {
            raw_ret
        };

        let (tp_base, tp_count) = if fn_templates.is_empty() {
            let res = self.generalize_polymorphic_fn_sig(
                func,
                &mut params,
                &mut rest_param,
                &mut ret,
                &mut summary_box,
                &demand_entries,
                body_expected_ret.is_some(),
                my_poly_base,
                &reserved_prov,
            );
            if let Some(b) = func.name {
                self.fn_summaries.insert(b, summary_box.clone());
            }
            res
        } else {
            (decl_tp_base, decl_tp_count)
        };

        let arity = if !is_abstract_stub && super::func_params::has_typed_jsdoc_params(jsdoc) {
            ArityMode::Declared
        } else {
            ArityMode::PlainJs
        };
        let call_kind = if func.is_arrow || func.is_async || (is_method && func.is_concise_method) {
            FnCallKind::NonConstructible
        } else {
            FnCallKind::Function
        };
        let this_ty = if is_method
            && !func.is_arrow
            && super::func_summary::fn_uses_this_or_super(self.hir, func)
        {
            self.this_stack.last().copied()
        } else {
            None
        };

        let returns_this = is_method
            && !func.is_arrow
            && super::func_summary::fn_returns_this_with_lookup(
                self.hir,
                func,
                &self.store,
                self.current_class_nominal.last().copied(),
            );

        if pushed_jsdoc_this {
            self.this_stack.pop();
        }
        self.hydrate_fn_body_after_generalize(func, &params, &chain_nodes_snapshot);
        if !self.suppress_diagnostics && !self.options.interface_only && !self.options.strict {
            let diag_expr = func
                .expr_body
                .or_else(|| {
                    func.body
                        .first()
                        .and_then(|&sid| match self.hir.stmts[sid.0 as usize] {
                            lyze_hir::Stmt::Return(Some(e)) | lyze_hir::Stmt::Expr(e) => Some(e),
                            _ => None,
                        })
                })
                .unwrap_or(lyze_hir::ExprId(0));
            let mut non_rest_idx = 0usize;
            for p in &func.params {
                if p.is_rest {
                    continue;
                }
                if let (Some(b), Some(pt)) = (p.binding, params.get(non_rest_idx))
                    && self.store.contains_dynamic_param(pt.ty)
                    && !self
                        .diagnostics
                        .iter()
                        .any(|d| d.code == TypeDiagCode::CannotInferType && d.binding == Some(b))
                {
                    let name = self.hir.bindings[b.0 as usize].name.clone();
                    self.emit_binding(
                        TypeDiagCode::CannotInferType,
                        b,
                        diag_expr,
                        format!("Could not infer a type for parameter `{name}`"),
                        Some(format!("Add a JSDoc `@param {{...}} {name}` annotation")),
                    );
                }
                non_rest_idx += 1;
            }
        }
        self.pop_template_scope(fn_templates);
        self.store.function(FnSig {
            params,
            rest_param,
            ret,
            throws,
            ambient_throws: Vec::new(),
            rejects,
            summary: if func.is_generator { None } else { summary_box },
            arity,
            call_kind,
            this_ty,
            returns_this,
            type_predicate,
            tp_base,
            tp_count,
        })
    }
}
