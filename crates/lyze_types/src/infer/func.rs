use lyze_hir::{BindingKind, FunctionData, JsDocInfo};

use crate::summary::compile_fn_summary;
use crate::ty::{ArityMode, FnCallKind, FnSig, ParamTy, Ty, TypeId, TypeStore};

use super::{FlowEnv, InferCtx, TypeDiagCode};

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
    ) -> TypeId {
        self.infer_function_inner(func, env, None, None, false, false, true, false)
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
        let mut params = Vec::new();
        let mut rest_param = None;

        let empty_templates: &[Box<str>] = &[];
        let fn_templates = jsdoc
            .map(|j| j.templates.as_slice())
            .unwrap_or(empty_templates);
        self.push_template_scope(fn_templates);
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

        let param_count = func.params.len().max(jsdoc.map_or(0, |j| j.params.len()));
        let mut param_doc_exprs: Vec<(Option<lyze_hir::BindingId>, Option<&lyze_hir::TypeExpr>)> =
            Vec::new();
        for i in 0..param_count {
            let (param_name, doc_param, binding, pattern, ast_rest, ast_default) =
                if let Some(p) = func.params.get(i) {
                    let pname = p
                        .binding
                        .map(|b| self.hir.bindings[b.0 as usize].name.clone())
                        .unwrap_or_else(|| "_".into());
                    let dp = jsdoc.and_then(|j| {
                        j.params
                            .iter()
                            .find(|dp| dp.name == pname)
                            .or_else(|| j.params.get(i))
                    });
                    (
                        pname,
                        dp,
                        p.binding,
                        p.pattern.as_ref(),
                        p.is_rest,
                        p.default,
                    )
                } else {
                    let Some(dp) = jsdoc.and_then(|j| j.params.get(i)) else {
                        continue;
                    };
                    if dp.name.contains('.') {
                        continue;
                    }
                    (dp.name.clone(), Some(dp), None, None, false, None)
                };
            let doc_ty = doc_param
                .and_then(|dp| dp.ty.as_ref())
                .map(|expr| self.eval_type(expr));

            let ctx_ty = doc_ty
                .or_else(|| contextual_sig.and_then(|s| s.params.get(i).map(|cp| cp.ty)))
                .or_else(|| contextual_sig.and_then(|s| s.rest_param));
            let base_ty = ctx_ty.unwrap_or_else(|| self.unannotated_param_ty());
            let is_rest = ast_rest || doc_param.is_some_and(|dp| dp.is_rest);
            let is_optional = ast_default.is_some() || doc_param.is_some_and(|dp| dp.optional);
            let param_ty = if let Some(def_expr) = ast_default {
                let def_ty = self.infer_expr(def_expr, &mut fn_env, None);
                let base_eff = if !self.store.is_nullable(def_ty) {
                    let stripped = self.store.remove_undefined(base_ty);
                    if matches!(self.store.get(stripped), Ty::Never) {
                        base_ty
                    } else {
                        stripped
                    }
                } else {
                    base_ty
                };
                if matches!(self.store.get(base_eff), Ty::Unknown | Ty::Dynamic(_)) {
                    if matches!(self.store.get(def_ty), Ty::Null | Ty::Undefined) {
                        base_eff
                    } else if matches!(self.store.get(def_ty), Ty::Array(e) if *e == TypeStore::NEVER)
                    {
                        self.store.array(TypeStore::DYNAMIC_UNRESOLVED)
                    } else {
                        self.store.widen_union_literals(def_ty)
                    }
                } else {
                    let widened = self.store.widen_union_literals(def_ty);
                    self.store.union([base_eff, widened])
                }
            } else if is_optional && !is_rest {
                self.store.union([base_ty, TypeStore::UNDEFINED])
            } else {
                base_ty
            };

            if let Some(b) = binding {
                let bound_ty = if is_rest {
                    self.store.array(param_ty)
                } else {
                    param_ty
                };
                self.define_binding_both(&mut fn_env, b, bound_ty);
            } else if let Some(pat) = pattern {
                let bound_ty = if is_rest {
                    self.store.array(param_ty)
                } else {
                    param_ty
                };
                self.bind_pattern(pat, bound_ty, &mut fn_env);
            }

            if is_rest {
                rest_param = Some(param_ty);
            } else {
                params.push(ParamTy {
                    name: param_name,
                    ty: param_ty,
                    optional: is_optional,
                });
                param_doc_exprs.push((binding, doc_param.and_then(|dp| dp.ty.as_ref())));
            }
        }
        if !func.is_arrow
            && rest_param.is_none()
            && super::func_summary::fn_uses_arguments(self.hir, func)
        {
            rest_param = Some(self.unannotated_param_ty());
        }
        if !self.options.strict && jsdoc.is_some() {
            for i in (0..params.len()).rev() {
                if params[i].optional {
                    continue;
                }
                let (binding, doc_expr) = param_doc_exprs[i];
                let nullable_doc = doc_expr.is_some_and(super::func_params::is_optional_jsdoc_type);
                let unused = binding
                    .is_some_and(|b| super::func_params::param_is_unused_in_fn(self.hir, func, b));
                let undef_guarded = binding.is_some_and(|b| {
                    super::func_params::param_undef_guarded_in_fn(self.hir, func, b)
                });
                let cond_used = binding.is_some_and(|b| {
                    super::func_params::param_is_conditionally_used_in_body(self.hir, &func.body, b)
                });
                if nullable_doc || unused || undef_guarded || cond_used {
                    params[i].optional = true;
                } else {
                    break;
                }
            }
        }

        let (outer_expected_ret, type_predicate) =
            if let Some(ret_expr) = jsdoc.and_then(|j| j.returns.as_ref()) {
                if let lyze_hir::TypeExpr::TypePredicate { param, ty, asserts } = ret_expr {
                    let pidx = params.iter().position(|p| p.name == *param).or_else(|| {
                        jsdoc.and_then(|j| j.params.iter().position(|p| p.name == *param))
                    });
                    let pred_ty = ty.as_deref().map(|t| self.eval_type(t));
                    let pred = pidx.map(|i| (i as u8, pred_ty, *asserts));
                    let ret_ty = if *asserts {
                        TypeStore::VOID
                    } else {
                        TypeStore::BOOLEAN
                    };
                    (Some(ret_ty), pred)
                } else {
                    (Some(self.eval_type(ret_expr)), None)
                }
            } else {
                (None, None)
            };
        let body_expected_ret = if func.is_async {
            outer_expected_ret.map(|exp| self.store.awaited(exp))
        } else {
            outer_expected_ret
        };

        if self.options.interface_only {
            let (throws, rejects) = if func.is_async {
                (Vec::new(), self.dedup_types_by_name(jsdoc_throws))
            } else {
                (self.dedup_types_by_name(jsdoc_throws), Vec::new())
            };
            let raw_ret = body_expected_ret.unwrap_or_else(|| self.placeholder_ty());
            let ret = if func.is_async {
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
                    can_return: crate::summary::GuardId::TRUE,
                    throws: Vec::new(),
                    post_guard: crate::summary::GuardId::TRUE,
                    pred_corr: None,
                    params: Vec::new(),
                    inferred_params: Vec::new(),
                    param_field_deltas: Vec::new(),
                    this_field_deltas,
                    is_async: func.is_async,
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
                rejects,
                summary,
                arity,
                call_kind,
                this_ty: None,
                returns_this,
                type_predicate,
            });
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
        self.return_stack.push(Vec::new());
        self.return_expected_stack.push(body_expected_ret);
        self.throws_stack.push((Vec::new(), false));
        self.lifecycle_frames
            .push(super::lifecycle::LifecycleFrame::default());
        self.in_fn_depth += 1;
        let prev_branch_depth = self.branch_depth;
        self.branch_depth = 0;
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
                rejects: Vec::new(),
                summary: None,
                arity: ArityMode::PlainJs,
                call_kind: FnCallKind::Function,
                this_ty: None,
                returns_this: false,
                type_predicate: None,
            };
            let seed_fn_ty = self.store.function(seed_sig);
            self.define_binding_both(&mut fn_env, fn_b, seed_fn_ty);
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
            if let Some(exp) = body_expected_ret
                && !self.store.is_assignable(ty, exp)
            {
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
        self.branch_depth = prev_branch_depth;
        self.in_fn_depth -= 1;
        let (collected_throws, _) = self.throws_stack.pop().unwrap_or_default();
        if pushed_declared_throws {
            self.declared_throws_stack.pop();
        }
        self.return_expected_stack.pop();
        let returns = self.return_stack.pop().unwrap_or_default();
        self.in_try_catch_depth = prev_try_depth;
        self.in_async_fn = prev_async;
        self.in_entrypoint_callback = prev_entrypoint;

        let compiled = compile_fn_summary(
            self.hir,
            &self.store,
            &self.expr_types,
            &self.fn_summaries,
            &fn_name,
            func,
            &jsdoc_throws,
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
        let summary_box = Some(std::sync::Arc::new(summary));
        if let Some(b) = func.name {
            self.fn_summaries.insert(b, summary_box.clone());
        }

        if !self.options.strict && jsdoc.is_some() {
            for i in (0..params.len()).rev() {
                if params[i].optional {
                    continue;
                }
                let (binding, _) = param_doc_exprs[i];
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
        let ret = if func.is_async {
            let inner = self.store.awaited(raw_ret);
            self.store.promise(inner)
        } else {
            raw_ret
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
        self.pop_template_scope(fn_templates);
        self.store.function(FnSig {
            params,
            rest_param,
            ret,
            throws,
            rejects,
            summary: summary_box,
            arity,
            call_kind,
            this_ty,
            returns_this,
            type_predicate,
        })
    }

    fn fn_calls_self(&self, func: &FunctionData, fn_b: lyze_hir::BindingId) -> bool {
        let d = super::lifecycle::deps::collect_fn_deps(self.hir, func);
        d.calls.contains(&fn_b)
    }

    fn syntactic_recursive_return_ty(&mut self, stmts: &[lyze_hir::StmtId]) -> Option<TypeId> {
        let mut shapes = Vec::new();
        self.collect_syntactic_return_shapes(stmts, &mut shapes);
        if shapes.is_empty() {
            None
        } else {
            Some(self.store.union(shapes))
        }
    }

    fn collect_syntactic_return_shapes(
        &mut self,
        stmts: &[lyze_hir::StmtId],
        out: &mut Vec<TypeId>,
    ) {
        for &sid in stmts {
            match self.hir.stmts[sid.0 as usize].clone() {
                lyze_hir::Stmt::Return(Some(eid)) => {
                    if let lyze_hir::Expr::Object(props) = self.hir.exprs[eid.0 as usize].clone() {
                        let mut out_props = Vec::new();
                        for p in props {
                            if let lyze_hir::ObjectProp::Prop { key, value } = p {
                                let pty = self.syntactic_expr_seed(value);
                                out_props.push(crate::ty::PropTy {
                                    name: key,
                                    ty: pty,
                                    optional: false,
                                    readonly: false,
                                    visibility: crate::ty::PropVisibility::Public,
                                });
                            }
                        }
                        if !out_props.is_empty() {
                            let shape = if self.options.strict {
                                self.store.object_full(out_props, None, None)
                            } else {
                                self.store.open_object(out_props, None, None)
                            };
                            out.push(shape);
                        }
                    }
                }
                lyze_hir::Stmt::Block(inner) => self.collect_syntactic_return_shapes(&inner, out),
                lyze_hir::Stmt::If {
                    consequent,
                    alternate,
                    ..
                } => {
                    self.collect_syntactic_return_shapes(&[consequent], out);
                    if let Some(alt) = alternate {
                        self.collect_syntactic_return_shapes(&[alt], out);
                    }
                }
                lyze_hir::Stmt::While { body, .. }
                | lyze_hir::Stmt::DoWhile { body, .. }
                | lyze_hir::Stmt::For { body, .. }
                | lyze_hir::Stmt::ForIn { body, .. }
                | lyze_hir::Stmt::ForOf { body, .. }
                | lyze_hir::Stmt::Labeled { body, .. } => {
                    self.collect_syntactic_return_shapes(&[body], out);
                }
                lyze_hir::Stmt::Switch { cases, .. } => {
                    for c in cases {
                        self.collect_syntactic_return_shapes(&c.stmts, out);
                    }
                }
                lyze_hir::Stmt::Try {
                    block,
                    catch_body,
                    finally_body,
                    ..
                } => {
                    self.collect_syntactic_return_shapes(&block, out);
                    if let Some(cb) = catch_body {
                        self.collect_syntactic_return_shapes(&cb, out);
                    }
                    if let Some(fb) = finally_body {
                        self.collect_syntactic_return_shapes(&fb, out);
                    }
                }
                _ => {}
            }
        }
    }

    fn syntactic_expr_seed(&mut self, eid: lyze_hir::ExprId) -> TypeId {
        match &self.hir.exprs[eid.0 as usize] {
            lyze_hir::Expr::Number(_) => TypeStore::NUMBER,
            lyze_hir::Expr::Str(_) => TypeStore::STRING,
            lyze_hir::Expr::Bool(_) => TypeStore::BOOLEAN,
            lyze_hir::Expr::Null => TypeStore::NULL,
            lyze_hir::Expr::Undefined => TypeStore::UNDEFINED,
            lyze_hir::Expr::Array(_) => self.store.array(TypeStore::DYNAMIC_UNRESOLVED),
            lyze_hir::Expr::Binary {
                op:
                    lyze_hir::BinaryOp::Sub
                    | lyze_hir::BinaryOp::Mul
                    | lyze_hir::BinaryOp::Div
                    | lyze_hir::BinaryOp::Mod
                    | lyze_hir::BinaryOp::Pow
                    | lyze_hir::BinaryOp::BitAnd
                    | lyze_hir::BinaryOp::BitOr
                    | lyze_hir::BinaryOp::BitXor
                    | lyze_hir::BinaryOp::Shl
                    | lyze_hir::BinaryOp::Shr
                    | lyze_hir::BinaryOp::Ushr,
                ..
            } => TypeStore::NUMBER,
            _ => TypeStore::DYNAMIC_UNRESOLVED,
        }
    }
}
