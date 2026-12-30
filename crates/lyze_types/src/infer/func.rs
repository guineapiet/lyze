use lyze_hir::{
    ArrayItem, BindingKind, Expr, ExprId, FunctionData, HirUnit, JsDocInfo, ObjectProp, Stmt,
    StmtId,
};

use crate::summary::compile_fn_summary;
use crate::ty::{ArityMode, FnCallKind, FnSig, ParamTy, Ty, TypeId, TypeStore};

use super::{FlowEnv, InferCtx, TypeDiagCode};

impl<'a> InferCtx<'a> {
    pub(super) fn closure_env(&self, env: &FlowEnv) -> FlowEnv {
        let mut captured = env.clone();
        for (i, binding) in self.hir.bindings.iter().enumerate() {
            let b_id = lyze_hir::BindingId(i as u32);
            let is_immutable =
                binding.kind == BindingKind::Const || !self.reassigned_bindings.contains(&b_id);
            if !is_immutable
                && let Some(&base_ty) = self.base_binding_types.get(i)
                && base_ty != TypeStore::UNKNOWN
            {
                let cur_ty = env.bindings[i];
                let keep_setup_promoted = self.setup_call_depth > 0
                    && self.is_uninit_placeholder(b_id)
                    && cur_ty != TypeStore::UNKNOWN
                    && !self.store.is_nullable(cur_ty);
                if !keep_setup_promoted {
                    captured.bindings[i] = base_ty;
                }
            }
        }
        captured.path_narrowings.retain(|p, _| match p.root {
            super::flow::AccessRoot::Binding(b) => self
                .hir
                .bindings
                .get(b.0 as usize)
                .is_some_and(|info| info.kind == BindingKind::Const),
            super::flow::AccessRoot::This => false,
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

        let param_count = func.params.len().max(jsdoc.map_or(0, |j| j.params.len()));
        let mut param_doc_exprs: Vec<(Option<lyze_hir::BindingId>, Option<&lyze_hir::TypeExpr>)> =
            Vec::new();
        for i in 0..param_count {
            let (param_name, doc_param, binding, ast_rest, ast_default) =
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
                    (pname, dp, p.binding, p.is_rest, p.default)
                } else {
                    let Some(dp) = jsdoc.and_then(|j| j.params.get(i)) else {
                        continue;
                    };
                    if dp.name.contains('.') {
                        continue;
                    }
                    (dp.name.clone(), Some(dp), None, false, None)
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
                if matches!(self.store.get(base_ty), Ty::Unknown | Ty::Dynamic(_)) {
                    if matches!(self.store.get(def_ty), Ty::Null | Ty::Undefined) {
                        base_ty
                    } else if matches!(self.store.get(def_ty), Ty::Array(e) if *e == TypeStore::NEVER)
                    {
                        self.store.array(TypeStore::DYNAMIC_UNRESOLVED)
                    } else {
                        self.store.widen_union_literals(def_ty)
                    }
                } else {
                    let widened = self.store.widen_union_literals(def_ty);
                    self.store.union([base_ty, widened])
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
        if !self.options.strict && jsdoc.is_some() {
            for i in (0..params.len()).rev() {
                if params[i].optional {
                    continue;
                }
                let (binding, doc_expr) = param_doc_exprs[i];
                let nullable_doc = doc_expr.is_some_and(super::func_params::is_optional_jsdoc_type);
                let undef_guarded = binding.is_some_and(|b| {
                    super::func_params::param_undef_guarded_in_body(self.hir, &func.body, b)
                });
                if nullable_doc || undef_guarded {
                    params[i].optional = true;
                } else {
                    break;
                }
            }
        }

        let outer_expected_ret = jsdoc
            .and_then(|j| j.returns.as_ref())
            .map(|expr| self.eval_type(expr));
        let body_expected_ret = if func.is_async {
            outer_expected_ret.map(|exp| self.store.awaited(exp))
        } else {
            outer_expected_ret
        };

        if self.options.interface_only {
            let jsdoc_throws: Vec<TypeId> = jsdoc
                .map(|j| j.throws.iter().map(|e| self.eval_type(e)).collect())
                .unwrap_or_default();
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
            let arity = if super::func_params::has_typed_jsdoc_params(jsdoc) {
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
            return self.store.function(FnSig {
                params,
                rest_param,
                ret,
                throws,
                rejects,
                summary: None,
                arity,
                call_kind,
                this_ty: None,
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
        self.return_stack.push(Vec::new());
        self.return_expected_stack.push(body_expected_ret);
        self.throws_stack.push((Vec::new(), false));
        self.lifecycle_frames
            .push(super::lifecycle::LifecycleFrame::default());
        self.in_fn_depth += 1;
        let prev_branch_depth = self.branch_depth;
        self.branch_depth = 0;
        if let Some(expr_body) = func.expr_body {
            let ty = self.infer_expr(expr_body, &mut fn_env, None);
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
        self.return_expected_stack.pop();
        let returns = self.return_stack.pop().unwrap_or_default();
        self.in_try_catch_depth = prev_try_depth;
        self.in_async_fn = prev_async;
        self.in_entrypoint_callback = prev_entrypoint;

        let jsdoc_throws: Vec<TypeId> = jsdoc
            .map(|j| j.throws.iter().map(|e| self.eval_type(e)).collect())
            .unwrap_or_default();
        let compiled = compile_fn_summary(
            self.hir,
            &self.store,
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
        self.enrich_this_field_deltas(&func.body, &mut summary.this_field_deltas);
        let summary_box = Some(Box::new(summary));
        if let Some(b) = func.name {
            self.fn_summaries.insert(b, summary_box.clone());
        }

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
            } else {
                exp
            }
        } else if returns.is_empty() {
            TypeStore::VOID
        } else {
            let widened: Vec<TypeId> = returns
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

        let arity = if super::func_params::has_typed_jsdoc_params(jsdoc) {
            ArityMode::Declared
        } else {
            ArityMode::PlainJs
        };
        let call_kind = if func.is_arrow || func.is_async || (is_method && func.is_concise_method) {
            FnCallKind::NonConstructible
        } else {
            FnCallKind::Function
        };
        let this_ty = if is_method && !func.is_arrow && fn_uses_this_or_super(self.hir, func) {
            self.this_stack.last().copied()
        } else {
            None
        };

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
        })
    }
}

fn fn_uses_this_or_super(hir: &HirUnit, func: &FunctionData) -> bool {
    if let Some(e) = func.expr_body
        && expr_uses_this_or_super(hir, e)
    {
        return true;
    }
    stmts_use_this_or_super(hir, &func.body)
}

fn stmts_use_this_or_super(hir: &HirUnit, stmts: &[StmtId]) -> bool {
    stmts.iter().any(|&sid| stmt_uses_this_or_super(hir, sid))
}

fn stmt_uses_this_or_super(hir: &HirUnit, sid: StmtId) -> bool {
    match &hir.stmts[sid.0 as usize] {
        Stmt::Expr(e) | Stmt::Throw(e) => expr_uses_this_or_super(hir, *e),
        Stmt::Return(Some(e)) => expr_uses_this_or_super(hir, *e),
        Stmt::VarDecl { declarators, .. } => declarators
            .iter()
            .any(|d| d.init.is_some_and(|e| expr_uses_this_or_super(hir, e))),
        Stmt::Block(ss) => stmts_use_this_or_super(hir, ss),
        Stmt::If {
            test,
            consequent,
            alternate,
        } => {
            expr_uses_this_or_super(hir, *test)
                || stmt_uses_this_or_super(hir, *consequent)
                || alternate.is_some_and(|a| stmt_uses_this_or_super(hir, a))
        }
        Stmt::While { test, body } | Stmt::DoWhile { test, body } => {
            expr_uses_this_or_super(hir, *test) || stmt_uses_this_or_super(hir, *body)
        }
        Stmt::For {
            init,
            test,
            update,
            body,
        } => {
            init.is_some_and(|i| stmt_uses_this_or_super(hir, i))
                || test.is_some_and(|t| expr_uses_this_or_super(hir, t))
                || update.is_some_and(|u| expr_uses_this_or_super(hir, u))
                || stmt_uses_this_or_super(hir, *body)
        }
        Stmt::ForIn { right, body, .. } | Stmt::ForOf { right, body, .. } => {
            expr_uses_this_or_super(hir, *right) || stmt_uses_this_or_super(hir, *body)
        }
        Stmt::Switch {
            discriminant,
            cases,
        } => {
            expr_uses_this_or_super(hir, *discriminant)
                || cases.iter().any(|c| {
                    c.test.is_some_and(|t| expr_uses_this_or_super(hir, t))
                        || stmts_use_this_or_super(hir, &c.stmts)
                })
        }
        Stmt::Try {
            block,
            catch_body,
            finally_body,
            ..
        } => {
            stmts_use_this_or_super(hir, block)
                || catch_body
                    .as_deref()
                    .is_some_and(|cb| stmts_use_this_or_super(hir, cb))
                || finally_body
                    .as_deref()
                    .is_some_and(|fb| stmts_use_this_or_super(hir, fb))
        }
        Stmt::ExportNamed { decl: Some(d), .. } | Stmt::ExportDefault { decl: Some(d), .. } => {
            stmt_uses_this_or_super(hir, *d)
        }
        Stmt::ExportDefault { expr: Some(e), .. } => expr_uses_this_or_super(hir, *e),
        _ => false,
    }
}

fn expr_uses_this_or_super(hir: &HirUnit, eid: ExprId) -> bool {
    match &hir.exprs[eid.0 as usize] {
        Expr::This | Expr::Super => true,
        Expr::Function(f) if f.is_arrow => fn_uses_this_or_super(hir, f),
        Expr::Function(_) | Expr::Class(_) => false,
        Expr::Member { object, .. } | Expr::Await(object) | Expr::Unary { arg: object, .. } => {
            expr_uses_this_or_super(hir, *object)
        }
        Expr::Index { object, index, .. } => {
            expr_uses_this_or_super(hir, *object) || expr_uses_this_or_super(hir, *index)
        }
        Expr::Call { callee, args, .. } | Expr::New { callee, args } => {
            expr_uses_this_or_super(hir, *callee)
                || args
                    .iter()
                    .any(|&a| expr_uses_this_or_super(hir, a.expr_id()))
        }
        Expr::Sequence(exprs) => exprs.iter().any(|&e| expr_uses_this_or_super(hir, e)),
        Expr::Binary { left, right, .. } | Expr::Logical { left, right, .. } => {
            expr_uses_this_or_super(hir, *left) || expr_uses_this_or_super(hir, *right)
        }
        Expr::Conditional {
            test,
            consequent,
            alternate,
        } => {
            expr_uses_this_or_super(hir, *test)
                || expr_uses_this_or_super(hir, *consequent)
                || expr_uses_this_or_super(hir, *alternate)
        }
        Expr::Assign { target, value, .. } => {
            let target_uses = match target {
                lyze_hir::AssignTarget::Member { object, .. } => {
                    expr_uses_this_or_super(hir, *object)
                }
                lyze_hir::AssignTarget::Index { object, index } => {
                    expr_uses_this_or_super(hir, *object) || expr_uses_this_or_super(hir, *index)
                }
                lyze_hir::AssignTarget::Binding { .. }
                | lyze_hir::AssignTarget::Pattern { .. }
                | lyze_hir::AssignTarget::Other => false,
            };
            target_uses || expr_uses_this_or_super(hir, *value)
        }
        Expr::Array(items) => items.iter().any(|it| match it {
            ArrayItem::Expr(e) | ArrayItem::Spread(e) => expr_uses_this_or_super(hir, *e),
        }),
        Expr::Object(props) => props.iter().any(|p| match p {
            ObjectProp::Prop { value, .. } | ObjectProp::Spread(value) => {
                expr_uses_this_or_super(hir, *value)
            }
            ObjectProp::Computed { key, value } => {
                expr_uses_this_or_super(hir, *key) || expr_uses_this_or_super(hir, *value)
            }
        }),
        Expr::Template { exprs, .. } => exprs.iter().any(|&e| expr_uses_this_or_super(hir, e)),
        _ => false,
    }
}

impl<'a> InferCtx<'a> {
    pub(super) fn enrich_this_field_deltas(
        &self,
        stmts: &[StmtId],
        deltas: &mut Vec<(Box<str>, crate::ty::ExportedTy)>,
    ) {
        for &stmt_id in stmts {
            if let Stmt::Expr(expr_id) = &self.hir.stmts[stmt_id.0 as usize]
                && let Expr::Assign {
                    target: lyze_hir::AssignTarget::Member { object, prop },
                    op: lyze_hir::AssignOp::Assign,
                    value,
                } = &self.hir.exprs[expr_id.0 as usize]
                && matches!(self.hir.exprs[object.0 as usize], Expr::This)
            {
                let rhs_ty = self
                    .expr_types
                    .get(value.0 as usize)
                    .copied()
                    .unwrap_or(TypeStore::UNKNOWN);
                if matches!(
                    self.store.get(rhs_ty),
                    Ty::Unknown | Ty::Any | Ty::Dynamic(_) | Ty::Never | Ty::Error | Ty::Void
                ) || self.store.is_nullable(rhs_ty)
                {
                    continue;
                }
                let exp_ty = crate::ty::export_ty(&self.store, rhs_ty);
                if matches!(
                    exp_ty,
                    crate::ty::ExportedTy::Unknown
                        | crate::ty::ExportedTy::Any
                        | crate::ty::ExportedTy::Null
                        | crate::ty::ExportedTy::Undefined
                        | crate::ty::ExportedTy::Never
                        | crate::ty::ExportedTy::Error
                ) {
                    continue;
                }
                if let Some(slot) = deltas.iter_mut().find(|(k, _)| k == prop) {
                    slot.1 = exp_ty;
                } else if deltas.len() < 8 {
                    deltas.push((prop.clone(), exp_ty));
                }
            }
        }
    }
}
