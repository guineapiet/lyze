use std::collections::BTreeMap;

use lyze_hir::{
    AssignTarget, BindingKind, ClassData, ClassMethodKind, Expr, FunctionData, JsDocInfo, Stmt,
};

use crate::summary::compile_fn_summary;
use crate::ty::{FnSig, ParamTy, PropTy, Ty, TypeId, TypeStore};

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
                captured.bindings[i] = base_ty;
            }
        }
        captured.member_narrowings.retain(|(b, _), _| {
            self.hir
                .bindings
                .get(b.0 as usize)
                .is_some_and(|info| info.kind == BindingKind::Const)
        });
        captured.terminated = false;
        captured
    }

    pub(super) fn sync_closure_env(&self, env: &FlowEnv) -> FlowEnv {
        let mut captured = env.clone();
        captured.terminated = false;
        captured
    }

    pub(super) fn infer_sync_callback(
        &mut self,
        func: &FunctionData,
        env: &FlowEnv,
        contextual_sig: Option<&FnSig>,
    ) -> TypeId {
        self.infer_function_inner(func, env, contextual_sig, None, true, false, false)
    }

    pub(super) fn infer_deferred_callback(
        &mut self,
        expr_id: lyze_hir::ExprId,
        func: &FunctionData,
        env: &FlowEnv,
        contextual_sig: Option<&FnSig>,
        is_entrypoint: bool,
    ) -> TypeId {
        let saved_suppress = self.suppress_diagnostics;
        self.suppress_diagnostics = true;
        let ty =
            self.infer_function_inner(func, env, contextual_sig, None, true, true, is_entrypoint);
        self.suppress_diagnostics = saved_suppress;
        if !saved_suppress && let Ty::Function(sig) = self.store.get(ty).clone() {
            self.queue_deferred_closure(expr_id, func, env, contextual_sig, &sig, is_entrypoint);
        }
        ty
    }

    pub(super) fn infer_entrypoint_function(
        &mut self,
        func: &FunctionData,
        env: &FlowEnv,
    ) -> TypeId {
        self.infer_function_inner(func, env, None, None, false, false, true)
    }

    pub(super) fn infer_function(
        &mut self,
        func: &FunctionData,
        env: &FlowEnv,
        contextual_sig: Option<&FnSig>,
        jsdoc: Option<&JsDocInfo>,
    ) -> TypeId {
        self.infer_function_inner(func, env, contextual_sig, jsdoc, false, false, false)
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

        for (i, p) in func.params.iter().enumerate() {
            let param_name = p
                .binding
                .map(|b| self.hir.bindings[b.0 as usize].name.clone())
                .unwrap_or_else(|| "_".into());
            let doc_param = jsdoc.and_then(|j| {
                j.params
                    .iter()
                    .find(|dp| dp.name == param_name)
                    .or_else(|| j.params.get(i))
            });
            let doc_ty = doc_param
                .and_then(|dp| dp.ty.as_ref())
                .map(|expr| self.eval_type(expr));

            let ctx_ty = doc_ty
                .or_else(|| contextual_sig.and_then(|s| s.params.get(i).map(|cp| cp.ty)))
                .or_else(|| contextual_sig.and_then(|s| s.rest_param));
            let base_ty = ctx_ty.unwrap_or_else(|| self.unannotated_param_ty());
            let is_rest = p.is_rest || doc_param.is_some_and(|dp| dp.is_rest);
            let is_optional = p.default.is_some() || doc_param.is_some_and(|dp| dp.optional);
            let param_ty = if let Some(def_expr) = p.default {
                let def_ty = self.infer_expr(def_expr, &mut fn_env, None);
                let widened = self.store.widen_union_literals(def_ty);
                if matches!(self.store.get(base_ty), Ty::Unknown | Ty::Dynamic(_)) {
                    widened
                } else {
                    self.store.union([base_ty, widened])
                }
            } else if is_optional && !is_rest {
                self.store.union([base_ty, TypeStore::UNDEFINED])
            } else {
                base_ty
            };

            if let Some(b) = p.binding {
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
        self.temporal_stack
            .push(super::temporal::TemporalFrame::default());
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
            let _ = self.temporal_stack.pop();
        } else {
            self.drain_temporal_frame();
        }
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
            if let Some(nom) = self.store.nominal_by_name(name)
                && let Some(inst) = self.store.nominal_instance_ty(nom)
                && !all_throws.contains(&inst)
            {
                all_throws.push(inst);
            }
        }
        let (throws, rejects) = if func.is_async {
            all_throws.extend(collected_throws);
            (Vec::new(), self.dedup_types_by_name(all_throws))
        } else {
            (all_throws, Vec::new())
        };
        let summary_box = Some(Box::new(compiled.summary));
        if let Some(b) = func.name {
            self.fn_summaries.insert(b, summary_box.clone());
        }

        let raw_ret = if let Some(exp) = body_expected_ret {
            exp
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

        self.store.intern(Ty::Function(FnSig {
            params,
            rest_param,
            ret,
            throws,
            rejects,
            summary: summary_box,
        }))
    }

    pub(super) fn infer_class(&mut self, class: &ClassData, env: &mut FlowEnv) -> TypeId {
        let name = class
            .name
            .map(|b| self.hir.bindings[b.0 as usize].name.clone())
            .unwrap_or_else(|| "AnonymousClass".into());

        let parent_nom = class.super_class.and_then(|sc_expr| {
            let sc_ty = self.infer_expr(sc_expr, env, None);
            if let Expr::Ident { ref_id } = self.hir.exprs[sc_expr.0 as usize]
                && let Some(b) = self.hir.references[ref_id.0 as usize].resolved
                && let Some(&inst) = self.class_instances.get(&b)
                && let Ty::Object(obj) = self.store.get(inst)
            {
                return obj.nominal;
            }
            if let Ty::Function(sig) = self.store.get(sc_ty)
                && let Ty::Object(obj) = self.store.get(sig.ret)
            {
                return obj.nominal;
            }
            None
        });

        let nom = if let Some(b) = class.name
            && let Some(&inst) = self.class_instances.get(&b)
            && let Ty::Object(obj) = self.store.get(inst)
            && let Some(existing) = obj.nominal
        {
            existing
        } else {
            self.store.new_nominal(name, parent_nom)
        };

        let mut instance_props: BTreeMap<Box<str>, TypeId> = BTreeMap::new();
        let mut static_props: BTreeMap<Box<str>, TypeId> = BTreeMap::new();

        if let Some(p_nom) = parent_nom
            && let Some(p_inst) = self.store.nominal_instance_ty(p_nom)
            && let Ty::Object(p_obj) = self.store.get(p_inst)
        {
            for p in &p_obj.properties {
                instance_props.insert(p.name.clone(), p.ty);
            }
        }

        let mut literal_init_fields: BTreeMap<Box<str>, TypeId> = BTreeMap::new();
        for field in &class.fields {
            let field_ty = if let Some(init) = field.init {
                let raw = self.infer_expr(init, env, None);
                if !field.is_static && field.name.starts_with('#') {
                    literal_init_fields.insert(field.name.clone(), raw);
                }
                if matches!(self.store.get(raw), Ty::Array(e) if *e == TypeStore::NEVER) {
                    self.store.array(TypeStore::DYNAMIC_UNRESOLVED)
                } else {
                    self.store.widen_union_literals(raw)
                }
            } else {
                TypeStore::UNDEFINED
            };
            if field.is_static {
                static_props.insert(field.name.clone(), field_ty);
            } else {
                instance_props.insert(field.name.clone(), field_ty);
            }
        }
        if let Some(b) = class.name
            && !literal_init_fields.is_empty()
        {
            self.class_init_fields.insert(b, literal_init_fields);
        }

        let seed_inst = self.store.build_open_object_from_map(
            instance_props
                .iter()
                .map(|(k, &v)| (k.clone(), (v, false)))
                .collect(),
            Some(nom),
        );
        self.store.set_nominal_instance_ty(nom, seed_inst);
        if let Some(b) = class.name {
            self.class_instances.insert(b, seed_inst);
        }

        let mut ctor_params = Vec::new();
        let mut ctor_rest = None;
        if let Some(ctor) = &class.constructor {
            self.this_stack.push(seed_inst);
            let mut ctor_env = self.closure_env(env);
            for p in &ctor.params {
                let pt = self.unannotated_param_ty();
                if let Some(b) = p.binding {
                    let bt = if p.is_rest { self.store.array(pt) } else { pt };
                    self.define_binding_both(&mut ctor_env, b, bt);
                }
                if p.is_rest {
                    ctor_rest = Some(pt);
                } else {
                    let pname = p
                        .binding
                        .map(|b| self.hir.bindings[b.0 as usize].name.clone())
                        .unwrap_or_else(|| "_".into());
                    ctor_params.push(ParamTy {
                        name: pname,
                        ty: pt,
                        optional: p.default.is_some(),
                    });
                }
            }
            for &sid in &ctor.body {
                if let Stmt::Expr(eid) = self.hir.stmts[sid.0 as usize]
                    && let Expr::Assign {
                        target: AssignTarget::Member { object, prop },
                        value,
                        ..
                    } = self.hir.exprs[eid.0 as usize].clone()
                    && matches!(self.hir.exprs[object.0 as usize], Expr::This)
                {
                    let val_ty = self.infer_expr(value, &mut ctor_env, None);
                    let widened =
                        if matches!(self.store.get(val_ty), Ty::Array(e) if *e == TypeStore::NEVER) {
                            self.store.array(TypeStore::DYNAMIC_UNRESOLVED)
                        } else {
                            self.store.widen_union_literals(val_ty)
                        };
                    instance_props
                        .entry(prop)
                        .and_modify(|existing| {
                            *existing = self.store.union([*existing, widened]);
                        })
                        .or_insert(widened);
                    let updated_inst = self.store.build_open_object_from_map(
                        instance_props
                            .iter()
                            .map(|(k, &v)| (k.clone(), (v, false)))
                            .collect(),
                        Some(nom),
                    );
                    if let Some(slot) = self.this_stack.last_mut() {
                        *slot = updated_inst;
                    }
                    self.store.set_nominal_instance_ty(nom, updated_inst);
                    continue;
                }
                self.infer_stmt(sid, &mut ctor_env);
            }
            self.this_stack.pop();
        }

        let current_inst = self.store.build_open_object_from_map(
            instance_props
                .iter()
                .map(|(k, &v)| (k.clone(), (v, false)))
                .collect(),
            Some(nom),
        );
        self.store.set_nominal_instance_ty(nom, current_inst);

        let mut method_env = env.clone();
        if let Some(b) = class.name {
            self.class_instances.insert(b, current_inst);
            let prelim_ctor_sig = FnSig::simple(ctor_params.clone(), ctor_rest, current_inst);
            let prelim_ctor_ty = if static_props.is_empty() {
                self.store.intern(Ty::Function(prelim_ctor_sig))
            } else {
                let props_vec = static_props
                    .iter()
                    .map(|(name, &ty)| PropTy {
                        name: name.clone(),
                        ty,
                        optional: false,
                        readonly: false,
                    })
                    .collect();
                self.store
                    .object_with_ctor(props_vec, None, None, Some(Box::new(prelim_ctor_sig)))
            };
            self.class_ctors.insert(b, prelim_ctor_ty);
            method_env.set_binding(b, prelim_ctor_ty);
        }

        for method in class.methods.iter().filter(|m| !m.is_static) {
            let m_jsdoc = method.jsdoc.as_ref();
            self.this_stack.push(current_inst);
            let m_fn_ty = self.infer_function(&method.func, &method_env, None, m_jsdoc);
            self.this_stack.pop();
            let prop_ty = match method.kind {
                ClassMethodKind::Get => match self.store.get(m_fn_ty) {
                    Ty::Function(sig) => sig.ret,
                    _ => TypeStore::UNKNOWN,
                },
                ClassMethodKind::Set => {
                    continue;
                }
                ClassMethodKind::Method => m_fn_ty,
            };
            instance_props.insert(method.name.clone(), prop_ty);
        }

        let final_inst_base = self.store.build_open_object_from_map(
            instance_props
                .into_iter()
                .map(|(k, v)| (k, (v, false)))
                .collect(),
            Some(nom),
        );
        let final_inst = if let Some(b) = class.name
            && let Some(init_map) = self.class_init_fields.get(&b)
            && !init_map.is_empty()
        {
            let init_vec = init_map.iter().map(|(k, &v)| (k.clone(), v)).collect();
            self.store.set_object_init_fields(final_inst_base, init_vec)
        } else {
            final_inst_base
        };
        self.store.set_nominal_instance_ty(nom, final_inst);

        if let Some(b) = class.name {
            self.class_instances.insert(b, final_inst);
            let updated_ctor_sig = FnSig::simple(ctor_params.clone(), ctor_rest, final_inst);
            let updated_ctor_ty = if static_props.is_empty() {
                self.store.intern(Ty::Function(updated_ctor_sig))
            } else {
                let props_vec = static_props
                    .iter()
                    .map(|(name, &ty)| PropTy {
                        name: name.clone(),
                        ty,
                        optional: false,
                        readonly: false,
                    })
                    .collect();
                self.store
                    .object_with_ctor(props_vec, None, None, Some(Box::new(updated_ctor_sig)))
            };
            self.class_ctors.insert(b, updated_ctor_ty);
            method_env.set_binding(b, updated_ctor_ty);
        }

        for method in class.methods.iter().filter(|m| m.is_static) {
            let m_jsdoc = method.jsdoc.as_ref();
            let m_fn_ty = self.infer_function(&method.func, &method_env, None, m_jsdoc);
            let prop_ty = match method.kind {
                ClassMethodKind::Get => match self.store.get(m_fn_ty) {
                    Ty::Function(sig) => sig.ret,
                    _ => TypeStore::UNKNOWN,
                },
                ClassMethodKind::Set => {
                    continue;
                }
                ClassMethodKind::Method => m_fn_ty,
            };
            static_props.insert(method.name.clone(), prop_ty);
        }

        let ctor_sig = FnSig::simple(ctor_params, ctor_rest, final_inst);
        let ctor_ty = if static_props.is_empty() {
            self.store.intern(Ty::Function(ctor_sig))
        } else {
            let props_vec = static_props
                .into_iter()
                .map(|(name, ty)| PropTy {
                    name,
                    ty,
                    optional: false,
                    readonly: false,
                })
                .collect();
            self.store
                .object_with_ctor(props_vec, None, None, Some(Box::new(ctor_sig)))
        };

        if let Some(b) = class.name {
            self.class_instances.insert(b, final_inst);
            self.class_ctors.insert(b, ctor_ty);
        }
        ctor_ty
    }
}
