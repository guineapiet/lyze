use std::collections::{BTreeMap, HashSet};

use lyze_hir::{AssignTarget, ClassData, Expr, Stmt};

use crate::ty::{ArityMode, NominalId, ParamTy, Ty, TypeId, TypeStore};

use super::super::{FlowEnv, InferCtx, TypeDiagCode};
use super::{PropEntry, build_object_from_entries, prop_visibility};

pub(super) type CtorInferResult = (
    Vec<ParamTy>,
    Option<TypeId>,
    ArityMode,
    Vec<TypeId>,
    Option<std::sync::Arc<crate::summary::ExportedFnSummary>>,
);

impl<'a> InferCtx<'a> {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn infer_class_constructor(
        &mut self,
        class: &ClassData,
        env: &mut FlowEnv,
        nom: NominalId,
        parent_nom: Option<NominalId>,
        super_ctor_ty: Option<TypeId>,
        phase1_inst: TypeId,
        instance_props: &mut BTreeMap<Box<str>, PropEntry>,
        annotated_fields: &mut HashSet<Box<str>>,
        annotated_nullable_fields: &mut HashSet<Box<str>>,
        placeholder_null_fields: &mut HashSet<Box<str>>,
        uninit_declared_fields: &mut HashSet<Box<str>>,
        bound_own_methods: &mut HashSet<Box<str>>,
        bound_method_aliases: &mut Vec<(Box<str>, Box<str>)>,
    ) -> CtorInferResult {
        let mut ctor_params = Vec::new();
        let mut ctor_rest = None;
        let Some(ctor) = &class.constructor else {
            return (ctor_params, ctor_rest, ArityMode::PlainJs, Vec::new(), None);
        };
        let ctor_jsdoc = class.constructor_jsdoc.as_deref();
        let empty_templates: &[Box<str>] = &[];
        let ctor_templates = ctor_jsdoc
            .map(|j| j.templates.as_slice())
            .unwrap_or(empty_templates);
        let ctor_template_defs = ctor_jsdoc
            .map(|j| j.template_defs.as_slice())
            .unwrap_or(&[]);
        self.push_template_scope_with_defs(ctor_templates, ctor_template_defs);

        let mut ctor_env = self.closure_env(env);
        ctor_env.super_initialized = if class.super_class.is_some() {
            Some(false)
        } else {
            None
        };
        let param_count = ctor
            .params
            .len()
            .max(ctor_jsdoc.map_or(0, |j| j.params.len()));
        let mut param_doc_exprs: Vec<(Option<lyze_hir::BindingId>, Option<&lyze_hir::TypeExpr>)> =
            Vec::new();
        for i in 0..param_count {
            let (param_name, doc_param, binding, pattern, ast_rest, ast_default) =
                if let Some(p) = ctor.params.get(i) {
                    let pname = p
                        .binding
                        .map(|b| self.hir.bindings[b.0 as usize].name.clone())
                        .unwrap_or_else(|| "_".into());
                    let dp = ctor_jsdoc.and_then(|j| {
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
                    let Some(dp) = ctor_jsdoc.and_then(|j| j.params.get(i)) else {
                        continue;
                    };
                    if dp.name.contains('.') {
                        continue;
                    }
                    (dp.name.clone(), Some(dp), None, None, false, None)
                };
            let doc_ty = self.eval_jsdoc_param_type(doc_param, ctor_jsdoc);
            let base_ty = doc_ty.unwrap_or_else(|| self.unannotated_param_ty());
            let is_rest = ast_rest || doc_param.is_some_and(|dp| dp.is_rest);
            let is_optional = ast_default.is_some() || doc_param.is_some_and(|dp| dp.optional);
            let param_ty = if let Some(def_expr) = ast_default {
                let def_ty = self.infer_expr(def_expr, &mut ctor_env, None);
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
                let bt = if is_rest {
                    self.store.array(param_ty)
                } else {
                    param_ty
                };
                self.define_binding_both(&mut ctor_env, b, bt);
            } else if let Some(pat) = pattern {
                let bt = if is_rest {
                    self.store.array(param_ty)
                } else {
                    param_ty
                };
                self.bind_pattern(pat, bt, &mut ctor_env);
            }
            if is_rest {
                ctor_rest = Some(param_ty);
            } else {
                ctor_params.push(ParamTy {
                    name: param_name,
                    ty: param_ty,
                    optional: is_optional,
                });
                param_doc_exprs.push((binding, doc_param.and_then(|dp| dp.ty.as_ref())));
            }
        }
        for i in (0..ctor_params.len()).rev() {
            if ctor_params[i].optional {
                continue;
            }
            let (binding, doc_expr) = param_doc_exprs[i];
            let nullable_doc =
                doc_expr.is_some_and(super::super::func_params::is_optional_jsdoc_type);
            let unused = binding.is_some_and(|b| {
                super::super::func_params::param_is_unused_in_fn(self.hir, ctor, b)
            });
            let undef_guarded = binding.is_some_and(|b| {
                super::super::func_params::param_undef_guarded_in_fn(self.hir, ctor, b)
            });
            let cond_used = !self.options.strict
                && binding.is_some_and(|b| {
                    super::super::func_params::param_is_conditionally_used_in_body(
                        self.hir, &ctor.body, b,
                    )
                });
            let can_opt = if doc_expr.is_some() {
                nullable_doc
                    || (!self.options.strict
                        && binding.is_some_and(|b| {
                            super::super::func_params::param_has_default_fallback_in_fn(
                                self.hir, ctor, b,
                            )
                        }))
            } else if self.options.strict {
                undef_guarded
            } else if ctor_jsdoc.is_some() {
                unused || undef_guarded || cond_used
            } else {
                undef_guarded
            };
            if can_opt {
                ctor_params[i].optional = true;
            } else {
                break;
            }
        }
        let ctor_throws: Vec<TypeId> = ctor_jsdoc
            .map(|j| j.throws.iter().map(|e| self.eval_type(e)).collect())
            .unwrap_or_default();
        let ctor_arity = if super::super::func_params::has_typed_jsdoc_params(ctor_jsdoc) {
            ArityMode::Declared
        } else {
            ArityMode::PlainJs
        };
        let pushed_declared_throws = !ctor_throws.is_empty();
        if pushed_declared_throws {
            self.declared_throws_stack.push(ctor_throws.clone());
        }

        self.this_stack.push(phase1_inst);
        self.current_class_nominal.push(nom);
        self.super_parent_stack.push(parent_nom);
        self.super_ctor_stack.push(super_ctor_ty);
        self.method_mutated_this_fields_stack.push(
            super::writes::compute_class_method_this_writes(self.hir, class),
        );
        self.lifecycle_frames
            .push(super::super::lifecycle::LifecycleFrame::default());
        self.collect_frame_fn_decls(&ctor.body);
        let parent_unconditional = self.is_unconditional_entry_flow();
        let prev_branch_depth = self.branch_depth;
        self.branch_depth = 0;
        let prev_cond_eval_depth = self.cond_eval_depth;
        self.cond_eval_depth = 0;
        let prev_probe_eval_depth = self.probe_eval_depth;
        self.probe_eval_depth = 0;
        self.return_stack.push(Vec::new());
        self.push_param_demand_frame(
            ctor,
            &ctor_params,
            ctor_rest,
            &mut ctor_env,
            parent_unconditional,
        );
        let mut pre_inferred_writers: HashSet<Box<str>> = HashSet::new();

        for &sid in &ctor.body {
            if let Stmt::FunctionDecl(f) = &self.hir.stmts[sid.0 as usize]
                && f.name.is_some()
            {
                continue;
            }
            if let Stmt::Expr(eid) = self.hir.stmts[sid.0 as usize]
                && self.try_apply_object_define_props_on_this(eid, &mut ctor_env, instance_props)
            {
                let updated_inst =
                    build_object_from_entries(&mut self.store, instance_props, Some(nom), true);
                if let Some(slot) = self.this_stack.last_mut() {
                    *slot = updated_inst;
                }
                self.record_expr(eid, updated_inst);
                self.store.set_nominal_instance_ty(nom, updated_inst);
                continue;
            }
            if let Stmt::Expr(eid) = self.hir.stmts[sid.0 as usize]
                && let Expr::Assign {
                    target: AssignTarget::Member { object, prop },
                    value,
                    ..
                } = self.hir.exprs[eid.0 as usize].clone()
                && matches!(self.hir.exprs[object.0 as usize], Expr::This)
            {
                if ctor_env.super_initialized == Some(false) {
                    self.emit(
                        TypeDiagCode::SuperBeforeThis,
                        object,
                        "Must call `super()` in derived constructor before accessing `this`"
                            .to_string(),
                        Some("Call `super(...)` before referencing `this`".to_string()),
                    );
                }
                let e_jsdoc = self.expr_jsdoc.get(&eid).copied();
                let ann_ty = e_jsdoc
                    .and_then(|j| j.type_ann.as_ref())
                    .map(|expr| self.eval_type(expr));
                if let Some(a) = ann_ty {
                    annotated_fields.insert(prop.clone());
                    placeholder_null_fields.remove(&prop);
                    if self.store.is_nullable(a) {
                        annotated_nullable_fields.insert(prop.clone());
                    }
                }
                let cur_this = self.this_stack.last().copied().unwrap_or(phase1_inst);
                self.record_expr(object, cur_this);
                let val_ty = self.infer_expr(value, &mut ctor_env, ann_ty);
                self.record_expr(eid, val_ty);
                if let Expr::Call { callee, .. } = &self.hir.exprs[value.0 as usize]
                    && let Expr::Member {
                        object: bind_obj,
                        prop: call_prop,
                        ..
                    } = &self.hir.exprs[callee.0 as usize]
                    && call_prop.as_ref() == "bind"
                {
                    bound_own_methods.insert(prop.clone());
                    if let Expr::Member {
                        object: target_obj,
                        prop: target_method,
                        ..
                    } = &self.hir.exprs[bind_obj.0 as usize]
                        && matches!(self.hir.exprs[target_obj.0 as usize], Expr::This)
                        && target_method.as_ref() != prop.as_ref()
                    {
                        bound_method_aliases.push((prop.clone(), target_method.clone()));
                    }
                }
                if ann_ty.is_none() && annotated_fields.contains(&prop) {
                    if let Some(existing) = instance_props.get_mut(&prop) {
                        existing.optional = false;
                    }
                    if !self.options.interface_only {
                        let updated_inst = build_object_from_entries(
                            &mut self.store,
                            instance_props,
                            Some(nom),
                            true,
                        );
                        if let Some(slot) = self.this_stack.last_mut() {
                            *slot = updated_inst;
                        }
                        self.store.set_nominal_instance_ty(nom, updated_inst);
                    }
                    continue;
                }
                if ann_ty.is_none()
                    && !annotated_fields.contains(&prop)
                    && matches!(self.store.get(val_ty), Ty::Null | Ty::Undefined)
                {
                    placeholder_null_fields.insert(prop.clone());
                }
                let widened = if let Some(a) = ann_ty {
                    a
                } else if matches!(self.store.get(val_ty), Ty::Array(e) if *e == TypeStore::NEVER) {
                    self.empty_arr_fields.insert((nom, prop.clone()));
                    self.store.array(TypeStore::DYNAMIC_UNRESOLVED)
                } else {
                    self.store.widen_union_literals(val_ty)
                };
                let new_entry = PropEntry {
                    ty: widened,
                    optional: false,
                    readonly: e_jsdoc.is_some_and(|j| j.readonly),
                    visibility: prop_visibility(&prop, e_jsdoc),
                };
                let has_ann = ann_ty.is_some();
                let replaced_uninit = uninit_declared_fields.remove(&prop);
                if replaced_uninit && !self.store.is_nullable(widened) {
                    placeholder_null_fields.remove(&prop);
                }
                instance_props
                    .entry(prop)
                    .and_modify(|existing| {
                        if has_ann {
                            existing.ty = new_entry.ty;
                            existing.optional = false;
                            existing.readonly = new_entry.readonly;
                            existing.visibility = new_entry.visibility;
                        } else if replaced_uninit {
                            existing.ty = new_entry.ty;
                            existing.optional = false;
                            existing.readonly = existing.readonly || new_entry.readonly;
                            if new_entry.visibility > existing.visibility {
                                existing.visibility = new_entry.visibility;
                            }
                        } else {
                            existing.merge_from(new_entry.clone(), &mut self.store);
                        }
                    })
                    .or_insert(new_entry);
                if !self.options.interface_only {
                    let updated_inst =
                        build_object_from_entries(&mut self.store, instance_props, Some(nom), true);
                    if let Some(slot) = self.this_stack.last_mut() {
                        *slot = updated_inst;
                    }
                    self.store.set_nominal_instance_ty(nom, updated_inst);
                }
                continue;
            }
            if !self.options.interface_only {
                if !self.options.strict
                    && let Stmt::Expr(eid) = self.hir.stmts[sid.0 as usize]
                    && let Expr::Call { callee, .. } = self.hir.exprs[eid.0 as usize].clone()
                    && let Expr::Member { object, prop, .. } =
                        self.hir.exprs[callee.0 as usize].clone()
                    && matches!(self.hir.exprs[object.0 as usize], Expr::This)
                    && pre_inferred_writers.insert(prop.clone())
                    && let Some(writer_method) = class
                        .methods
                        .iter()
                        .find(|m| !m.is_static && m.name == prop)
                    && instance_props.values().any(|e| e.ty == TypeStore::UNKNOWN)
                {
                    let prev_suppress = self.suppress_diagnostics;
                    self.suppress_diagnostics = true;
                    let _ =
                        self.infer_method(&writer_method.func, env, writer_method.jsdoc.as_ref());
                    self.suppress_diagnostics = prev_suppress;
                    let mut method_writes: BTreeMap<Box<str>, Vec<TypeId>> = BTreeMap::new();
                    self.collect_this_writes_in_stmts(&writer_method.func.body, &mut method_writes);
                    let mut updated = false;
                    for (pname, written_tys) in method_writes {
                        if annotated_fields.contains(&pname) {
                            continue;
                        }
                        if let Some(entry) = instance_props.get_mut(&pname)
                            && entry.ty == TypeStore::UNKNOWN
                        {
                            let non_null: Vec<TypeId> = written_tys
                                .into_iter()
                                .filter(|&t| t != TypeStore::UNKNOWN && !self.store.is_nullable(t))
                                .collect();
                            if !non_null.is_empty() {
                                entry.ty = self.store.union(non_null);
                                updated = true;
                            }
                        }
                    }
                    if updated {
                        let updated_inst = build_object_from_entries(
                            &mut self.store,
                            instance_props,
                            Some(nom),
                            true,
                        );
                        if let Some(slot) = self.this_stack.last_mut() {
                            *slot = updated_inst;
                        }
                        self.store.set_nominal_instance_ty(nom, updated_inst);
                    }
                }
                self.infer_stmt(sid, &mut ctor_env);
                if !uninit_declared_fields.is_empty()
                    && let Stmt::If {
                        consequent,
                        alternate: Some(alt),
                        ..
                    } = self.hir.stmts[sid.0 as usize].clone()
                {
                    let candidates: Vec<Box<str>> =
                        uninit_declared_fields.iter().cloned().collect();
                    let mut branch_updated = false;
                    for prop in candidates {
                        if self.stmt_definitely_assigns_this_prop(consequent, &prop)
                            && self.stmt_definitely_assigns_this_prop(alt, &prop)
                        {
                            let mut writes: BTreeMap<Box<str>, Vec<TypeId>> = BTreeMap::new();
                            self.collect_this_writes_in_stmts(&[consequent, alt], &mut writes);
                            if let Some(tys) = writes.get(&prop) {
                                let valid: Vec<TypeId> = tys
                                    .iter()
                                    .copied()
                                    .filter(|&t| t != TypeStore::UNKNOWN)
                                    .collect();
                                if !valid.is_empty() {
                                    let widened: Vec<TypeId> = valid
                                        .into_iter()
                                        .map(|t| {
                                            if matches!(self.store.get(t), Ty::Array(e) if *e == TypeStore::NEVER)
                                            {
                                                self.store.array(TypeStore::DYNAMIC_UNRESOLVED)
                                            } else {
                                                self.store.widen_union_literals(t)
                                            }
                                        })
                                        .collect();
                                    let merged = self.store.union(widened);
                                    if let Some(entry) = instance_props.get_mut(&prop) {
                                        entry.ty = merged;
                                        entry.optional = false;
                                    }
                                    uninit_declared_fields.remove(&prop);
                                    if !self.store.is_nullable(merged) {
                                        placeholder_null_fields.remove(&prop);
                                    }
                                    branch_updated = true;
                                }
                            }
                        }
                    }
                    if branch_updated {
                        let updated_inst = build_object_from_entries(
                            &mut self.store,
                            instance_props,
                            Some(nom),
                            true,
                        );
                        if let Some(slot) = self.this_stack.last_mut() {
                            *slot = updated_inst;
                        }
                        self.store.set_nominal_instance_ty(nom, updated_inst);
                    }
                }
            }
        }

        if !self.options.interface_only {
            self.drain_lifecycle_frame(Some(&mut ctor_env));
            if !self.options.strict {
                let mut visited = HashSet::new();
                let writes = self.compute_fn_definite_outer_writes(ctor, 0, &mut visited);
                self.promote_outer_placeholders_from_writes(writes, env, None);
            }
            if !self.options.strict
                && let Some(class_b) = class.name
            {
                let param_fields =
                    super::super::lifecycle::init_view::compute_ctor_param_truthy_non_null_fields(
                        self.hir,
                        &self.store,
                        class,
                        &self.expr_types,
                    );
                if !param_fields.is_empty() {
                    if let Some(&nom) = self.current_class_nominal.last() {
                        self.store
                            .set_nominal_param_truthy_non_null_fields(nom, param_fields.clone());
                    }
                    self.class_param_truthy_non_null_fields
                        .insert(class_b, param_fields);
                }
            }
        } else {
            let _ = self.lifecycle_frames.pop();
        }
        let ctor_summary = if let Some(b) = class.name {
            let class_name = self.hir.bindings[b.0 as usize].name.clone();
            let compiled = crate::summary::compile_fn_summary(
                self.hir,
                &self.store,
                &self.expr_types,
                &self.fn_summaries,
                &self.external_fn_summaries,
                &self.throw_messages,
                &class_name,
                ctor,
                &[],
            );
            for (k, v) in compiled.throw_messages {
                self.throw_messages.insert(k, v);
            }
            Some(std::sync::Arc::new(compiled.summary))
        } else {
            None
        };
        self.apply_param_demands_on_exit(&mut ctor_params, &mut ctor_rest, ctor_summary.as_deref());
        let mut ctor_param_fields: Vec<(Box<str>, usize)> = Vec::new();
        let param_binding_indices: Vec<(lyze_hir::BindingId, usize)> = ctor
            .params
            .iter()
            .enumerate()
            .filter_map(|(idx, p)| {
                let b = p.binding?;
                let is_unannotated = ctor_params.get(idx).is_some_and(|pt| {
                    matches!(self.store.get(pt.ty), Ty::Dynamic(_) | Ty::Unknown)
                });
                if !p.is_rest && is_unannotated && !self.reassigned_bindings.contains(&b) {
                    Some((b, idx))
                } else {
                    None
                }
            })
            .collect();
        if !param_binding_indices.is_empty() {
            let mut this_write_counts: rustc_hash::FxHashMap<Box<str>, usize> =
                rustc_hash::FxHashMap::default();
            count_this_prop_writes(self.hir, &ctor.body, &mut this_write_counts);
            for &sid in &ctor.body {
                if let Stmt::Expr(eid) = self.hir.stmts[sid.0 as usize]
                    && let Expr::Assign {
                        op: lyze_hir::AssignOp::Assign,
                        target: AssignTarget::Member { object, prop },
                        value,
                    } = &self.hir.exprs[eid.0 as usize]
                    && matches!(self.hir.exprs[object.0 as usize], Expr::This)
                    && !annotated_fields.contains(prop)
                    && this_write_counts.get(prop).copied().unwrap_or(0) == 1
                    && let Expr::Ident { ref_id } = self.hir.exprs[value.0 as usize]
                    && let Some(vb) = self.hir.references[ref_id.0 as usize].resolved
                    && let Some((_, pidx)) = param_binding_indices.iter().find(|(b, _)| *b == vb)
                    && !ctor_param_fields.iter().any(|(f, _)| f == prop)
                {
                    ctor_param_fields.push((prop.clone(), *pidx));
                }
            }
            if let Some(pnom) = parent_nom
                && let Some(parent_fields) = self
                    .store
                    .nominal_ctor_param_fields(pnom)
                    .map(|s| s.to_vec())
            {
                for &sid in &ctor.body {
                    if let Stmt::Expr(eid) = self.hir.stmts[sid.0 as usize]
                        && let Expr::Call { callee, args, .. } = &self.hir.exprs[eid.0 as usize]
                        && matches!(self.hir.exprs[callee.0 as usize], Expr::Super)
                    {
                        for (field, parent_pidx) in &parent_fields {
                            if this_write_counts.get(field).copied().unwrap_or(0) != 0
                                || annotated_fields.contains(field)
                                || ctor_param_fields.iter().any(|(f, _)| f == field)
                            {
                                continue;
                            }
                            if let Some(arg) = args.get(*parent_pidx)
                                && !arg.is_spread()
                                && let Expr::Ident { ref_id } =
                                    self.hir.exprs[arg.expr_id().0 as usize]
                                && let Some(vb) = self.hir.references[ref_id.0 as usize].resolved
                                && let Some((_, sub_pidx)) =
                                    param_binding_indices.iter().find(|(b, _)| *b == vb)
                            {
                                ctor_param_fields.push((field.clone(), *sub_pidx));
                            }
                        }
                    }
                }
            }
            if !ctor_param_fields.is_empty() {
                self.store
                    .set_nominal_ctor_param_fields(nom, ctor_param_fields);
            }
        }
        self.return_stack.pop();
        self.probe_eval_depth = prev_probe_eval_depth;
        self.cond_eval_depth = prev_cond_eval_depth;
        if pushed_declared_throws {
            self.declared_throws_stack.pop();
        }
        self.pop_template_scope(ctor_templates);
        self.branch_depth = prev_branch_depth;
        self.method_mutated_this_fields_stack.pop();
        self.super_ctor_stack.pop();
        self.super_parent_stack.pop();
        self.current_class_nominal.pop();
        self.this_stack.pop();

        (
            ctor_params,
            ctor_rest,
            ctor_arity,
            ctor_throws,
            ctor_summary,
        )
    }

    fn stmt_definitely_assigns_this_prop(&self, sid: lyze_hir::StmtId, prop: &str) -> bool {
        match &self.hir.stmts[sid.0 as usize] {
            Stmt::Expr(eid) => matches!(
                &self.hir.exprs[eid.0 as usize],
                Expr::Assign {
                    target: AssignTarget::Member { object, prop: p },
                    ..
                } if p.as_ref() == prop && matches!(self.hir.exprs[object.0 as usize], Expr::This)
            ),
            Stmt::Block(stmts) => stmts
                .iter()
                .any(|&s| self.stmt_definitely_assigns_this_prop(s, prop)),
            Stmt::If {
                consequent,
                alternate: Some(alt),
                ..
            } => {
                self.stmt_definitely_assigns_this_prop(*consequent, prop)
                    && self.stmt_definitely_assigns_this_prop(*alt, prop)
            }
            _ => false,
        }
    }
}

fn count_this_prop_writes(
    hir: &lyze_hir::HirUnit,
    stmts: &[lyze_hir::StmtId],
    counts: &mut rustc_hash::FxHashMap<Box<str>, usize>,
) {
    for &sid in stmts {
        count_this_prop_writes_stmt(hir, sid, counts);
    }
}

fn count_this_prop_writes_stmt(
    hir: &lyze_hir::HirUnit,
    sid: lyze_hir::StmtId,
    counts: &mut rustc_hash::FxHashMap<Box<str>, usize>,
) {
    match &hir.stmts[sid.0 as usize] {
        Stmt::Expr(eid) | Stmt::Return(Some(eid)) | Stmt::Throw(eid) => {
            count_this_prop_writes_expr(hir, *eid, counts);
        }
        Stmt::Block(ss) => count_this_prop_writes(hir, ss, counts),
        Stmt::VarDecl { declarators, .. } => {
            for d in declarators {
                if let Some(init) = d.init {
                    count_this_prop_writes_expr(hir, init, counts);
                }
            }
        }
        Stmt::If {
            test,
            consequent,
            alternate,
        } => {
            count_this_prop_writes_expr(hir, *test, counts);
            count_this_prop_writes_stmt(hir, *consequent, counts);
            if let Some(alt) = alternate {
                count_this_prop_writes_stmt(hir, *alt, counts);
            }
        }
        Stmt::While { test, body } | Stmt::DoWhile { body, test } => {
            count_this_prop_writes_expr(hir, *test, counts);
            count_this_prop_writes_stmt(hir, *body, counts);
        }
        Stmt::For {
            test, update, body, ..
        } => {
            if let Some(t) = test {
                count_this_prop_writes_expr(hir, *t, counts);
            }
            if let Some(u) = update {
                count_this_prop_writes_expr(hir, *u, counts);
            }
            count_this_prop_writes_stmt(hir, *body, counts);
        }
        Stmt::Try {
            block,
            catch_body,
            finally_body,
            ..
        } => {
            count_this_prop_writes(hir, block, counts);
            if let Some(cb) = catch_body {
                count_this_prop_writes(hir, cb, counts);
            }
            if let Some(fb) = finally_body {
                count_this_prop_writes(hir, fb, counts);
            }
        }
        _ => {}
    }
}

fn count_this_prop_writes_expr(
    hir: &lyze_hir::HirUnit,
    eid: lyze_hir::ExprId,
    counts: &mut rustc_hash::FxHashMap<Box<str>, usize>,
) {
    match &hir.exprs[eid.0 as usize] {
        Expr::Assign { target, value, .. } => {
            if let AssignTarget::Member { object, prop } = target
                && matches!(hir.exprs[object.0 as usize], Expr::This)
            {
                *counts.entry(prop.clone()).or_insert(0) += 1;
            }
            count_this_prop_writes_expr(hir, *value, counts);
        }
        Expr::Update { .. } => {}
        Expr::Call { callee, args, .. } | Expr::New { callee, args } => {
            count_this_prop_writes_expr(hir, *callee, counts);
            for a in args {
                count_this_prop_writes_expr(hir, a.expr_id(), counts);
            }
        }
        Expr::Binary { left, right, .. } => {
            count_this_prop_writes_expr(hir, *left, counts);
            count_this_prop_writes_expr(hir, *right, counts);
        }
        Expr::Conditional {
            test,
            consequent,
            alternate,
        } => {
            count_this_prop_writes_expr(hir, *test, counts);
            count_this_prop_writes_expr(hir, *consequent, counts);
            count_this_prop_writes_expr(hir, *alternate, counts);
        }
        Expr::Sequence(es) => {
            for &e in es {
                count_this_prop_writes_expr(hir, e, counts);
            }
        }
        _ => {}
    }
}
