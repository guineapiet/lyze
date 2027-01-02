mod prop_check;
mod proto;

use lyze_hir::{AssignOp, AssignTarget, BindingKind, Expr, ExprId};

use crate::ty::{PropTy, PropVisibility, Ty, TypeId, TypeStore};

use crate::infer::flow::AccessRoot;
use crate::infer::{FlowEnv, InferCtx, TypeDiagCode, lifecycle};

impl<'a> InferCtx<'a> {
    pub(super) fn infer_assign(
        &mut self,
        expr_id: ExprId,
        target: AssignTarget,
        op: AssignOp,
        value: ExprId,
        env: &mut FlowEnv,
    ) -> TypeId {
        if let AssignTarget::Member { object, ref prop } = target
            && let Some(res) = self.try_infer_proto_fn_assign(expr_id, object, prop, value, env)
        {
            return res;
        }

        let binding_ctx = if matches!(op, AssignOp::Assign)
            && let AssignTarget::Binding {
                binding: Some(b), ..
            } = target
        {
            let base = self
                .base_binding_types
                .get(b.0 as usize)
                .copied()
                .filter(|&t| t != TypeStore::UNKNOWN);
            let cur = env.get_binding(b);
            let candidate = base.unwrap_or(cur);
            let is_struct_or_disc_union = match self.store.get(candidate) {
                Ty::Object(o) => !o.properties.is_empty(),
                Ty::Union(members) => members.iter().any(|&m| match self.store.get(m) {
                    Ty::Object(o) => o.properties.iter().any(|p| self.has_literal_type(p.ty)),
                    _ => false,
                }),
                _ => false,
            };
            is_struct_or_disc_union.then_some(candidate)
        } else if matches!(op, AssignOp::Assign)
            && matches!(target, AssignTarget::Member { .. })
            && let Some(type_ann) = self
                .expr_jsdoc
                .get(&expr_id)
                .and_then(|j| j.type_ann.as_ref())
                .cloned()
        {
            Some(self.eval_type(&type_ann))
        } else {
            None
        };
        let is_on_handler = matches!(
            &target,
            AssignTarget::Member { prop, .. } if lifecycle::is_event_handler_prop(prop)
        );
        let mut pre_inferred_member_obj: Option<TypeId> = None;
        let val_ty = if is_on_handler
            && let Expr::Function(func) = self.hir.exprs[value.0 as usize].clone()
        {
            let ctx_sig = if let AssignTarget::Member { object, ref prop } = target {
                let obj_ty = self.infer_expr(object, env, None);
                pre_inferred_member_obj = Some(obj_ty);
                crate::builtins::lookup_member_on_type(&mut self.store, obj_ty, prop).and_then(
                    |prop_ty| {
                        let non_null = self.store.remove_nullish(prop_ty);
                        match self.store.get(non_null) {
                            Ty::Callable(c) if c.call_sigs.len() == 1 => {
                                let mut sig = c.call_sigs[0].clone();
                                if let Some(p0) = sig.params.first_mut() {
                                    p0.ty = self.specialize_dom_event_for_receiver(obj_ty, p0.ty);
                                }
                                Some(sig)
                            }
                            _ => None,
                        }
                    },
                )
            } else {
                None
            };
            let ty = self.infer_entrypoint_function(&func, env, ctx_sig.as_ref());
            self.record_expr(value, ty)
        } else if let Expr::Function(func) = self.hir.exprs[value.0 as usize].clone()
            && let Some(jsdoc) = self
                .expr_jsdoc
                .get(&value)
                .or_else(|| self.expr_jsdoc.get(&expr_id))
                .copied()
        {
            let ty = self.infer_function(&func, env, None, Some(jsdoc));
            self.record_expr(value, ty)
        } else {
            let has_target_ann = binding_ctx.is_some()
                || matches!(
                    &target,
                    AssignTarget::Binding { binding: Some(b), .. }
                        if self.annotated_var_types.contains_key(b)
                );
            if has_target_ann {
                self.eagerly_infer_fn_idents_in_literal(value, env);
            }
            self.infer_expr(value, env, binding_ctx)
        };
        let widened = self.store.widen_union_literals(val_ty);
        match target {
            AssignTarget::Binding { binding, .. } => {
                if let Some(b) = binding {
                    let bdata = &self.hir.bindings[b.0 as usize];
                    if matches!(bdata.kind, BindingKind::Const | BindingKind::Import) {
                        let name = bdata.name.clone();
                        self.emit(
                            TypeDiagCode::ConstReassign,
                            expr_id,
                            format!("Cannot reassign constant `{name}`"),
                            None,
                        );
                    }
                    let result_ty = match op {
                        AssignOp::Assign => {
                            if let Some(&declared_ty) = self.annotated_var_types.get(&b) {
                                if let Expr::Ident { ref_id } = self.hir.exprs[value.0 as usize]
                                    && let Some(aliased_b) =
                                        self.hir.references[ref_id.0 as usize].resolved
                                {
                                    self.unannotated_arr_lit_bindings.remove(&aliased_b);
                                }
                                let (is_ok, disp_src) =
                                    match self.is_assignable_with_summary(val_ty, declared_ty) {
                                        Ok(ok) => (ok, val_ty),
                                        Err(refined) => (false, refined),
                                    };
                                if !is_ok {
                                    self.emit(
                                        TypeDiagCode::TypeMismatch,
                                        value,
                                        format!(
                                            "Type `{}` is not assignable to `{}`",
                                            self.store.display(disp_src),
                                            self.store.display(declared_ty)
                                        ),
                                        None,
                                    );
                                }
                                declared_ty
                            } else {
                                if matches!(self.hir.exprs[value.0 as usize], Expr::Array(_)) {
                                    self.unannotated_arr_lit_bindings.insert(b);
                                } else {
                                    self.unannotated_arr_lit_bindings.remove(&b);
                                }
                                val_ty
                            }
                        }
                        AssignOp::AddAssign => {
                            let cur = env.get_binding(b);
                            let rhs = if self.store.as_num_domain(val_ty).is_some() {
                                val_ty
                            } else {
                                widened
                            };
                            self.infer_add_type(cur, rhs)
                        }
                        AssignOp::OtherAssign => {
                            let cur = env.get_binding(b);
                            let is_bigint = |t: TypeId| {
                                matches!(self.store.get(t), Ty::BigInt | Ty::RefinedBigInt(_))
                            };
                            if is_bigint(cur) && is_bigint(val_ty) {
                                TypeStore::BIGINT
                            } else {
                                TypeStore::NUMBER
                            }
                        }
                    };
                    if matches!(op, AssignOp::Assign) && self.is_oob_undef_expr(value) {
                        self.oob_undef_bindings.insert(b);
                    } else {
                        self.oob_undef_bindings.remove(&b);
                    }
                    if !self.promote_straight_line_if_uninit(b, result_ty, env) {
                        self.assign_binding_both(env, b, result_ty);
                    }
                    self.trace_event(
                        Some(b),
                        Some(expr_id),
                        crate::trace::FlowEventKind::Assign,
                        result_ty,
                    );
                    if matches!(op, AssignOp::Assign) {
                        if let Some((pid, fact)) = self.pending_expr_fact.take()
                            && pid == value
                        {
                            let alloc = env.heap_mut().alloc(fact);
                            env.heap_mut().set_binding_alloc(b, Some(alloc));
                        } else if let Some(src_alloc) = self.expr_alloc_id(value, env) {
                            env.heap_mut().set_binding_alloc(b, Some(src_alloc));
                        } else {
                            env.heap_mut().set_binding_alloc(b, None);
                        }
                        self.capture_predicate_alias(b, value, env);
                        if let Expr::RegExp { pattern, flags } = &self.hir.exprs[value.0 as usize] {
                            self.binding_regex
                                .insert(b, (pattern.clone(), flags.clone()));
                        } else {
                            self.binding_regex.remove(&b);
                        }
                        if let Some(target_path) = self.extract_access_path(value)
                            && target_path.as_binding() != Some(b)
                        {
                            env.record_path_alias(b, target_path);
                        }
                        let rejects = self.lookup_expr_rejects(value);
                        if rejects.is_empty() {
                            self.binding_rejects.remove(&b);
                        } else {
                            self.binding_rejects.insert(b, rejects);
                        }
                    }
                    return result_ty;
                }
                val_ty
            }
            AssignTarget::Pattern { bindings } => {
                for b in bindings {
                    let bdata = &self.hir.bindings[b.0 as usize];
                    if matches!(bdata.kind, BindingKind::Const | BindingKind::Import) {
                        let name = bdata.name.clone();
                        self.emit(
                            TypeDiagCode::ConstReassign,
                            expr_id,
                            format!("Cannot reassign constant `{name}`"),
                            None,
                        );
                    }
                }
                val_ty
            }
            AssignTarget::Member { object, prop } => {
                if self.try_infer_cjs_export_assign(object, &prop, value, val_ty) {
                    return val_ty;
                }
                if self.check_frozen_mutation(
                    expr_id,
                    object,
                    &format!("assign property `{prop}`"),
                    env,
                ) {
                    return TypeStore::NEVER;
                }
                if let Expr::Member {
                    object: fn_obj,
                    prop: ref proto_prop,
                    ..
                } = self.hir.exprs[object.0 as usize].clone()
                    && proto_prop.as_ref() == "prototype"
                    && let Expr::Ident { ref_id } = self.hir.exprs[fn_obj.0 as usize]
                    && let Some(fn_b) = self.hir.references[ref_id.0 as usize].resolved
                {
                    let nom = self.ensure_fn_prototype_nominal(fn_b, env);
                    let inst_ty = self
                        .store
                        .nominal_instance_ty(nom)
                        .unwrap_or_else(|| self.store.open_object(Vec::new(), None, Some(nom)));
                    let updated = self.store.merge_object_prop(inst_ty, &prop, widened);
                    self.store.set_nominal_instance_ty(nom, updated);
                    self.set_fn_prototype_ty(fn_b, updated, env);
                    return val_ty;
                }
                if prop.as_ref() == "prototype"
                    && let Expr::Ident { ref_id } = self.hir.exprs[object.0 as usize]
                    && let Some(fn_b) = self.hir.references[ref_id.0 as usize].resolved
                    && let Ty::Object(v_obj) = self.store.get(widened).clone()
                {
                    let nom = self.ensure_fn_prototype_nominal(fn_b, env);
                    let mut inst_ty = self
                        .store
                        .nominal_instance_ty(nom)
                        .unwrap_or_else(|| self.store.open_object(Vec::new(), None, Some(nom)));
                    for p in v_obj.properties {
                        inst_ty = self.store.merge_object_prop(inst_ty, &p.name, p.ty);
                    }
                    self.store.set_nominal_instance_ty(nom, inst_ty);
                    self.set_fn_prototype_ty(fn_b, inst_ty, env);
                    return val_ty;
                }
                if let Expr::Ident { ref_id } = self.hir.exprs[object.0 as usize]
                    && let Some(b) = self.hir.references[ref_id.0 as usize].resolved
                {
                    if let Some(alloc) = env.heap.binding_alloc(b) {
                        if let Some(crate::heap::HeapFact::Shape(sf)) =
                            env.heap_mut().get_mut(alloc)
                        {
                            sf.set_prop(prop.clone(), widened);
                        }
                        self.bump_heap_rev(env, alloc);
                    }
                    let obj_ty = env.get_binding(b);
                    self.record_expr(object, obj_ty);
                    self.check_member_visibility(expr_id, obj_ty, &prop);
                    if self.check_readonly_write(expr_id, object, &prop, obj_ty, env) {
                        return val_ty;
                    }
                    self.check_typed_prop_assign(value, obj_ty, &prop, op, val_ty);
                    match self.store.get(obj_ty).clone() {
                        Ty::Object(obj) => {
                            let is_const_local = matches!(
                                self.hir.bindings[b.0 as usize].kind,
                                lyze_hir::BindingKind::Const
                            ) && obj.nominal.is_none();
                            let is_open_local = obj.open && obj.nominal.is_none();
                            let is_non_nominal_placeholder_upgrade = !self.options.strict
                                && obj.nominal.is_none()
                                && is_const_local
                                && !self.store.is_nullable(widened)
                                && widened != TypeStore::UNKNOWN
                                && obj.properties.iter().any(|p| {
                                    p.name == prop
                                        && matches!(self.store.get(p.ty), Ty::Null | Ty::Undefined)
                                });
                            let already_covered = obj
                                .properties
                                .iter()
                                .find(|p| p.name == prop)
                                .is_some_and(|p| self.store.is_assignable(val_ty, p.ty));
                            let merged = if already_covered {
                                obj_ty
                            } else if is_non_nominal_placeholder_upgrade {
                                let mut upgraded = obj.clone();
                                if let Some(p) =
                                    upgraded.properties.iter_mut().find(|p| p.name == prop)
                                {
                                    p.ty = widened;
                                    p.optional = false;
                                }
                                self.store.intern(Ty::Object(upgraded))
                            } else {
                                self.store.merge_object_prop(obj_ty, &prop, widened)
                            };
                            if is_open_local || is_const_local {
                                self.define_binding_both(env, b, merged);
                                self.record_expr(object, merged);
                            } else {
                                self.assign_binding_both(env, b, merged);
                            }
                        }
                        Ty::Callable(mut c) => {
                            if let Some(existing) =
                                c.static_props.iter_mut().find(|p| p.name == prop)
                            {
                                existing.ty = self.store.union([existing.ty, widened]);
                                existing.optional = false;
                            } else {
                                c.static_props.push(PropTy {
                                    name: prop.clone(),
                                    ty: widened,
                                    optional: false,
                                    readonly: false,
                                    visibility: PropVisibility::Public,
                                });
                            }
                            c.open = true;
                            let updated = self.store.callable(c);
                            self.define_binding_both(env, b, updated);
                        }
                        Ty::Union(members)
                            if members
                                .iter()
                                .all(|&m| matches!(self.store.get(m), Ty::Callable(_))) =>
                        {
                            let mut new_members = Vec::with_capacity(members.len());
                            for m in members {
                                if let Ty::Callable(mut c) = self.store.get(m).clone() {
                                    if let Some(existing) =
                                        c.static_props.iter_mut().find(|p| p.name == prop)
                                    {
                                        existing.ty = self.store.union([existing.ty, widened]);
                                        existing.optional = false;
                                    } else {
                                        c.static_props.push(PropTy {
                                            name: prop.clone(),
                                            ty: widened,
                                            optional: false,
                                            readonly: false,
                                            visibility: PropVisibility::Public,
                                        });
                                    }
                                    c.open = true;
                                    new_members.push(self.store.callable(c));
                                }
                            }
                            let updated = self.store.union(new_members);
                            self.define_binding_both(env, b, updated);
                        }
                        Ty::Union(members)
                            if members.len() <= 8
                                && members.iter().all(|&m| {
                                    matches!(self.store.get(m), Ty::Object(o) if o.nominal.is_none() && o.properties.len() <= 16)
                                }) =>
                        {
                            let mut new_members = Vec::with_capacity(members.len());
                            let mut changed = false;
                            let can_replace_nullish = !self.options.strict
                                && op == AssignOp::Assign
                                && !self.store.is_nullable(widened)
                                && widened != TypeStore::UNKNOWN;
                            for m in members {
                                let updated_m = if can_replace_nullish
                                    && let Ty::Object(mut o) = self.store.get(m).clone()
                                    && let Some(p) =
                                        o.properties.iter_mut().find(|p| p.name == prop)
                                    && matches!(self.store.get(p.ty), Ty::Null | Ty::Undefined)
                                {
                                    p.ty = widened;
                                    p.optional = false;
                                    self.store.intern(Ty::Object(o))
                                } else {
                                    self.store.merge_object_prop(m, &prop, widened)
                                };
                                if updated_m != m {
                                    changed = true;
                                }
                                new_members.push(updated_m);
                            }
                            if op == AssignOp::Assign
                                && matches!(self.store.get(val_ty), Ty::Array(e) if *e == TypeStore::NEVER)
                            {
                                self.empty_arr_obj_props.insert((b, prop.clone()));
                            }
                            if changed {
                                let updated = self.store.union(new_members);
                                if updated != obj_ty {
                                    self.assign_binding_both(env, b, updated);
                                    if matches!(
                                        self.hir.bindings[b.0 as usize].kind,
                                        lyze_hir::BindingKind::Const
                                    ) {
                                        self.record_expr(object, updated);
                                    }
                                }
                            }
                        }
                        _ => {}
                    }
                    if prop.as_ref() == "lastIndex" {
                        env.regex_last_index_set.insert(b);
                    }
                    let assigned_path = crate::infer::flow::AccessPath::member(
                        AccessRoot::Binding(b),
                        prop.clone(),
                    );
                    env.invalidate_path_children(&assigned_path);
                    let prop_narrow_ty = match op {
                        AssignOp::Assign => val_ty,
                        AssignOp::AddAssign => {
                            let cur_p = self.resolve_path_type(&assigned_path, env);
                            self.infer_add_type(cur_p, widened)
                        }
                        AssignOp::OtherAssign => {
                            let cur_p = self.resolve_path_type(&assigned_path, env);
                            if self.store.as_bigint_domain(cur_p).is_some()
                                && self.store.as_bigint_domain(val_ty).is_some()
                            {
                                TypeStore::BIGINT
                            } else {
                                TypeStore::NUMBER
                            }
                        }
                    };
                    if !matches!(self.store.get(prop_narrow_ty), Ty::Unknown | Ty::Error) {
                        env.narrow_path(assigned_path.clone(), prop_narrow_ty);
                        if self.options.trace_flow {
                            self.trace_event(
                                Some(b),
                                Some(expr_id),
                                crate::trace::FlowEventKind::Narrow {
                                    condition: format!("assign .{}", prop).into_boxed_str(),
                                },
                                prop_narrow_ty,
                            );
                        }
                    } else {
                        env.invalidate_path_prefix(&assigned_path);
                    }
                    if let Some(target_path) = env.resolve_path_alias(b)
                        && target_path.props.len() <= 2
                        && let Some(alias_prop_path) = target_path.extend(prop.clone())
                    {
                        if target_path.root == AccessRoot::This
                            && target_path.props.len() == 1
                            && let Some(&nom) = self.current_class_nominal.last()
                            && let Some(inst_ty) = self.store.nominal_instance_ty(nom)
                            && let Ty::Object(inst_obj) = self.store.get(inst_ty).clone()
                            && let Some(p1_ty) = inst_obj
                                .properties
                                .iter()
                                .find(|p| p.name == target_path.props[0])
                                .map(|p| p.ty)
                        {
                            let updated_sub = match self.store.get(p1_ty).clone() {
                                Ty::Object(sub_obj) if sub_obj.nominal.is_none() => {
                                    Some(self.store.merge_object_prop(p1_ty, &prop, widened))
                                }
                                Ty::Union(members)
                                    if members.len() <= 8
                                        && members.iter().all(|&m| {
                                            matches!(self.store.get(m), Ty::Object(o) if o.nominal.is_none() && o.properties.len() <= 16)
                                        }) =>
                                {
                                    let mut new_members = Vec::with_capacity(members.len());
                                    let mut changed = false;
                                    for m in members {
                                        let um = self.store.merge_object_prop(m, &prop, widened);
                                        if um != m {
                                            changed = true;
                                        }
                                        new_members.push(um);
                                    }
                                    changed.then(|| self.store.union(new_members))
                                }
                                _ => None,
                            };
                            if let Some(updated_sub) = updated_sub {
                                let updated_inst = self.store.merge_object_prop(
                                    inst_ty,
                                    &target_path.props[0],
                                    updated_sub,
                                );
                                self.store.set_nominal_instance_ty(nom, updated_inst);
                                if let Some(slot) = self.this_stack.last_mut() {
                                    *slot = updated_inst;
                                }
                            }
                        }
                        env.invalidate_path_children(&alias_prop_path);
                        if !matches!(self.store.get(val_ty), Ty::Unknown | Ty::Error) {
                            env.narrow_path(alias_prop_path, val_ty);
                        } else {
                            env.invalidate_path_prefix(&alias_prop_path);
                        }
                    }
                } else {
                    let obj_ty = pre_inferred_member_obj
                        .unwrap_or_else(|| self.infer_expr(object, env, None));
                    self.check_member_visibility(expr_id, obj_ty, &prop);
                    if self.check_readonly_write(expr_id, object, &prop, obj_ty, env) {
                        return val_ty;
                    }
                    self.check_typed_prop_assign(value, obj_ty, &prop, op, val_ty);
                    if let Some(obj_path) = self.extract_access_path(object) {
                        if let AccessRoot::Binding(b) = obj_path.root
                            && obj_path.props.len() == 1
                        {
                            let p1 = &obj_path.props[0];
                            let root_ty = env.get_binding(b);
                            if let Ty::Object(root_obj) = self.store.get(root_ty).clone()
                                && root_obj.nominal.is_none()
                                && let Some(p1_ty) = root_obj
                                    .properties
                                    .iter()
                                    .find(|p| p.name == *p1)
                                    .map(|p| p.ty)
                                && let Ty::Object(sub_obj) = self.store.get(p1_ty).clone()
                                && sub_obj.nominal.is_none()
                            {
                                let updated_sub =
                                    self.store.merge_object_prop(p1_ty, &prop, widened);
                                let updated_root =
                                    self.store.merge_object_prop(root_ty, p1, updated_sub);
                                self.define_binding_both(env, b, updated_root);
                            }
                        }
                        if obj_path.root == AccessRoot::This {
                            env.bump_this_rev();
                            if obj_path.props.is_empty()
                                && matches!(self.store.get(val_ty), Ty::Array(e) if *e == TypeStore::NEVER)
                                && let Some(&nom) = self.current_class_nominal.last()
                            {
                                self.empty_arr_fields.insert((nom, prop.clone()));
                            }
                        }
                        if let Some(full_path) = obj_path.extend(prop.clone()) {
                            let prop_narrow_ty = match op {
                                AssignOp::Assign => val_ty,
                                AssignOp::AddAssign => {
                                    let cur_p = self.resolve_path_type(&full_path, env);
                                    self.infer_add_type(cur_p, widened)
                                }
                                AssignOp::OtherAssign => {
                                    let cur_p = self.resolve_path_type(&full_path, env);
                                    if self.store.as_bigint_domain(cur_p).is_some()
                                        && self.store.as_bigint_domain(val_ty).is_some()
                                    {
                                        TypeStore::BIGINT
                                    } else {
                                        TypeStore::NUMBER
                                    }
                                }
                            };
                            env.invalidate_path_children(&full_path);
                            if !matches!(self.store.get(prop_narrow_ty), Ty::Unknown | Ty::Error) {
                                env.narrow_path(full_path.clone(), prop_narrow_ty);
                                if self.options.trace_flow {
                                    let suffix = full_path.prop_suffix();
                                    self.trace_event(
                                        full_path.root_binding(),
                                        Some(expr_id),
                                        crate::trace::FlowEventKind::Narrow {
                                            condition: format!("assign ({suffix})")
                                                .into_boxed_str(),
                                        },
                                        prop_narrow_ty,
                                    );
                                }
                            } else {
                                env.invalidate_path_prefix(&full_path);
                            }
                        }
                    }
                }
                val_ty
            }
            AssignTarget::Index { object, index } => {
                if self.check_frozen_mutation(expr_id, object, "assign index", env) {
                    return TypeStore::NEVER;
                }
                let _ = self.infer_expr(object, env, None);
                let idx_ty = self.infer_expr(index, env, None);
                if let Expr::Ident { ref_id } = self.hir.exprs[object.0 as usize]
                    && let Some(b) = self.hir.references[ref_id.0 as usize].resolved
                {
                    let obj_ty = env.get_binding(b);
                    if matches!(self.store.get(obj_ty), Ty::Object(_)) {
                        let updated = match self.store.get(idx_ty).clone() {
                            Ty::StringLiteral(key) => {
                                self.store.merge_object_prop(obj_ty, &key, widened)
                            }
                            _ => {
                                let idx_covered = matches!(
                                    self.store.get(obj_ty),
                                    Ty::Object(o) if o.string_index.is_some_and(|si| self.store.is_assignable(val_ty, si))
                                );
                                if idx_covered {
                                    obj_ty
                                } else {
                                    self.store.set_object_index_sig(obj_ty, widened)
                                }
                            }
                        };
                        self.assign_binding_both(env, b, updated);
                    }
                }
                if let Some(alloc) = self.expr_alloc_id(object, env) {
                    self.bump_heap_rev(env, alloc);
                }
                val_ty
            }
            AssignTarget::Other => val_ty,
        }
    }
}
