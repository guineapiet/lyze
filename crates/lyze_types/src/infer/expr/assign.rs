use lyze_hir::{AssignOp, AssignTarget, BindingKind, Expr, ExprId};

use crate::ty::{PropTy, PropVisibility, Ty, TypeId, TypeStore};

use crate::infer::{FlowEnv, InferCtx, TypeDiagCode, lifecycle};

impl<'a> InferCtx<'a> {
    pub(super) fn check_readonly_write(
        &mut self,
        expr_id: ExprId,
        object: ExprId,
        prop: &str,
        obj_ty: TypeId,
    ) {
        let is_this = matches!(self.hir.exprs[object.0 as usize], Expr::This);
        let (is_readonly, owner_nom) = match self.store.get(obj_ty).clone() {
            Ty::Object(obj) => {
                if let Some(nom) = obj.nominal {
                    let mut cur = Some(nom);
                    let mut found = (false, None);
                    let mut steps = 0usize;
                    while let Some(nid) = cur {
                        if let Some(inst) = self.store.nominal_instance_ty(nid)
                            && let Ty::Object(o) = self.store.get(inst)
                            && let Some(p) = o.properties.iter().find(|p| &*p.name == prop)
                        {
                            found = (p.readonly, Some(nid));
                            break;
                        }
                        cur = self.store.nominal_parent(nid);
                        steps += 1;
                        if steps > 32 {
                            break;
                        }
                    }
                    if !found.0 && found.1.is_none() {
                        if let Some(p) = obj.properties.iter().find(|p| &*p.name == prop) {
                            (p.readonly, Some(nom))
                        } else {
                            (false, None)
                        }
                    } else {
                        found
                    }
                } else if let Some(p) = obj.properties.iter().find(|p| &*p.name == prop) {
                    (p.readonly, None)
                } else {
                    (false, None)
                }
            }
            _ => (false, None),
        };
        if !is_readonly {
            return;
        }
        if is_this && let Some(cur_nom) = self.current_class_nominal.last().copied() {
            if let Some(def_nom) = owner_nom {
                if self.store.is_nominal_subtype(cur_nom, def_nom) {
                    return;
                }
            } else {
                return;
            }
        }
        self.emit(
            TypeDiagCode::ReadonlyAssign,
            expr_id,
            format!("Cannot assign to `{prop}` because it is a read-only property"),
            None,
        );
    }

    pub(super) fn infer_assign(
        &mut self,
        expr_id: ExprId,
        target: AssignTarget,
        op: AssignOp,
        value: ExprId,
        env: &mut FlowEnv,
    ) -> TypeId {
        if let AssignTarget::Member { object, ref prop } = target
            && let Expr::Member {
                object: fn_obj,
                prop: ref proto_prop,
                ..
            } = self.hir.exprs[object.0 as usize].clone()
            && proto_prop.as_ref() == "prototype"
            && let Expr::Ident { ref_id } = self.hir.exprs[fn_obj.0 as usize]
            && let Some(fn_b) = self.hir.references[ref_id.0 as usize].resolved
            && let Expr::Function(func) = self.hir.exprs[value.0 as usize].clone()
        {
            let nom = self.ensure_fn_prototype_nominal(fn_b, env);
            let inst_ty = self
                .store
                .nominal_instance_ty(nom)
                .unwrap_or_else(|| self.store.open_object(Vec::new(), None, Some(nom)));
            self.this_stack.push(inst_ty);
            let m_ty = self.infer_function(&func, env, None, None);
            self.this_stack.pop();
            self.record_expr(value, m_ty);
            let updated = self.store.merge_object_prop(inst_ty, prop, m_ty);
            self.store.set_nominal_instance_ty(nom, updated);
            self.set_fn_prototype_ty(fn_b, updated, env);
            return m_ty;
        }

        let is_on_handler = matches!(
            &target,
            AssignTarget::Member { prop, .. } if lifecycle::is_event_handler_prop(prop)
        );
        let val_ty = if is_on_handler
            && let Expr::Function(func) = self.hir.exprs[value.0 as usize].clone()
        {
            let ty = self.infer_entrypoint_function(&func, env);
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
            self.infer_expr(value, env, None)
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
                        AssignOp::Assign => val_ty,
                        AssignOp::AddAssign => {
                            let cur = env.get_binding(b);
                            self.infer_add_type(cur, widened)
                        }
                        AssignOp::OtherAssign => TypeStore::NUMBER,
                    };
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
                            let alloc = env.heap.alloc(fact);
                            env.heap.set_binding_alloc(b, Some(alloc));
                        } else if let Some(src_alloc) = self.expr_alloc_id(value, env) {
                            env.heap.set_binding_alloc(b, Some(src_alloc));
                        } else {
                            env.heap.set_binding_alloc(b, None);
                        }
                        self.capture_predicate_alias(b, value, env);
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
                if prop.as_ref() == "exports"
                    && let Expr::Ident { ref_id } = self.hir.exprs[object.0 as usize]
                    && self.hir.references[ref_id.0 as usize].resolved.is_none()
                    && self.hir.references[ref_id.0 as usize].name.as_ref() == "module"
                {
                    self.cjs_default_export = Some(val_ty);
                    match self.hir.exprs[value.0 as usize].clone() {
                        Expr::Ident { ref_id: v_ref } => {
                            if let Some(b) = self.hir.references[v_ref.0 as usize].resolved {
                                self.cjs_default_export_binding = Some(b);
                            }
                        }
                        Expr::Object(props) => {
                            for p in props {
                                if let lyze_hir::ObjectProp::Prop { key, value: v_expr } = p
                                    && let Expr::Ident { ref_id: v_ref } =
                                        self.hir.exprs[v_expr.0 as usize]
                                    && let Some(b) = self.hir.references[v_ref.0 as usize].resolved
                                {
                                    self.cjs_named_export_bindings.insert(key, b);
                                }
                            }
                        }
                        _ => {}
                    }
                    if let Ty::Object(obj) = self.store.get(val_ty).clone() {
                        for p in obj.properties {
                            self.cjs_named_exports.insert(p.name, p.ty);
                        }
                    }
                    return val_ty;
                }
                if let Expr::Member {
                    object: mod_obj,
                    prop: ref exp_prop,
                    ..
                } = self.hir.exprs[object.0 as usize].clone()
                    && exp_prop.as_ref() == "exports"
                    && let Expr::Ident { ref_id } = self.hir.exprs[mod_obj.0 as usize]
                    && self.hir.references[ref_id.0 as usize].resolved.is_none()
                    && self.hir.references[ref_id.0 as usize].name.as_ref() == "module"
                {
                    if let Expr::Ident { ref_id: v_ref } = self.hir.exprs[value.0 as usize]
                        && let Some(b) = self.hir.references[v_ref.0 as usize].resolved
                    {
                        self.cjs_named_export_bindings.insert(prop.clone(), b);
                    }
                    self.cjs_named_exports.insert(prop, val_ty);
                    return val_ty;
                }
                if let Expr::Ident { ref_id } = self.hir.exprs[object.0 as usize]
                    && self.hir.references[ref_id.0 as usize].resolved.is_none()
                    && self.hir.references[ref_id.0 as usize].name.as_ref() == "exports"
                {
                    if let Expr::Ident { ref_id: v_ref } = self.hir.exprs[value.0 as usize]
                        && let Some(b) = self.hir.references[v_ref.0 as usize].resolved
                    {
                        self.cjs_named_export_bindings.insert(prop.clone(), b);
                    }
                    self.cjs_named_exports.insert(prop, val_ty);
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
                        if let Some(crate::heap::HeapFact::Shape(sf)) = env.heap.get_mut(alloc) {
                            sf.set_prop(prop.clone(), widened);
                        }
                        self.bump_heap_rev(env, alloc);
                    }
                    let obj_ty = env.get_binding(b);
                    self.check_member_visibility(expr_id, obj_ty, &prop);
                    self.check_readonly_write(expr_id, object, &prop, obj_ty);
                    match self.store.get(obj_ty).clone() {
                        Ty::Object(obj) => {
                            let is_open_local = obj.open && obj.nominal.is_none();
                            let merged = self.store.merge_object_prop(obj_ty, &prop, widened);
                            if is_open_local {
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
                        _ => {}
                    }
                    env.member_narrowings.remove(&(b, prop));
                } else {
                    let obj_ty = self.infer_expr(object, env, None);
                    self.check_member_visibility(expr_id, obj_ty, &prop);
                    self.check_readonly_write(expr_id, object, &prop, obj_ty);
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
                            _ => self.store.set_object_index_sig(obj_ty, widened),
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
