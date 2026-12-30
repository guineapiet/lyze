use lyze_hir::{AssignOp, AssignTarget, BindingKind, Expr, ExprId};

use crate::ty::{PropTy, PropVisibility, Ty, TypeId, TypeStore};

use crate::infer::flow::AccessRoot;
use crate::infer::{FlowEnv, InferCtx, TypeDiagCode, lifecycle};

impl<'a> InferCtx<'a> {
    pub(super) fn check_readonly_write(
        &mut self,
        expr_id: ExprId,
        object: ExprId,
        prop: &str,
        obj_ty: TypeId,
        env: &FlowEnv,
    ) {
        let is_this = match &self.hir.exprs[object.0 as usize] {
            Expr::This => true,
            Expr::Ident { ref_id } => self.hir.references[ref_id.0 as usize]
                .resolved
                .and_then(|b| env.resolve_path_alias(b))
                .is_some_and(|p| p.root == AccessRoot::This && p.props.is_empty()),
            _ => false,
        };
        let (is_readonly, owner_nom) = match self.store.get(obj_ty).clone() {
            Ty::Object(obj) => {
                if let Some(nom) = obj.nominal {
                    if self.store.is_lazy_namespace(nom) {
                        (self.store.lazy_namespace_has_prop(nom, prop), Some(nom))
                    } else {
                        let mut cur = Some(nom);
                        let mut found = (false, None);
                        let mut steps = 0usize;
                        while let Some(nid) = cur {
                            if let Some(inst) = self.store.hydrate_nominal(nid)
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
        if let AssignTarget::Member { object, ref prop } = target
            && prop.as_ref() == "prototype"
            && let Expr::Ident { ref_id } = self.hir.exprs[object.0 as usize]
            && let Some(fn_b) = self.hir.references[ref_id.0 as usize].resolved
            && let Expr::Object(props) = self.hir.exprs[value.0 as usize].clone()
        {
            let nom = self.ensure_fn_prototype_nominal(fn_b, env);
            let mut inst_ty = self
                .store
                .nominal_instance_ty(nom)
                .unwrap_or_else(|| self.store.open_object(Vec::new(), None, Some(nom)));
            if let Some(ctor_fn) = self
                .lifecycle_frames
                .iter()
                .rev()
                .find_map(|f| f.fn_decls.get(&fn_b).cloned())
            {
                let harvested = self.harvest_fn_this_props(&ctor_fn);
                for prop in &harvested {
                    inst_ty =
                        self.store
                            .merge_object_prop(inst_ty, prop, TypeStore::DYNAMIC_OPEN_PROP);
                }
                self.store.set_nominal_instance_ty(nom, inst_ty);
            }
            let mut deferred_fns = Vec::new();
            for p in props {
                if let lyze_hir::ObjectProp::Prop { key, value: pv } = p {
                    if matches!(self.hir.exprs[pv.0 as usize], Expr::Function(_)) {
                        deferred_fns.push((key, pv));
                    } else {
                        let val_ty = self.infer_expr(pv, env, None);
                        let widened = self.store.widen_union_literals(val_ty);
                        let keep_ctor_non_null = !self.options.strict
                            && matches!(self.store.get(widened), Ty::Null | Ty::Undefined)
                            && matches!(
                                self.store.get(inst_ty),
                                Ty::Object(obj)
                                    if obj.properties.iter().any(|ep| {
                                        ep.name == key
                                            && ep.ty != TypeStore::UNKNOWN
                                            && !self.store.is_nullable(ep.ty)
                                    })
                            );
                        if !keep_ctor_non_null {
                            inst_ty = self.store.merge_object_prop(inst_ty, &key, widened);
                        }
                    }
                }
            }
            for (key, pv) in deferred_fns {
                if let Expr::Function(func) = self.hir.exprs[pv.0 as usize].clone() {
                    self.this_stack.push(inst_ty);
                    let ft = self.infer_function(&func, env, None, None);
                    self.this_stack.pop();
                    let val_ty = self.record_expr(pv, ft);
                    let widened = self.store.widen_union_literals(val_ty);
                    inst_ty = self.store.merge_object_prop(inst_ty, &key, widened);
                }
            }
            self.store.set_nominal_instance_ty(nom, inst_ty);
            self.set_fn_prototype_ty(fn_b, inst_ty, env);
            self.record_expr(value, inst_ty);
            return inst_ty;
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
                        if let Some(crate::heap::HeapFact::Shape(sf)) =
                            env.heap_mut().get_mut(alloc)
                        {
                            sf.set_prop(prop.clone(), widened);
                        }
                        self.bump_heap_rev(env, alloc);
                    }
                    let obj_ty = env.get_binding(b);
                    self.check_member_visibility(expr_id, obj_ty, &prop);
                    self.check_readonly_write(expr_id, object, &prop, obj_ty, env);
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
                            let merged = if is_non_nominal_placeholder_upgrade {
                                let mut upgraded = obj.clone();
                                if let Some(p) = upgraded.properties.iter_mut().find(|p| p.name == prop) {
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
                            for m in members {
                                let updated_m = self.store.merge_object_prop(m, &prop, widened);
                                if updated_m != m {
                                    changed = true;
                                }
                                new_members.push(updated_m);
                            }
                            if changed {
                                let updated = self.store.union(new_members);
                                if updated != obj_ty {
                                    if matches!(
                                        self.hir.bindings[b.0 as usize].kind,
                                        lyze_hir::BindingKind::Const
                                    ) {
                                        self.define_binding_both(env, b, updated);
                                        self.record_expr(object, updated);
                                    } else {
                                        self.assign_binding_both(env, b, updated);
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
                    let obj_ty = self.infer_expr(object, env, None);
                    self.check_member_visibility(expr_id, obj_ty, &prop);
                    self.check_readonly_write(expr_id, object, &prop, obj_ty, env);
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
