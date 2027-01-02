use lyze_hir::{CallArg, Expr, ExprId};

use crate::builtins::lookup_member_on_type;
use crate::heap::HeapFact;
use crate::ty::{Ty, TypeId, TypeStore};

use crate::infer::{FlowEnv, InferCtx, TypeDiagCode};

pub(super) struct MethodTarget<'a> {
    pub callee: ExprId,
    pub receiver: ExprId,
    pub recv_ty: TypeId,
    pub prop: &'a str,
}

impl<'a> InferCtx<'a> {
    pub(super) fn unpack_spread_elem(&mut self, ty: TypeId) -> TypeId {
        self.store
            .iterable_elem_ty(ty)
            .unwrap_or(TypeStore::DYNAMIC_UNRESOLVED)
    }

    fn infer_descriptor_with_this(
        &mut self,
        desc_expr: ExprId,
        target_ty: TypeId,
        env: &mut FlowEnv,
    ) -> Option<(TypeId, bool)> {
        if let Expr::Object(props) = self.hir.exprs[desc_expr.0 as usize].clone() {
            let mut val_ty: Option<TypeId> = None;
            let mut has_get = false;
            let mut has_set = false;
            let mut writable: Option<bool> = None;
            for p in props {
                if let lyze_hir::ObjectProp::Prop { key, value } = p {
                    if matches!(key.as_ref(), "get" | "set" | "value")
                        && let Expr::Function(func) = self.hir.exprs[value.0 as usize].clone()
                    {
                        self.this_stack.push(target_ty);
                        let ft = self.infer_method(&func, env, None);
                        self.this_stack.pop();
                        let rt = self.record_expr(value, ft);
                        match key.as_ref() {
                            "value" => val_ty = Some(rt),
                            "get" => {
                                has_get = true;
                                if let Ty::Callable(c) = self.store.get(rt)
                                    && let Some(sig) = c.call_sigs.first()
                                {
                                    val_ty = Some(sig.ret);
                                }
                            }
                            "set" => has_set = true,
                            _ => {}
                        }
                    } else {
                        let vt = self.infer_expr(value, env, None);
                        match key.as_ref() {
                            "value" => val_ty = Some(self.store.widen_union_literals(vt)),
                            "get" => {
                                has_get = true;
                                if let Ty::Callable(c) = self.store.get(vt)
                                    && let Some(sig) = c.call_sigs.first()
                                {
                                    val_ty = Some(sig.ret);
                                }
                            }
                            "set" => has_set = true,
                            "writable" => {
                                if let Expr::Bool(b) = self.hir.exprs[value.0 as usize] {
                                    writable = Some(b);
                                }
                            }
                            _ => {}
                        }
                    }
                }
            }
            self.record_expr(desc_expr, TypeStore::DYNAMIC_OPEN_PROP);
            let readonly = if has_get {
                !has_set
            } else {
                writable != Some(true)
            };
            Some((val_ty.unwrap_or(TypeStore::DYNAMIC_UNRESOLVED), readonly))
        } else {
            let _ = self.infer_expr(desc_expr, env, None);
            None
        }
    }

    fn apply_defined_prop_to_target(
        &mut self,
        target_expr: ExprId,
        target_ty: TypeId,
        key: &str,
        prop_ty: TypeId,
        readonly: bool,
        env: &mut FlowEnv,
    ) -> TypeId {
        if matches!(self.hir.exprs[target_expr.0 as usize], Expr::This)
            && let Some(nom) = self.current_class_nominal.last().copied().or_else(|| {
                match self.store.get(target_ty) {
                    Ty::Object(o) => o.nominal,
                    _ => None,
                }
            })
            && let Some(inst_ty) = self.store.nominal_instance_ty(nom)
            && let Ty::Object(mut obj) = self.store.get(inst_ty).clone()
        {
            if let Some(p) = obj.properties.iter_mut().find(|p| p.name.as_ref() == key) {
                p.ty = prop_ty;
                p.optional = false;
                p.readonly = readonly;
            } else {
                obj.properties.push(crate::ty::PropTy {
                    name: Box::from(key),
                    ty: prop_ty,
                    optional: false,
                    readonly,
                    visibility: crate::ty::PropVisibility::Public,
                });
            }
            let updated = self.store.intern(Ty::Object(obj));
            self.store.set_nominal_instance_ty(nom, updated);
            if let Some(slot) = self.this_stack.last_mut() {
                *slot = updated;
            }
            return updated;
        }
        if let Expr::Member {
            object: fn_obj,
            prop: proto_prop,
            ..
        } = self.hir.exprs[target_expr.0 as usize].clone()
            && proto_prop.as_ref() == "prototype"
            && let Expr::Ident { ref_id } = self.hir.exprs[fn_obj.0 as usize]
            && let Some(fn_b) = self.hir.references[ref_id.0 as usize].resolved
        {
            let nom = self.ensure_fn_prototype_nominal(fn_b, env);
            let inst_ty = self
                .store
                .nominal_instance_ty(nom)
                .unwrap_or_else(|| self.store.open_object(Vec::new(), None, Some(nom)));
            if let Ty::Object(mut obj) = self.store.get(inst_ty).clone() {
                if let Some(p) = obj.properties.iter_mut().find(|p| p.name.as_ref() == key) {
                    p.ty = prop_ty;
                    p.optional = false;
                    p.readonly = readonly;
                } else {
                    obj.properties.push(crate::ty::PropTy {
                        name: Box::from(key),
                        ty: prop_ty,
                        optional: false,
                        readonly,
                        visibility: crate::ty::PropVisibility::Public,
                    });
                }
                let updated = self.store.intern(Ty::Object(obj));
                self.store.set_nominal_instance_ty(nom, updated);
                self.set_fn_prototype_ty(fn_b, updated, env);
                return updated;
            }
        }
        if let Expr::Ident { ref_id } = self.hir.exprs[target_expr.0 as usize]
            && let Some(b) = self.hir.references[ref_id.0 as usize].resolved
            && let Ty::Object(mut obj) = self.store.get(target_ty).clone()
        {
            if let Some(p) = obj.properties.iter_mut().find(|p| p.name.as_ref() == key) {
                p.ty = prop_ty;
                p.optional = false;
                p.readonly = readonly;
            } else {
                obj.properties.push(crate::ty::PropTy {
                    name: Box::from(key),
                    ty: prop_ty,
                    optional: false,
                    readonly,
                    visibility: crate::ty::PropVisibility::Public,
                });
            }
            let updated = self.store.intern(Ty::Object(obj));
            self.define_binding_both(env, b, updated);
            self.record_expr(target_expr, updated);
            return updated;
        }
        target_ty
    }

    pub(super) fn try_infer_special_method(
        &mut self,
        expr_id: ExprId,
        target: MethodTarget<'_>,
        args: &[CallArg],
        env: &mut FlowEnv,
        contextual: Option<TypeId>,
    ) -> Option<TypeId> {
        let MethodTarget {
            callee,
            receiver,
            recv_ty,
            prop,
        } = target;
        let has_spread = args.iter().any(|a| a.is_spread());
        let arg_ids: Vec<ExprId> = args.iter().map(|a| a.expr_id()).collect();
        if prop == "bind"
            && let Ty::Callable(mut c) = self.store.get(recv_ty).clone()
        {
            for &arg in &arg_ids {
                let _ = self.infer_expr(arg, env, None);
            }
            for sig in &mut c.call_sigs {
                sig.this_ty = None;
            }
            return Some(self.store.callable(c));
        }
        if prop == "addEventListener" && arg_ids.len() >= 2 {
            let ev_arg = arg_ids[0];
            let listener_arg = arg_ids[1];
            let ev_ty_arg = self.infer_expr(ev_arg, env, None);
            let event_iface = match &self.hir.exprs[ev_arg.0 as usize] {
                Expr::Str(name) => Some(dom_event_interface_name(name)),
                _ => match self.store.get(ev_ty_arg) {
                    Ty::StringLiteral(name) => Some(dom_event_interface_name(name)),
                    _ => None,
                },
            };
            if let Some(iface) = event_iface {
                let base_ev = crate::stdlib_bridge::ensure_stdlib_nominal(&mut self.store, iface);
                let ev_obj_ty = self.specialize_dom_event_for_receiver(recv_ty, base_ev);
                let listener_sig = crate::ty::FnSig::simple(
                    vec![crate::ty::ParamTy {
                        name: "event".into(),
                        ty: ev_obj_ty,
                        optional: false,
                    }],
                    None,
                    TypeStore::VOID,
                );
                let listener_fn_ty = self.store.function(listener_sig);
                let handle_ev_obj = self.store.object(vec![crate::ty::PropTy {
                    name: "handleEvent".into(),
                    ty: listener_fn_ty,
                    optional: false,
                    readonly: false,
                    visibility: crate::ty::PropVisibility::Public,
                }]);
                let ctx_listener = match self.hir.exprs[listener_arg.0 as usize] {
                    Expr::Object(_) => handle_ev_obj,
                    _ => listener_fn_ty,
                };
                let mut arg_env = env.clone();
                self.narrow_optional_callee_bases(callee, &mut arg_env);
                if let Expr::Function(func) = self.hir.exprs[listener_arg.0 as usize].clone() {
                    let sig = crate::ty::FnSig::simple(
                        vec![crate::ty::ParamTy {
                            name: "event".into(),
                            ty: ev_obj_ty,
                            optional: false,
                        }],
                        None,
                        TypeStore::VOID,
                    );
                    let ty = self.infer_deferred_callback(
                        listener_arg,
                        &func,
                        &arg_env,
                        Some(&sig),
                        true,
                    );
                    self.record_expr(listener_arg, ty);
                } else {
                    let _ = self.infer_expr(listener_arg, &mut arg_env, Some(ctx_listener));
                }
                for &extra in arg_ids.iter().skip(2) {
                    let _ = self.infer_expr(extra, &mut arg_env, None);
                }
                return Some(TypeStore::VOID);
            }
        }
        if prop == "assign"
            && let Expr::Ident { ref_id } = self.hir.exprs[receiver.0 as usize]
            && self.hir.references[ref_id.0 as usize].name.as_ref() == "Object"
            && let Some(&arg0) = arg_ids.first()
            && let Expr::Member {
                object: fn_obj,
                prop: proto_prop,
                ..
            } = self.hir.exprs[arg0.0 as usize].clone()
            && proto_prop.as_ref() == "prototype"
            && let Expr::Ident { ref_id: fn_ref } = self.hir.exprs[fn_obj.0 as usize]
            && let Some(fn_b) = self.hir.references[fn_ref.0 as usize].resolved
        {
            let nom = self.ensure_fn_prototype_nominal(fn_b, env);
            let mut inst_ty = self
                .store
                .nominal_instance_ty(nom)
                .unwrap_or_else(|| self.store.open_object(Vec::new(), None, Some(nom)));
            for &src in arg_ids.iter().skip(1) {
                let src_ty = if let Expr::Object(props) = self.hir.exprs[src.0 as usize].clone() {
                    let mut out_props = Vec::new();
                    for p in props {
                        if let lyze_hir::ObjectProp::Prop { key, value } = p {
                            let val_ty = if let Expr::Function(func) =
                                self.hir.exprs[value.0 as usize].clone()
                            {
                                self.this_stack.push(inst_ty);
                                let ft = self.infer_function(&func, env, None, None);
                                self.this_stack.pop();
                                self.record_expr(value, ft)
                            } else {
                                self.infer_expr(value, env, None)
                            };
                            let widened = self.store.widen_union_literals(val_ty);
                            out_props.push(crate::ty::PropTy {
                                name: key,
                                ty: widened,
                                optional: false,
                                readonly: false,
                                visibility: crate::ty::PropVisibility::Public,
                            });
                        }
                    }
                    self.store.object(out_props)
                } else {
                    self.infer_expr(src, env, None)
                };
                if let Ty::Object(src_obj) = self.store.get(src_ty).clone() {
                    for p in src_obj.properties {
                        inst_ty = self.store.merge_object_prop(inst_ty, &p.name, p.ty);
                    }
                }
            }
            self.store.set_nominal_instance_ty(nom, inst_ty);
            self.set_fn_prototype_ty(fn_b, inst_ty, env);
            self.record_expr(arg0, inst_ty);
            return Some(inst_ty);
        }
        if matches!(prop, "defineProperty" | "defineProperties")
            && let Expr::Ident { ref_id } = self.hir.exprs[receiver.0 as usize]
            && self.hir.references[ref_id.0 as usize].name.as_ref() == "Object"
            && let Some(&target_expr) = arg_ids.first()
        {
            let mut target_ty = self.infer_expr(target_expr, env, None);
            if prop == "defineProperty"
                && let (Some(&key_expr), Some(&desc_expr)) = (arg_ids.get(1), arg_ids.get(2))
            {
                let key_ty = self.infer_expr(key_expr, env, None);
                if let Some((prop_ty, readonly)) =
                    self.infer_descriptor_with_this(desc_expr, target_ty, env)
                    && let Ty::StringLiteral(key_name) = self.store.get(key_ty).clone()
                {
                    target_ty = self.apply_defined_prop_to_target(
                        target_expr,
                        target_ty,
                        &key_name,
                        prop_ty,
                        readonly,
                        env,
                    );
                }
                return Some(target_ty);
            }
            if prop == "defineProperties"
                && let Some(&map_expr) = arg_ids.get(1)
            {
                if let Expr::Object(entries) = self.hir.exprs[map_expr.0 as usize].clone() {
                    for p in entries {
                        if let lyze_hir::ObjectProp::Prop { key, value } = p
                            && let Some((prop_ty, readonly)) =
                                self.infer_descriptor_with_this(value, target_ty, env)
                        {
                            target_ty = self.apply_defined_prop_to_target(
                                target_expr,
                                target_ty,
                                &key,
                                prop_ty,
                                readonly,
                                env,
                            );
                        }
                    }
                    self.record_expr(map_expr, TypeStore::DYNAMIC_OPEN_PROP);
                } else {
                    let _ = self.infer_expr(map_expr, env, None);
                }
                return Some(target_ty);
            }
        }
        if matches!(prop, "push" | "unshift")
            && let Expr::Ident { ref_id } = self.hir.exprs[receiver.0 as usize]
            && let Some(b) = self.hir.references[ref_id.0 as usize].resolved
        {
            if self.empty_arr_bindings.contains_key(&b) {
                if self.check_frozen_mutation(expr_id, receiver, prop, env) {
                    return Some(TypeStore::NEVER);
                }
                let mut added = Vec::new();
                for &arg in args {
                    let raw = self.infer_expr(arg.expr_id(), env, None);
                    let at = if arg.is_spread() {
                        self.unpack_spread_elem(raw)
                    } else {
                        raw
                    };
                    added.push(self.store.widen_union_literals(at));
                }
                let merged_elem = if let Some(elems) = self.empty_arr_bindings.get_mut(&b) {
                    elems.extend(added);
                    let snapshot = elems.clone();
                    self.store.union(snapshot)
                } else {
                    TypeStore::NEVER
                };
                let new_arr = self.store.array(merged_elem);
                self.define_binding_both(env, b, new_arr);
                self.record_expr(receiver, new_arr);
                if let Some(alloc) = env.heap.binding_alloc(b) {
                    if let Some(HeapFact::Array(af)) = env.heap_mut().get_mut(alloc) {
                        if has_spread {
                            af.invalidate_len();
                        } else {
                            af.push(args.len());
                        }
                    }
                    self.bump_heap_rev(env, alloc);
                }
                if let Some(mty) = lookup_member_on_type(&mut self.store, new_arr, prop) {
                    self.record_expr(callee, mty);
                }
                return Some(TypeStore::NUMBER);
            }
            if let Ty::Array(elem_ty) = self.store.get(recv_ty).clone() {
                if self.check_frozen_mutation(expr_id, receiver, prop, env) {
                    return Some(TypeStore::NEVER);
                }
                let has_type_ann = self.jsdoc_map.get(&b).is_some_and(|j| j.type_ann.is_some())
                    || self.annotated_var_types.contains_key(&b);
                let elem_ctx = (has_type_ann
                    && !matches!(
                        self.store.get(elem_ty),
                        Ty::Never | Ty::Unknown | Ty::Dynamic(_)
                    ))
                .then_some(elem_ty);
                let mut widened_args = Vec::with_capacity(args.len());
                for &arg in args {
                    let raw = self.infer_expr(arg.expr_id(), env, elem_ctx);
                    let at = if arg.is_spread() {
                        self.unpack_spread_elem(raw)
                    } else {
                        raw
                    };
                    if has_type_ann {
                        if !self.store.is_assignable(at, elem_ty) {
                            self.emit(
                                TypeDiagCode::TypeMismatch,
                                arg.expr_id(),
                                format!(
                                    "Argument of type `{}` is not assignable to parameter of type `{}`",
                                    self.store.display(at),
                                    self.store.display(elem_ty)
                                ),
                                None,
                            );
                        }
                    } else {
                        widened_args.push(self.store.widen_union_literals(at));
                    }
                }
                let mut final_arr = recv_ty;
                if !has_type_ann && !widened_args.is_empty() {
                    let mut elems = Vec::with_capacity(widened_args.len() + 1);
                    elems.push(elem_ty);
                    elems.extend(widened_args);
                    let merged_elem = self.store.union(elems);
                    if merged_elem != elem_ty {
                        final_arr = self.store.array(merged_elem);
                        self.define_binding_both(env, b, final_arr);
                        self.record_expr(receiver, final_arr);
                    }
                }
                if let Some(alloc) = env.heap.binding_alloc(b) {
                    if let Some(HeapFact::Array(af)) = env.heap_mut().get_mut(alloc) {
                        if has_spread {
                            af.invalidate_len();
                        } else {
                            af.push(args.len());
                        }
                    }
                    self.bump_heap_rev(env, alloc);
                }
                if let Some(mty) = lookup_member_on_type(&mut self.store, final_arr, prop) {
                    self.record_expr(callee, mty);
                }
                return Some(TypeStore::NUMBER);
            }
        }
        let is_upgradeable_empty_arr_prop = if matches!(prop, "push" | "unshift" | "splice")
            && matches!(self.store.get(recv_ty), Ty::Array(e) if *e == TypeStore::NEVER || *e == TypeStore::DYNAMIC_UNRESOLVED)
            && let Expr::Member {
                object,
                prop: mprop,
                ..
            } = &self.hir.exprs[receiver.0 as usize]
        {
            if matches!(self.hir.exprs[object.0 as usize], Expr::This)
                && let Some(&nom) = self.current_class_nominal.last()
            {
                self.empty_arr_fields.contains(&(nom, mprop.clone()))
            } else if let Expr::Ident { ref_id } = self.hir.exprs[object.0 as usize]
                && let Some(b) = self.hir.references[ref_id.0 as usize].resolved
            {
                self.empty_arr_obj_props.contains(&(b, mprop.clone()))
            } else {
                false
            }
        } else {
            false
        };
        if matches!(prop, "push" | "unshift" | "splice")
            && (matches!(self.store.get(recv_ty), Ty::Array(e) if *e == TypeStore::NEVER)
                || is_upgradeable_empty_arr_prop)
        {
            let is_splice = prop == "splice";
            let item_start = if is_splice { 2 } else { 0 };
            if !is_splice || args.len() > 2 {
                let is_annotated = if let Expr::Ident { ref_id } =
                    self.hir.exprs[receiver.0 as usize]
                    && let Some(b) = self.hir.references[ref_id.0 as usize].resolved
                {
                    self.jsdoc_map.get(&b).is_some_and(|j| j.type_ann.is_some())
                } else {
                    false
                };
                if !is_annotated {
                    if self.check_frozen_mutation(expr_id, receiver, prop, env) {
                        return Some(TypeStore::NEVER);
                    }
                    for arg in args.iter().take(item_start) {
                        let _ = self.infer_expr(arg.expr_id(), env, None);
                    }
                    let mut added = Vec::new();
                    for &arg in args.iter().skip(item_start) {
                        let raw = self.infer_expr(arg.expr_id(), env, None);
                        let at = if arg.is_spread() {
                            self.unpack_spread_elem(raw)
                        } else {
                            raw
                        };
                        added.push(self.store.widen_union_literals(at));
                    }
                    if !added.is_empty() {
                        let merged_elem = self.store.union(added);
                        let new_arr = self.store.array(merged_elem);
                        if let Expr::Ident { ref_id } = self.hir.exprs[receiver.0 as usize]
                            && let Some(b) = self.hir.references[ref_id.0 as usize].resolved
                        {
                            self.define_binding_both(env, b, new_arr);
                        } else if let Expr::Member {
                            object,
                            prop: mprop,
                            ..
                        } = self.hir.exprs[receiver.0 as usize].clone()
                        {
                            if matches!(self.hir.exprs[object.0 as usize], Expr::This)
                                && let Some(&nom) = self.current_class_nominal.last()
                                && let Some(inst_ty) = self.store.nominal_instance_ty(nom)
                                && let Ty::Object(mut obj) = self.store.get(inst_ty).clone()
                                && let Some(p) = obj.properties.iter_mut().find(|p| p.name == mprop)
                            {
                                let upgrade_ty = match self.store.get(p.ty).clone() {
                                    Ty::Array(e)
                                        if e == TypeStore::NEVER
                                            || e == TypeStore::DYNAMIC_UNRESOLVED =>
                                    {
                                        Some(new_arr)
                                    }
                                    Ty::Union(ms) => {
                                        let mut has_empty_arr = false;
                                        let mut rest = Vec::with_capacity(ms.len());
                                        for m in ms {
                                            if matches!(
                                                self.store.get(m),
                                                Ty::Array(e)
                                                    if *e == TypeStore::NEVER
                                                        || *e == TypeStore::DYNAMIC_UNRESOLVED
                                            ) {
                                                has_empty_arr = true;
                                            } else {
                                                rest.push(m);
                                            }
                                        }
                                        if has_empty_arr {
                                            rest.push(new_arr);
                                            Some(self.store.union(rest))
                                        } else {
                                            None
                                        }
                                    }
                                    _ => None,
                                };
                                if let Some(u_ty) = upgrade_ty {
                                    p.ty = u_ty;
                                    let updated = self.store.intern(Ty::Object(obj));
                                    self.store.set_nominal_instance_ty(nom, updated);
                                    if let Some(slot) = self.this_stack.last_mut() {
                                        *slot = updated;
                                    }
                                    self.empty_arr_fields.remove(&(nom, mprop));
                                }
                            } else if let Expr::Ident { ref_id } = self.hir.exprs[object.0 as usize]
                                && let Some(b) = self.hir.references[ref_id.0 as usize].resolved
                            {
                                let cur_b_ty = env.get_binding(b);
                                match self.store.get(cur_b_ty).clone() {
                                    Ty::Object(mut obj)
                                        if obj.nominal.is_none()
                                            && obj
                                                .properties
                                                .iter()
                                                .any(|p| {
                                                    p.name == mprop
                                                        && matches!(self.store.get(p.ty), Ty::Array(e) if *e == TypeStore::NEVER || *e == TypeStore::DYNAMIC_UNRESOLVED)
                                                }) =>
                                    {
                                        if let Some(p) =
                                            obj.properties.iter_mut().find(|p| p.name == mprop)
                                        {
                                            p.ty = new_arr;
                                        }
                                        let updated = self.store.intern(Ty::Object(obj));
                                        self.define_binding_both(env, b, updated);
                                        self.empty_arr_obj_props.remove(&(b, mprop));
                                    }
                                    Ty::Union(members)
                                        if members.len() <= 8
                                            && members.iter().all(|&m| {
                                                matches!(self.store.get(m), Ty::Object(o) if o.nominal.is_none())
                                            }) =>
                                    {
                                        let mut new_members = Vec::with_capacity(members.len());
                                        let mut changed = false;
                                        for m in members {
                                            if let Ty::Object(mut obj) = self.store.get(m).clone()
                                                && let Some(p) = obj
                                                    .properties
                                                    .iter_mut()
                                                    .find(|p| p.name == mprop)
                                            {
                                                let upgrade = match self.store.get(p.ty).clone() {
                                                    Ty::Array(e)
                                                        if e == TypeStore::NEVER
                                                            || e == TypeStore::DYNAMIC_UNRESOLVED =>
                                                    {
                                                        Some(new_arr)
                                                    }
                                                    Ty::Union(us)
                                                        if us.len() == 2
                                                            && us.iter().any(|&u| {
                                                                matches!(self.store.get(u), Ty::Null)
                                                            })
                                                            && us.iter().any(|&u| {
                                                                matches!(self.store.get(u), Ty::Array(e) if *e == TypeStore::NEVER || *e == TypeStore::DYNAMIC_UNRESOLVED)
                                                            }) =>
                                                    {
                                                        Some(self.store.union([new_arr, TypeStore::NULL]))
                                                    }
                                                    _ => None,
                                                };
                                                if let Some(u_ty) = upgrade {
                                                    p.ty = u_ty;
                                                    changed = true;
                                                }
                                                new_members.push(self.store.intern(Ty::Object(obj)));
                                            } else {
                                                new_members.push(m);
                                            }
                                        }
                                        if changed {
                                            let updated = self.store.union(new_members);
                                            self.assign_binding_both(env, b, updated);
                                            self.empty_arr_obj_props.remove(&(b, mprop));
                                        }
                                    }
                                    _ => {}
                                }
                            }
                            if let Some(recv_path) = self.extract_access_path(receiver) {
                                env.narrow_path(recv_path, new_arr);
                            }
                        }
                        self.record_expr(receiver, new_arr);
                        if let Some(mty) = lookup_member_on_type(&mut self.store, new_arr, prop) {
                            self.record_expr(callee, mty);
                        }
                        return Some(if is_splice {
                            new_arr
                        } else {
                            TypeStore::NUMBER
                        });
                    }
                }
            }
        }
        if let Some(heap_ret) = self.try_infer_heap_special_call(
            expr_id,
            callee,
            receiver,
            prop,
            arg_ids.as_slice(),
            env,
        ) {
            return Some(heap_ret);
        }

        self.try_infer_builtin_special_method(
            expr_id,
            target,
            args,
            arg_ids.as_slice(),
            env,
            contextual,
        )
    }

    pub(in crate::infer) fn narrow_optional_callee_bases(
        &mut self,
        callee: ExprId,
        env: &mut FlowEnv,
    ) {
        let mut cur = callee;
        let mut steps = 0usize;
        while steps < 16 {
            steps += 1;
            match self.hir.exprs[cur.0 as usize].clone() {
                Expr::Member {
                    object, optional, ..
                } => {
                    if optional && let Some(target) = self.extract_binding_or_member(object) {
                        let ty = self.get_target_type(&target, env);
                        let non_null = self.store.remove_nullish(ty);
                        if !matches!(self.store.get(non_null), Ty::Never) {
                            self.set_target_type(&target, non_null, env);
                        }
                    }
                    cur = object;
                }
                Expr::Call { callee: inner, .. } => {
                    cur = inner;
                }
                _ => break,
            }
        }
    }
}

fn dom_event_interface_name(event_name: &str) -> &'static str {
    match event_name {
        "keydown" | "keyup" | "keypress" => "KeyboardEvent",
        "pointerdown" | "pointermove" | "pointerup" | "pointercancel" | "pointerenter"
        | "pointerleave" | "pointerover" | "pointerout" | "gotpointercapture"
        | "lostpointercapture" => "PointerEvent",
        "click" | "dblclick" | "mousedown" | "mousemove" | "mouseup" | "mouseenter"
        | "mouseleave" | "mouseover" | "mouseout" | "contextmenu" => "MouseEvent",
        "wheel" => "WheelEvent",
        "input" | "beforeinput" => "InputEvent",
        "submit" => "SubmitEvent",
        "focus" | "blur" | "focusin" | "focusout" => "FocusEvent",
        "drag" | "dragstart" | "dragover" | "dragenter" | "dragleave" | "dragend" | "drop" => {
            "DragEvent"
        }
        "touchstart" | "touchmove" | "touchend" | "touchcancel" => "TouchEvent",
        "message" | "messageerror" => "MessageEvent",
        "error" => "ErrorEvent",
        "pagehide" | "pageshow" => "PageTransitionEvent",
        "resize" => "UIEvent",
        _ => "Event",
    }
}
