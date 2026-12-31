use lyze_hir::{Expr, ExprId};

use crate::infer::flow::AccessRoot;
use crate::infer::{FlowEnv, InferCtx, TypeDiagCode};
use crate::ty::{Ty, TypeId, TypeStore};

impl<'a> InferCtx<'a> {
    pub(in crate::infer::expr) fn check_readonly_write(
        &mut self,
        expr_id: ExprId,
        object: ExprId,
        prop: &str,
        obj_ty: TypeId,
        env: &FlowEnv,
    ) -> bool {
        let is_this = match &self.hir.exprs[object.0 as usize] {
            Expr::This => true,
            Expr::Ident { ref_id } => self.hir.references[ref_id.0 as usize]
                .resolved
                .and_then(|b| env.resolve_path_alias(b))
                .is_some_and(|p| p.root == AccessRoot::This && p.props.is_empty()),
            _ => false,
        };
        let (is_frozen, is_readonly, owner_nom) = match self.store.get(obj_ty).clone() {
            Ty::Object(obj) => {
                if obj.frozen {
                    (true, true, obj.nominal)
                } else if let Some(nom) = obj.nominal {
                    if self.store.is_lazy_namespace(nom) {
                        (
                            false,
                            self.store.lazy_namespace_has_prop(nom, prop),
                            Some(nom),
                        )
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
                                (false, p.readonly, Some(nom))
                            } else {
                                (false, false, None)
                            }
                        } else {
                            (false, found.0, found.1)
                        }
                    }
                } else if let Some(p) = obj.properties.iter().find(|p| &*p.name == prop) {
                    (false, p.readonly, None)
                } else {
                    (false, false, None)
                }
            }
            _ => (false, false, None),
        };
        if !is_frozen && !is_readonly {
            return false;
        }
        if is_frozen {
            let has_prop = matches!(
                self.store.get(obj_ty),
                Ty::Object(o) if o.properties.iter().any(|p| &*p.name == prop)
            );
            let msg = if has_prop {
                format!("Cannot assign to `{prop}` because it is a read-only property")
            } else {
                format!("Cannot add property `{prop}`, object is not extensible")
            };
            self.emit(TypeDiagCode::ReadonlyAssign, expr_id, msg, None);
            return true;
        }
        if is_this && let Some(cur_nom) = self.current_class_nominal.last().copied() {
            if let Some(def_nom) = owner_nom {
                if self.store.is_nominal_subtype(cur_nom, def_nom) {
                    return false;
                }
            } else {
                return false;
            }
        }
        self.emit(
            TypeDiagCode::ReadonlyAssign,
            expr_id,
            format!("Cannot assign to `{prop}` because it is a read-only property"),
            None,
        );
        true
    }

    pub(super) fn try_infer_proto_fn_assign(
        &mut self,
        expr_id: ExprId,
        object: ExprId,
        prop: &str,
        value: ExprId,
        env: &mut FlowEnv,
    ) -> Option<TypeId> {
        if let Expr::Member {
            object: fn_obj,
            prop: proto_prop,
            ..
        } = self.hir.exprs[object.0 as usize].clone()
            && proto_prop.as_ref() == "prototype"
            && let Expr::Ident { ref_id } = self.hir.exprs[fn_obj.0 as usize]
            && let Some(fn_b) = self.hir.references[ref_id.0 as usize].resolved
            && let Expr::Function(func) = self.hir.exprs[value.0 as usize].clone()
        {
            if self.is_fn_in_any_frame(fn_b) {
                self.infer_frame_fn_decl(fn_b, env, false);
            }
            let nom = self.ensure_fn_prototype_nominal(fn_b, env);
            let inst_ty = self
                .store
                .nominal_instance_ty(nom)
                .unwrap_or_else(|| self.store.open_object(Vec::new(), None, Some(nom)));
            let jsdoc = self
                .expr_jsdoc
                .get(&value)
                .or_else(|| self.expr_jsdoc.get(&expr_id))
                .copied();
            self.this_stack.push(inst_ty);
            let m_ty = self.infer_method(&func, env, jsdoc);
            self.this_stack.pop();
            self.record_expr(value, m_ty);
            let updated = self.store.merge_object_prop(inst_ty, prop, m_ty);
            self.store.set_nominal_instance_ty(nom, updated);
            self.set_fn_prototype_ty(fn_b, updated, env);
            return Some(m_ty);
        }
        if prop == "prototype"
            && let Expr::Ident { ref_id } = self.hir.exprs[object.0 as usize]
            && let Some(fn_b) = self.hir.references[ref_id.0 as usize].resolved
            && let Expr::Object(props) = self.hir.exprs[value.0 as usize].clone()
        {
            if self.is_fn_in_any_frame(fn_b) {
                self.infer_frame_fn_decl(fn_b, env, false);
            }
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
                for hprop in &harvested {
                    inst_ty =
                        self.store
                            .merge_object_prop(inst_ty, hprop, TypeStore::DYNAMIC_OPEN_PROP);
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
                    let jsdoc = self.expr_jsdoc.get(&pv).copied();
                    self.this_stack.push(inst_ty);
                    let ft = self.infer_method(&func, env, jsdoc);
                    self.this_stack.pop();
                    let val_ty = self.record_expr(pv, ft);
                    let widened = self.store.widen_union_literals(val_ty);
                    inst_ty = self.store.merge_object_prop(inst_ty, &key, widened);
                }
            }
            self.store.set_nominal_instance_ty(nom, inst_ty);
            self.set_fn_prototype_ty(fn_b, inst_ty, env);
            self.record_expr(value, inst_ty);
            return Some(inst_ty);
        }
        None
    }

    pub(super) fn try_infer_cjs_export_assign(
        &mut self,
        object: ExprId,
        prop: &str,
        value: ExprId,
        val_ty: TypeId,
    ) -> bool {
        if prop == "exports"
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
                            && let Expr::Ident { ref_id: v_ref } = self.hir.exprs[v_expr.0 as usize]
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
            return true;
        }
        if let Expr::Member {
            object: mod_obj,
            prop: exp_prop,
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
                self.cjs_named_export_bindings.insert(Box::from(prop), b);
            }
            self.cjs_named_exports.insert(Box::from(prop), val_ty);
            return true;
        }
        if let Expr::Ident { ref_id } = self.hir.exprs[object.0 as usize]
            && self.hir.references[ref_id.0 as usize].resolved.is_none()
            && self.hir.references[ref_id.0 as usize].name.as_ref() == "exports"
        {
            if let Expr::Ident { ref_id: v_ref } = self.hir.exprs[value.0 as usize]
                && let Some(b) = self.hir.references[v_ref.0 as usize].resolved
            {
                self.cjs_named_export_bindings.insert(Box::from(prop), b);
            }
            self.cjs_named_exports.insert(Box::from(prop), val_ty);
            return true;
        }
        false
    }
}
