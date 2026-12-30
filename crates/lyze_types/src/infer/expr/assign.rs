use lyze_hir::{AssignOp, AssignTarget, Expr, ExprId};

use crate::ty::{Ty, TypeId, TypeStore};

use crate::infer::{FlowEnv, InferCtx, temporal};

impl<'a> InferCtx<'a> {
    pub(super) fn infer_assign(
        &mut self,
        expr_id: ExprId,
        target: AssignTarget,
        op: AssignOp,
        value: ExprId,
        env: &mut FlowEnv,
    ) -> TypeId {
        let is_on_handler = matches!(
            &target,
            AssignTarget::Member { prop, .. } if temporal::is_event_handler_prop(prop)
        );
        let val_ty = if is_on_handler
            && let Expr::Function(func) = self.hir.exprs[value.0 as usize].clone()
        {
            let ty = self.infer_entrypoint_function(&func, env);
            self.record_expr(value, ty)
        } else {
            self.infer_expr(value, env, None)
        };
        let widened = self.store.widen_union_literals(val_ty);
        match target {
            AssignTarget::Binding { binding, .. } => {
                if let Some(b) = binding {
                    let result_ty = match op {
                        AssignOp::Assign => val_ty,
                        AssignOp::AddAssign => {
                            let cur = env.get_binding(b);
                            self.infer_add_type(cur, widened)
                        }
                        AssignOp::OtherAssign => TypeStore::NUMBER,
                    };
                    self.assign_binding_both(env, b, result_ty);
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
            AssignTarget::Member { object, prop } => {
                if self.check_frozen_mutation(
                    expr_id,
                    object,
                    &format!("assign property `{prop}`"),
                    env,
                ) {
                    return TypeStore::NEVER;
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
                    if let Some(map) = self.empty_obj_bindings.get_mut(&b) {
                        map.entry(prop.clone())
                            .and_modify(|old| {
                                *old = self.store.union([*old, widened]);
                            })
                            .or_insert(widened);
                        let new_obj = self.store.build_object_from_map(
                            map.iter().map(|(k, &v)| (k.clone(), (v, false))).collect(),
                            None,
                        );
                        self.define_binding_both(env, b, new_obj);
                        self.record_expr(object, new_obj);
                        return val_ty;
                    }
                    let obj_ty = env.get_binding(b);
                    if matches!(self.store.get(obj_ty), Ty::Object(_)) {
                        let merged = self.store.merge_object_prop(obj_ty, &prop, widened);
                        self.assign_binding_both(env, b, merged);
                    }
                    env.member_narrowings.remove(&(b, prop));
                } else {
                    let _ = self.infer_expr(object, env, None);
                }
                val_ty
            }
            AssignTarget::Index { object, index } => {
                if self.check_frozen_mutation(expr_id, object, "assign index", env) {
                    return TypeStore::NEVER;
                }
                let _ = self.infer_expr(object, env, None);
                let _ = self.infer_expr(index, env, None);
                if let Some(alloc) = self.expr_alloc_id(object, env) {
                    self.bump_heap_rev(env, alloc);
                }
                val_ty
            }
            AssignTarget::Other => val_ty,
        }
    }
}
