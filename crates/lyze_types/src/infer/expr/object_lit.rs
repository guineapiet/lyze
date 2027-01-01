use std::collections::BTreeMap;

use lyze_hir::{Expr, ExprId, ObjectProp};

use crate::infer::{FlowEnv, InferCtx};
use crate::ty::{PropTy, PropVisibility, Ty, TypeId, TypeStore};

impl<'a> InferCtx<'a> {
    pub(in crate::infer) fn has_literal_type(&self, ty: TypeId) -> bool {
        self.has_literal_type_inner(ty, 0)
    }

    fn has_literal_type_inner(&self, ty: TypeId, depth: usize) -> bool {
        if depth > 12 {
            return false;
        }
        let ty = self.store.unwrap_recursive_alias(ty);
        match self.store.get(ty) {
            Ty::StringLiteral(_) | Ty::NumberLiteral(_) | Ty::BoolLiteral(_) => true,
            Ty::Union(members) => members
                .iter()
                .any(|&m| self.has_literal_type_inner(m, depth + 1)),
            _ => false,
        }
    }

    pub(in crate::infer) fn prop_expects_literal(&self, ctx_ty: TypeId, key: &str) -> bool {
        self.prop_expects_literal_inner(ctx_ty, key, 0)
    }

    fn prop_expects_literal_inner(&self, ctx_ty: TypeId, key: &str, depth: usize) -> bool {
        if depth > 12 {
            return false;
        }
        let ctx_ty = self.store.unwrap_recursive_alias(ctx_ty);
        match self.store.get(ctx_ty) {
            Ty::Object(obj) => obj
                .properties
                .iter()
                .find(|p| p.name.as_ref() == key)
                .is_some_and(|p| self.has_literal_type(p.ty)),
            Ty::Callable(c) => c
                .static_props
                .iter()
                .find(|p| p.name.as_ref() == key)
                .is_some_and(|p| self.has_literal_type(p.ty)),
            Ty::Union(members) => members
                .iter()
                .any(|&m| self.prop_expects_literal_inner(m, key, depth + 1)),
            _ => false,
        }
    }

    pub(in crate::infer) fn expected_prop_ty(
        &mut self,
        ctx_ty: TypeId,
        key: &str,
    ) -> Option<TypeId> {
        self.expected_prop_ty_inner(ctx_ty, key, 0)
    }

    fn expected_prop_ty_inner(
        &mut self,
        ctx_ty: TypeId,
        key: &str,
        depth: usize,
    ) -> Option<TypeId> {
        if depth > 12 {
            return None;
        }
        let clean = self.store.remove_nullish(ctx_ty);
        let clean = self.store.unwrap_recursive_alias(clean);
        match self.store.get(clean).clone() {
            Ty::Object(obj) => obj
                .properties
                .iter()
                .find(|p| p.name.as_ref() == key)
                .map(|p| p.ty)
                .or(obj.string_index),
            Ty::Callable(c) => c
                .static_props
                .iter()
                .find(|p| p.name.as_ref() == key)
                .map(|p| p.ty),
            Ty::Union(members) => {
                let mut found = Vec::new();
                for m in members {
                    if let Some(pt) = self.expected_prop_ty_inner(m, key, depth + 1) {
                        found.push(pt);
                    }
                }
                if found.is_empty() {
                    None
                } else {
                    Some(self.store.union(found))
                }
            }
            _ => None,
        }
    }

    pub(in crate::infer) fn infer_object_literal_with_opts(
        &mut self,
        props: &[ObjectProp],
        self_binding: Option<lyze_hir::BindingId>,
        env: &mut FlowEnv,
        contextual: Option<TypeId>,
        preserve_literals: bool,
    ) -> TypeId {
        if props.is_empty() {
            return self.store.open_object(Vec::new(), None, None);
        }
        let mut map: BTreeMap<Box<str>, TypeId> = BTreeMap::new();
        let mut index_sig: Option<TypeId> = None;
        let mut is_open = false;
        let mut deferred_methods: Vec<(Box<str>, ExprId)> = Vec::new();

        for prop in props {
            match prop {
                ObjectProp::Prop { key, value } => {
                    if matches!(self.hir.exprs[value.0 as usize], Expr::Function(_)) {
                        deferred_methods.push((key.clone(), *value));
                    } else {
                        let prop_ctx = contextual.and_then(|ctx| self.expected_prop_ty(ctx, key));
                        if let Some(ctx_ty) = prop_ctx
                            && matches!(self.store.get(ctx_ty), Ty::Array(_))
                            && let Expr::Ident { ref_id } = self.hir.exprs[value.0 as usize]
                            && let Some(aliased_b) = self.hir.references[ref_id.0 as usize].resolved
                        {
                            self.unannotated_arr_lit_bindings.remove(&aliased_b);
                        }
                        if let Some(ctx_ty) = prop_ctx
                            && matches!(self.store.get(ctx_ty), Ty::Callable(_))
                            && let Expr::Ident { ref_id } = self.hir.exprs[value.0 as usize]
                            && let Some(b) = self.hir.references[ref_id.0 as usize].resolved
                            && self.can_eagerly_infer_frame_fn(b)
                        {
                            self.infer_frame_fn_decl(b, env, false);
                        }
                        let t = self.infer_expr(*value, env, prop_ctx);
                        let has_explicit_cast = self
                            .expr_jsdoc
                            .get(value)
                            .is_some_and(|j| j.type_ann.is_some());
                        let is_ident_lit_union =
                            matches!(self.hir.exprs[value.0 as usize], Expr::Ident { .. })
                                && matches!(
                                    self.store.get(t),
                                    Ty::Union(ms)
                                        if !ms.is_empty()
                                            && ms.iter().all(|&m| matches!(
                                                self.store.get(m),
                                                Ty::StringLiteral(_)
                                                    | Ty::NumberLiteral(_)
                                                    | Ty::BoolLiteral(_)
                                            ))
                                );
                        let keep_lit = preserve_literals
                            || has_explicit_cast
                            || is_ident_lit_union
                            || contextual.is_some_and(|c| self.prop_expects_literal(c, key))
                            || prop_ctx.is_some_and(|c| self.has_literal_type(c));
                        let widened = if keep_lit {
                            t
                        } else if !self.options.strict
                            && matches!(self.store.get(t), Ty::Array(e) if *e == TypeStore::NEVER)
                        {
                            self.store.array(TypeStore::DYNAMIC_UNRESOLVED)
                        } else {
                            self.store.widen_union_literals(t)
                        };
                        map.insert(key.clone(), widened);
                    }
                }
                &ObjectProp::Computed { key, value } => {
                    let key_ty = self.infer_expr(key, env, None);
                    let key_name = match self.store.get(key_ty).clone() {
                        Ty::StringLiteral(name) => Some(name),
                        _ => None,
                    };
                    let exp_val = match (contextual, key_name.as_deref()) {
                        (Some(ctx), Some(name)) => self.expected_prop_ty(ctx, name),
                        _ => None,
                    };
                    let val_ty = self.infer_expr(value, env, exp_val);
                    let has_explicit_cast = self
                        .expr_jsdoc
                        .get(&value)
                        .is_some_and(|j| j.type_ann.is_some());
                    let widened = if has_explicit_cast {
                        val_ty
                    } else {
                        self.store.widen_union_literals(val_ty)
                    };
                    if let Some(name) = key_name {
                        map.insert(name, widened);
                    } else {
                        index_sig = Some(match index_sig {
                            Some(prev) => self.store.union([prev, widened]),
                            None => widened,
                        });
                    }
                }
                &ObjectProp::Spread(e) => {
                    let t = self.infer_expr(e, env, None);
                    if let Ty::Object(obj) = self.store.get(t).clone() {
                        if obj.open {
                            is_open = true;
                        }
                        if let Some(nom) = obj.nominal
                            && self.store.is_lazy_namespace(nom)
                            && let Some(inst) = self.store.hydrate_lazy_namespace(nom)
                            && let Ty::Object(ns_obj) = self.store.get(inst).clone()
                        {
                            for p in ns_obj.properties {
                                map.insert(p.name, p.ty);
                            }
                        } else {
                            for p in obj.properties {
                                map.insert(p.name, p.ty);
                            }
                        }
                        if let Some(isig) = obj.string_index {
                            index_sig = Some(match index_sig {
                                Some(prev) => self.store.union([prev, isig]),
                                None => isig,
                            });
                        }
                    } else {
                        if matches!(self.store.get(t), Ty::Dynamic(_) | Ty::Any) {
                            is_open = true;
                        }
                        if index_sig.is_none() {
                            index_sig = Some(TypeStore::DYNAMIC_OPEN_PROP);
                        }
                    }
                }
            }
        }

        if !deferred_methods.is_empty() {
            let mut seed_props: Vec<PropTy> = map
                .iter()
                .map(|(name, &ty)| PropTy {
                    name: name.clone(),
                    ty,
                    optional: false,
                    readonly: false,
                    visibility: PropVisibility::Public,
                })
                .collect();
            for (key, value) in &deferred_methods {
                if let Expr::Function(func) = &self.hir.exprs[value.0 as usize] {
                    let sig = self.make_placeholder_fn_sig(func, None);
                    let stub_ty = self.store.function(sig);
                    seed_props.push(PropTy {
                        name: key.clone(),
                        ty: stub_ty,
                        optional: false,
                        readonly: false,
                        visibility: PropVisibility::Public,
                    });
                }
            }
            let partial_obj = self.store.object_full(seed_props.clone(), index_sig, None);
            let open_partial_obj = if !self.options.strict {
                Some(self.store.open_object(seed_props, index_sig, None))
            } else {
                None
            };
            let prev_self = self_binding
                .map(|b| (b, env.get_binding(b), self.base_binding_types[b.0 as usize]));
            if let Some(b) = self_binding {
                self.define_binding_both(env, b, partial_obj);
            }
            for (key, value) in deferred_methods {
                let is_arrow = matches!(
                    &self.hir.exprs[value.0 as usize],
                    Expr::Function(f) if f.is_arrow
                );
                let prop_ctx = contextual.and_then(|ctx| self.expected_prop_ty(ctx, &key));
                let method_this = if prop_ctx.is_none()
                    && let Some(open_obj) = open_partial_obj
                {
                    open_obj
                } else {
                    partial_obj
                };
                if !is_arrow {
                    self.this_stack.push(method_this);
                }
                let t = if let Expr::Function(func) = self.hir.exprs[value.0 as usize].clone() {
                    let ctx_sig = prop_ctx.and_then(|cid| {
                        let clean = self.store.remove_nullish(cid);
                        match self.store.get(clean) {
                            Ty::Callable(c) => c.call_sigs.first().cloned(),
                            _ => None,
                        }
                    });
                    let ft = if let Some(csig) = ctx_sig {
                        self.infer_function(&func, env, Some(&csig), None)
                    } else if !self.options.strict
                        && !self.suppress_diagnostics
                        && self.fn_captures_uninit_placeholder(&func)
                    {
                        self.infer_deferred_callback(value, &func, env, None, false)
                    } else {
                        self.infer_method(&func, env, None)
                    };
                    self.record_expr(value, ft)
                } else {
                    self.infer_expr(value, env, None)
                };
                if !is_arrow {
                    self.this_stack.pop();
                }
                map.insert(key, self.unwrap_object_getter_prop(value, t, env));
            }
            if let Some((b, prev_env_ty, prev_base_ty)) = prev_self {
                env.set_binding(b, prev_env_ty);
                self.base_binding_types[b.0 as usize] = prev_base_ty;
            }
        }

        let props_vec = map
            .into_iter()
            .map(|(name, ty)| PropTy {
                name,
                ty,
                optional: false,
                readonly: false,
                visibility: PropVisibility::Public,
            })
            .collect();
        if is_open {
            self.store.open_object(props_vec, index_sig, None)
        } else {
            self.store.object_full(props_vec, index_sig, None)
        }
    }
}
