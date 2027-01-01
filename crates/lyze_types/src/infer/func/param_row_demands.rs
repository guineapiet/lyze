use lyze_hir::{BinaryOp, BindingId, Expr, ExprId};

use crate::ty::{ArityMode, FnSig, ParamTy, PropTy, PropVisibility, Ty, TypeId, TypeStore};

use super::super::{FlowEnv, InferCtx};

impl<'a> InferCtx<'a> {
    pub(in crate::infer) fn extract_non_optional_param_chain(
        &self,
        expr_id: ExprId,
        env: &FlowEnv,
    ) -> Option<(BindingId, Vec<Box<str>>)> {
        match &self.hir.exprs[expr_id.0 as usize] {
            Expr::Ident { ref_id } => {
                let b = self.hir.references[ref_id.0 as usize].resolved?;
                let frame = self.param_demand_stack.last()?;
                let entry_opt = frame.entries.iter().find(|e| e.binding == b).or_else(|| {
                    if self.param_demand_stack.len() >= 2 && !self.reassigned_bindings.contains(&b)
                    {
                        self.param_demand_stack
                            .get(self.param_demand_stack.len() - 2)
                            .and_then(|pf| pf.entries.iter().find(|e| e.binding == b))
                    } else {
                        None
                    }
                });
                let entry = entry_opt?;
                if entry.is_rest {
                    return None;
                }
                if env.get_rev(b) != entry.initial_rev {
                    return None;
                }
                let cur_ty = env.get_binding(b);
                if cur_ty != TypeStore::DYNAMIC_PARAM && entry.narrowed_flow_ty != Some(cur_ty) {
                    return None;
                }
                Some((b, Vec::new()))
            }
            Expr::Index {
                object,
                optional: false,
                ..
            } => {
                let Expr::Ident { ref_id } = &self.hir.exprs[object.0 as usize] else {
                    return None;
                };
                let b = self.hir.references[ref_id.0 as usize].resolved?;
                let frame = self.param_demand_stack.last()?;
                let entry = frame.entries.iter().find(|e| e.binding == b && e.is_rest)?;
                if env.get_rev(b) != entry.initial_rev {
                    return None;
                }
                Some((b, Vec::new()))
            }
            Expr::Member {
                object,
                prop,
                optional: false,
            } => {
                let (b, mut chain) = self.extract_non_optional_param_chain(*object, env)?;
                chain.push(prop.clone());
                Some((b, chain))
            }
            _ => None,
        }
    }

    pub(in crate::infer) fn wrap_chain_demand(
        &mut self,
        chain: &[Box<str>],
        leaf_ty: TypeId,
        leaf_optional: bool,
    ) -> TypeId {
        let mut cur_ty = if chain.is_empty() && leaf_optional {
            self.store.union([leaf_ty, TypeStore::UNDEFINED])
        } else {
            leaf_ty
        };
        for (i, name) in chain.iter().enumerate().rev() {
            let is_last = i + 1 == chain.len();
            let opt = is_last && leaf_optional;
            let prop_ty = if opt {
                self.store.union([cur_ty, TypeStore::UNDEFINED])
            } else {
                cur_ty
            };
            let prop = PropTy {
                name: name.clone(),
                ty: prop_ty,
                optional: opt,
                readonly: false,
                visibility: PropVisibility::Public,
            };
            cur_ty = self.store.open_object(vec![prop], None, None);
        }
        cur_ty
    }

    pub(in crate::infer) fn record_chain_demand(
        &mut self,
        expr_id: ExprId,
        leaf_ty: TypeId,
        leaf_optional: bool,
        env: &mut FlowEnv,
    ) {
        if !self.is_unconditional_entry_flow() {
            return;
        }
        let Some((b, chain)) = self.extract_non_optional_param_chain(expr_id, env) else {
            return;
        };
        let norm_leaf = self.normalize_demanded_param_ty(leaf_ty, false);
        let wrapped = self.wrap_chain_demand(&chain, norm_leaf, leaf_optional);
        self.record_demanded_ty_for_binding(b, wrapped, env);
    }

    pub(in crate::infer) fn build_demanded_callable_sig(
        &self,
        arg_tys: &[TypeId],
        has_spread: bool,
    ) -> FnSig {
        if has_spread {
            let mut sig = FnSig::simple(Vec::new(), Some(TypeStore::NEVER), TypeStore::UNKNOWN);
            sig.arity = ArityMode::PlainJs;
            return sig;
        }
        let params: Vec<ParamTy> = arg_tys
            .iter()
            .enumerate()
            .map(|(idx, &at)| {
                let ty = if self.store.is_gradual(at)
                    || matches!(self.store.get(at), Ty::Unknown)
                    || self.store.contains_type_param(at)
                {
                    TypeStore::NEVER
                } else {
                    at
                };
                ParamTy {
                    name: format!("arg{idx}").into(),
                    ty,
                    optional: false,
                }
            })
            .collect();
        let mut sig = FnSig::simple(params, None, TypeStore::UNKNOWN);
        sig.arity = ArityMode::PlainJs;
        sig
    }

    pub(in crate::infer) fn record_callable_param_demand(
        &mut self,
        callee: ExprId,
        arg_tys: &[TypeId],
        has_spread: bool,
        env: &mut FlowEnv,
    ) {
        if !self.is_unconditional_entry_flow() {
            return;
        }
        let Some((b, chain)) = self.extract_non_optional_param_chain(callee, env) else {
            return;
        };
        let sig = self.build_demanded_callable_sig(arg_tys, has_spread);
        let fn_ty = self.store.function(sig);
        let wrapped = self.wrap_chain_demand(&chain, fn_ty, false);
        self.record_demanded_ty_for_binding(b, wrapped, env);
    }

    pub(in crate::infer) fn record_method_call_row_demand(
        &mut self,
        receiver: ExprId,
        prop: &str,
        arg_tys: &[TypeId],
        has_spread: bool,
        env: &mut FlowEnv,
    ) {
        if !self.is_unconditional_entry_flow() {
            return;
        }
        let Some((b, mut chain)) = self.extract_non_optional_param_chain(receiver, env) else {
            return;
        };
        let sig = self.build_demanded_callable_sig(arg_tys, has_spread);
        let method_ty = self.store.function(sig);
        chain.push(Box::from(prop));
        let wrapped = self.wrap_chain_demand(&chain, method_ty, false);
        self.record_demanded_ty_for_binding(b, wrapped, env);
    }

    pub(in crate::infer) fn record_member_deref_demand(
        &mut self,
        object: ExprId,
        prop: &str,
        optional: bool,
        env: &mut FlowEnv,
    ) {
        if optional || !self.is_unconditional_entry_flow() {
            return;
        }
        let Some((b, mut chain)) = self.extract_non_optional_param_chain(object, env) else {
            return;
        };
        if self.probe_eval_depth > 0 {
            let empty_open = self.store.open_object(Vec::new(), None, None);
            let wrapped = self.wrap_chain_demand(&chain, empty_open, false);
            self.record_demanded_ty_for_binding(b, wrapped, env);
        } else {
            chain.push(Box::from(prop));
            let wrapped = self.wrap_chain_demand(&chain, TypeStore::UNKNOWN, false);
            self.record_demanded_ty_for_binding(b, wrapped, env);
        }
    }

    pub(in crate::infer) fn record_binary_op_param_demand(
        &mut self,
        op: BinaryOp,
        left: ExprId,
        right: ExprId,
        l_ty: TypeId,
        r_ty: TypeId,
        env: &mut FlowEnv,
    ) {
        if !self.is_unconditional_entry_flow() || self.probe_eval_depth > 0 {
            return;
        }
        let l_chain = self.extract_non_optional_param_chain(left, env);
        let r_chain = self.extract_non_optional_param_chain(right, env);
        if l_chain.is_none() && r_chain.is_none() {
            return;
        }
        match op {
            BinaryOp::Div | BinaryOp::Mul | BinaryOp::Mod | BinaryOp::Pow => {
                if l_chain.is_some() && r_chain.is_some() {
                    let num_or_big = self.store.union([TypeStore::NUMBER, TypeStore::BIGINT]);
                    if let Some((lb, lc)) = l_chain {
                        let w = self.wrap_chain_demand(&lc, num_or_big, false);
                        self.record_demanded_ty_for_binding(lb, w, env);
                    }
                    if let Some((rb, rc)) = r_chain {
                        let w = self.wrap_chain_demand(&rc, num_or_big, false);
                        self.record_demanded_ty_for_binding(rb, w, env);
                    }
                    return;
                }
                if let Some((lb, lc)) = l_chain {
                    if !self.store.is_gradual(r_ty) && !matches!(self.store.get(r_ty), Ty::Unknown)
                    {
                        if self.store.is_assignable(r_ty, TypeStore::NUMBER) {
                            let w = self.wrap_chain_demand(&lc, TypeStore::NUMBER, false);
                            self.record_demanded_ty_for_binding(lb, w, env);
                        } else if self.store.is_assignable(r_ty, TypeStore::BIGINT) {
                            let w = self.wrap_chain_demand(&lc, TypeStore::BIGINT, false);
                            self.record_demanded_ty_for_binding(lb, w, env);
                        }
                    }
                } else if let Some((rb, rc)) = r_chain
                    && !self.store.is_gradual(l_ty)
                    && !matches!(self.store.get(l_ty), Ty::Unknown)
                {
                    if self.store.is_assignable(l_ty, TypeStore::NUMBER) {
                        let w = self.wrap_chain_demand(&rc, TypeStore::NUMBER, false);
                        self.record_demanded_ty_for_binding(rb, w, env);
                    } else if self.store.is_assignable(l_ty, TypeStore::BIGINT) {
                        let w = self.wrap_chain_demand(&rc, TypeStore::BIGINT, false);
                        self.record_demanded_ty_for_binding(rb, w, env);
                    }
                }
            }
            BinaryOp::Sub => {
                let rhs_is_zero = matches!(
                    self.hir.exprs[right.0 as usize],
                    Expr::Number(bits) if f64::from_bits(bits) == 0.0
                );
                if rhs_is_zero {
                    return;
                }
                let date_ty = self
                    .store
                    .stdlib_nominal_by_name("Date")
                    .and_then(|n| self.store.nominal_instance_ty(n));
                let num_or_date = if let Some(dt) = date_ty {
                    self.store.union([TypeStore::NUMBER, dt])
                } else {
                    TypeStore::NUMBER
                };
                if let Some((lb, lc)) = l_chain
                    && !self.store.is_gradual(r_ty)
                    && !matches!(self.store.get(r_ty), Ty::Unknown)
                {
                    let req = if self.store.is_assignable(r_ty, TypeStore::BIGINT) {
                        Some(TypeStore::BIGINT)
                    } else if self.store.is_assignable(r_ty, num_or_date) {
                        Some(num_or_date)
                    } else {
                        None
                    };
                    if let Some(req_ty) = req {
                        let w = self.wrap_chain_demand(&lc, req_ty, false);
                        self.record_demanded_ty_for_binding(lb, w, env);
                    }
                } else if let Some((rb, rc)) = r_chain
                    && !self.store.is_gradual(l_ty)
                    && !matches!(self.store.get(l_ty), Ty::Unknown)
                {
                    let req = if self.store.is_assignable(l_ty, TypeStore::BIGINT) {
                        Some(TypeStore::BIGINT)
                    } else if self.store.is_assignable(l_ty, num_or_date) {
                        Some(num_or_date)
                    } else {
                        None
                    };
                    if let Some(req_ty) = req {
                        let w = self.wrap_chain_demand(&rc, req_ty, false);
                        self.record_demanded_ty_for_binding(rb, w, env);
                    }
                }
            }
            _ => {}
        }
    }

    pub(in crate::infer) fn hydrate_structural_members(&mut self, src: TypeId, dst: TypeId) {
        self.hydrate_structural_members_inner(src, dst, 0);
    }

    fn hydrate_structural_members_inner(&mut self, src: TypeId, dst: TypeId, depth: u8) {
        if depth > 4 {
            return;
        }
        let Ty::Object(dobj) = self.store.get(dst).clone() else {
            return;
        };
        if dobj.nominal.is_some() || !dobj.open || dobj.properties.is_empty() {
            return;
        }
        let src_members: Vec<TypeId> = match self.store.get(src).clone() {
            Ty::Union(ms) => ms,
            _ => vec![src],
        };
        for sm in src_members {
            for prop in &dobj.properties {
                if let Some(m_ty) =
                    crate::builtins::lookup_member_on_type(&mut self.store, sm, &prop.name)
                {
                    self.hydrate_structural_members_inner(m_ty, prop.ty, depth + 1);
                }
            }
        }
    }
}
