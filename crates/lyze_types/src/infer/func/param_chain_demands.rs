use lyze_hir::{BindingId, Expr, ExprId};

use crate::ty::{FnSig, ParamTy, Ty, TypeId, TypeStore};

use super::super::{FlowEnv, InferCtx};

#[derive(Clone, Debug)]
pub(in crate::infer) enum ChainParent {
    Param {
        binding: BindingId,
        props: Vec<Box<str>>,
    },
    Call(usize),
}

#[derive(Clone, Debug)]
pub(in crate::infer) struct ChainCallNode {
    pub(in crate::infer) parent: ChainParent,
    pub(in crate::infer) call_expr: ExprId,
    pub(in crate::infer) method: Box<str>,
    pub(in crate::infer) arg_exprs: Vec<ExprId>,
    pub(in crate::infer) arg_tys: Vec<TypeId>,
    pub(in crate::infer) has_spread: bool,
    pub(in crate::infer) inferred_elem_ty: Option<TypeId>,
    pub(in crate::infer) demanded_ret_ty: Option<TypeId>,
    pub(in crate::infer) bound_bindings: Vec<BindingId>,
}

#[derive(Clone, Debug, Default)]
pub(crate) struct ChainDemandFrame {
    pub(in crate::infer) nodes: Vec<ChainCallNode>,
}

const MAX_CHAIN_NODES: usize = 64;
const MAX_CHAIN_DEPTH: usize = 6;

fn is_hof_elem_method(name: &str) -> bool {
    matches!(
        name,
        "map"
            | "filter"
            | "forEach"
            | "some"
            | "every"
            | "find"
            | "findLast"
            | "findIndex"
            | "findLastIndex"
            | "flatMap"
            | "toSorted"
    )
}

fn is_elem_preserving_method(name: &str) -> bool {
    matches!(
        name,
        "filter" | "slice" | "toSorted" | "toReversed" | "concat"
    )
}

impl<'a> InferCtx<'a> {
    pub(in crate::infer) fn resolve_chain_node_for_expr(&self, expr_id: ExprId) -> Option<usize> {
        let frame = self.chain_demand_stack.last()?;
        if let Some(idx) = frame.nodes.iter().position(|n| n.call_expr == expr_id) {
            return Some(idx);
        }
        if let Expr::Ident { ref_id } = self.hir.exprs[expr_id.0 as usize]
            && let Some(b) = self.hir.references[ref_id.0 as usize].resolved
            && !self.reassigned_bindings.contains(&b)
        {
            return frame
                .nodes
                .iter()
                .position(|n| n.bound_bindings.contains(&b));
        }
        None
    }

    fn chain_depth(&self, parent: &ChainParent) -> usize {
        let Some(frame) = self.chain_demand_stack.last() else {
            return MAX_CHAIN_DEPTH + 1;
        };
        let mut depth = 1usize;
        let mut cur = parent;
        while let ChainParent::Call(idx) = cur {
            depth += 1;
            if depth > MAX_CHAIN_DEPTH {
                return depth;
            }
            if let Some(node) = frame.nodes.get(*idx) {
                cur = &node.parent;
            } else {
                break;
            }
        }
        depth
    }

    pub(in crate::infer) fn register_chain_node_binding(
        &mut self,
        binding: BindingId,
        init_expr: ExprId,
    ) {
        if self.reassigned_bindings.contains(&binding) {
            return;
        }
        let Some(node_idx) = self.resolve_chain_node_for_expr(init_expr) else {
            return;
        };
        if let Some(frame) = self.chain_demand_stack.last_mut()
            && let Some(node) = frame.nodes.get_mut(node_idx)
            && !node.bound_bindings.contains(&binding)
        {
            node.bound_bindings.push(binding);
        }
    }

    pub(in crate::infer) fn forward_chain_callback_ctx(
        &mut self,
        receiver: ExprId,
        prop: &str,
        arg_idx: usize,
    ) -> Option<FnSig> {
        if arg_idx != 0 || !is_hof_elem_method(prop) {
            return None;
        }
        let parent_idx = self.resolve_chain_node_for_expr(receiver)?;
        let elem_ty = self
            .chain_demand_stack
            .last()?
            .nodes
            .get(parent_idx)?
            .inferred_elem_ty?;
        if self.store.contains_type_param(elem_ty)
            || self.store.is_gradual(elem_ty)
            || matches!(self.store.get(elem_ty), Ty::Unknown | Ty::Never)
        {
            return None;
        }
        let params = if prop == "toSorted" {
            vec![
                ParamTy {
                    name: "a".into(),
                    ty: elem_ty,
                    optional: false,
                },
                ParamTy {
                    name: "b".into(),
                    ty: elem_ty,
                    optional: false,
                },
            ]
        } else {
            vec![ParamTy {
                name: "value".into(),
                ty: elem_ty,
                optional: false,
            }]
        };
        Some(FnSig::simple(params, None, TypeStore::UNKNOWN))
    }

    #[allow(clippy::too_many_arguments)]
    pub(in crate::infer) fn record_chain_call_node(
        &mut self,
        call_expr: ExprId,
        receiver: ExprId,
        prop: &str,
        arg_exprs: Vec<ExprId>,
        arg_tys: Vec<TypeId>,
        has_spread: bool,
        env: &mut FlowEnv,
    ) -> Option<usize> {
        if !self.is_unconditional_entry_flow() {
            return None;
        }
        let parent = if let Some(pidx) = self.resolve_chain_node_for_expr(receiver) {
            ChainParent::Call(pidx)
        } else if let Some((b, props)) = self.extract_non_optional_param_chain(receiver, env) {
            ChainParent::Param { binding: b, props }
        } else {
            return None;
        };
        let depth = self.chain_depth(&parent);
        let len = self
            .chain_demand_stack
            .last()
            .map_or(MAX_CHAIN_NODES, |f| f.nodes.len());
        if depth > MAX_CHAIN_DEPTH || len >= MAX_CHAIN_NODES {
            return None;
        }
        let parent_elem_ty = if let ChainParent::Call(pidx) = &parent {
            self.chain_demand_stack
                .last()
                .and_then(|f| f.nodes.get(*pidx))
                .and_then(|n| n.inferred_elem_ty)
        } else {
            None
        };
        let inferred_elem_ty = if prop == "map" {
            arg_tys.first().and_then(|&cb| {
                let Ty::Callable(c) = self.store.get(cb) else {
                    return None;
                };
                let s = c.call_sigs.first()?;
                if !self.store.contains_type_param(s.ret)
                    && !self.store.is_gradual(s.ret)
                    && !matches!(self.store.get(s.ret), Ty::Unknown | Ty::Never)
                {
                    Some(s.ret)
                } else {
                    None
                }
            })
        } else if is_elem_preserving_method(prop) {
            let from_cb = if is_hof_elem_method(prop) {
                arg_tys.first().and_then(|&cb| {
                    let Ty::Callable(c) = self.store.get(cb) else {
                        return None;
                    };
                    let p0 = c.call_sigs.first()?.params.first()?;
                    if self.is_valid_demanded_param_ty(p0.ty) {
                        Some(self.normalize_demanded_param_ty(p0.ty, p0.optional))
                    } else {
                        None
                    }
                })
            } else {
                None
            };
            from_cb.or(parent_elem_ty)
        } else {
            None
        };
        let idx = {
            let frame = self.chain_demand_stack.last_mut()?;
            let idx = frame.nodes.len();
            frame.nodes.push(ChainCallNode {
                parent: parent.clone(),
                call_expr,
                method: prop.into(),
                arg_exprs,
                arg_tys: arg_tys.clone(),
                has_spread,
                inferred_elem_ty,
                demanded_ret_ty: None,
                bound_bindings: Vec::new(),
            });
            idx
        };
        if let ChainParent::Call(pidx) = parent
            && is_hof_elem_method(prop)
            && let Some(&cb_ty) = arg_tys.first()
            && let Ty::Callable(c) = self.store.get(cb_ty).clone()
            && let Some(sig) = c.call_sigs.first()
            && let Some(p0) = sig.params.first()
            && self.is_valid_demanded_param_ty(p0.ty)
        {
            let elem_d = self.normalize_demanded_param_ty(p0.ty, p0.optional);
            self.propagate_elem_demand_backwards(pidx, elem_d, idx);
        }
        Some(idx)
    }

    fn propagate_elem_demand_backwards(
        &mut self,
        start_idx: usize,
        elem_d: TypeId,
        child_idx: usize,
    ) {
        let mut cur_idx = start_idx;
        for _ in 0..MAX_CHAIN_DEPTH {
            let Some((parent_next, method, cb_ty_opt, cb_expr_opt)) = self
                .chain_demand_stack
                .last()
                .and_then(|f| f.nodes.get(cur_idx))
                .map(|n| {
                    let p = match &n.parent {
                        ChainParent::Call(pi) => Some(*pi),
                        ChainParent::Param { .. } => None,
                    };
                    (
                        p,
                        n.method.clone(),
                        n.arg_tys.first().copied(),
                        n.arg_exprs.first().copied(),
                    )
                })
            else {
                break;
            };
            if method.as_ref() == "map"
                && let Some(cb_ty) = cb_ty_opt
                && let Ty::Callable(mut c) = self.store.get(cb_ty).clone()
                && c.call_sigs.len() == 1
                && c.call_sigs[0].tp_count > 0
                && self.store.contains_type_param(c.call_sigs[0].ret)
            {
                let mut subst = Vec::new();
                self.store
                    .unify_type_param_widen(c.call_sigs[0].ret, elem_d, &mut subst);
                let mut inst_sig = self.store.substitute_fn_sig(&c.call_sigs[0], &subst);
                if !self.store.has_free_type_param(inst_sig.ret) {
                    inst_sig.tp_base = 0;
                    inst_sig.tp_count = 0;
                }
                let inst_ret = inst_sig.ret;
                c.call_sigs[0] = inst_sig;
                let updated_cb = self.store.callable(c);
                if let Some(frame) = self.chain_demand_stack.last_mut() {
                    if let Some(node) = frame.nodes.get_mut(cur_idx) {
                        if let Some(slot) = node.arg_tys.first_mut() {
                            *slot = updated_cb;
                        }
                        node.inferred_elem_ty = Some(inst_ret);
                    }
                    if let Some(child) = frame.nodes.get_mut(child_idx)
                        && is_elem_preserving_method(&child.method)
                    {
                        child.inferred_elem_ty = Some(inst_ret);
                    }
                }
                if let Some(ce) = cb_expr_opt
                    && (ce.0 as usize) < self.expr_types.len()
                {
                    self.expr_types[ce.0 as usize] = updated_cb;
                }
                break;
            }
            if is_elem_preserving_method(&method) {
                if let Some(frame) = self.chain_demand_stack.last_mut()
                    && let Some(node) = frame.nodes.get_mut(cur_idx)
                {
                    node.inferred_elem_ty = Some(match node.inferred_elem_ty {
                        Some(prev) => {
                            let m = self.store.meet(prev, elem_d);
                            if m == TypeStore::NEVER { elem_d } else { m }
                        }
                        None => elem_d,
                    });
                }
                if let Some(next_idx) = parent_next {
                    cur_idx = next_idx;
                    continue;
                }
            }
            break;
        }
    }

    pub(in crate::infer) fn record_chain_node_ret_demand(&mut self, node_idx: usize, ty: TypeId) {
        if let Some(frame) = self.chain_demand_stack.last_mut()
            && let Some(node) = frame.nodes.get_mut(node_idx)
        {
            node.demanded_ret_ty = Some(match node.demanded_ret_ty {
                Some(prev) => {
                    let m = self.store.meet(prev, ty);
                    if m == TypeStore::NEVER { prev } else { m }
                }
                None => ty,
            });
        }
    }

    pub(in crate::infer) fn upgrade_chain_for_of_bindings(
        &mut self,
        right: ExprId,
        is_await: bool,
        env: &mut FlowEnv,
    ) -> Option<TypeId> {
        if !self.is_unconditional_entry_flow() {
            return None;
        }
        let node_idx = self.resolve_chain_node_for_expr(right)?;
        let (elem_ty_opt, call_expr, bound_bindings) = {
            let node = self.chain_demand_stack.last()?.nodes.get(node_idx)?;
            (
                node.inferred_elem_ty,
                node.call_expr,
                node.bound_bindings.clone(),
            )
        };
        let elem_for_iter = elem_ty_opt.filter(|&elem_ty| {
            !self.store.contains_type_param(elem_ty)
                && !self.store.is_gradual(elem_ty)
                && !matches!(self.store.get(elem_ty), Ty::Unknown | Ty::Never)
        });
        let iter_elem = elem_for_iter.unwrap_or(TypeStore::UNKNOWN);
        let iter_ty = if is_await {
            let async_it = self.store.make_async_iterable(iter_elem);
            let sync_it = self.store.make_iterable(iter_elem);
            self.store.union([async_it, sync_it])
        } else {
            self.store.make_iterable(iter_elem)
        };
        let open_iter_ty = if let Ty::Object(mut o) = self.store.get(iter_ty).clone() {
            o.open = true;
            self.store.intern(Ty::Object(o))
        } else {
            iter_ty
        };
        self.record_chain_node_ret_demand(node_idx, open_iter_ty);
        if (right.0 as usize) < self.expr_types.len() {
            self.expr_types[right.0 as usize] = open_iter_ty;
        }
        if (call_expr.0 as usize) < self.expr_types.len() {
            self.expr_types[call_expr.0 as usize] = open_iter_ty;
        }
        for b in bound_bindings {
            let idx = b.0 as usize;
            env.set_binding(b, open_iter_ty);
            if let Some(slot) = self.init_binding_types.get_mut(idx) {
                *slot = open_iter_ty;
            }
            if let Some(slot) = self.base_binding_types.get_mut(idx) {
                *slot = open_iter_ty;
            }
        }
        elem_for_iter
    }

    pub(in crate::infer) fn fold_chain_and_eq_into_entries(
        &mut self,
        entries: &mut [super::param_demands::ParamDemandEntry],
    ) {
        let chain_demands = self.fold_chain_demands_on_exit();
        for (cb, cty) in chain_demands {
            if let Some(entry) = entries.iter_mut().find(|e| e.binding == cb) {
                entry.demanded_ty = Some(match entry.demanded_ty {
                    Some(prev) => {
                        let m = self.store.meet(prev, cty);
                        if m == TypeStore::NEVER { cty } else { m }
                    }
                    None => cty,
                });
            }
        }
    }

    fn node_has_structural_cb_demand(&self, node: &ChainCallNode) -> bool {
        if !is_hof_elem_method(&node.method) {
            return false;
        }
        let Some(&cb) = node.arg_tys.first() else {
            return false;
        };
        let Ty::Callable(c) = self.store.get(cb) else {
            return false;
        };
        c.call_sigs.first().is_some_and(|s| {
            s.params.first().is_some_and(|p| {
                self.is_valid_demanded_param_ty(p.ty)
                    || matches!(
                        self.store.get(p.ty),
                        Ty::Object(o) if !o.properties.is_empty()
                    )
                    || matches!(self.store.get(p.ty), Ty::Tuple(ts) if !ts.is_empty())
            })
        })
    }

    pub(in crate::infer) fn fold_chain_demands_on_exit(&mut self) -> Vec<(BindingId, TypeId)> {
        let Some(frame) = self.chain_demand_stack.pop() else {
            return Vec::new();
        };
        if frame.nodes.is_empty() {
            return Vec::new();
        }
        let mut nodes = frame.nodes;
        let mut active = vec![false; nodes.len()];
        for (i, n) in nodes.iter().enumerate() {
            if n.demanded_ret_ty.is_some() || self.node_has_structural_cb_demand(n) {
                active[i] = true;
            }
        }
        for i in 0..nodes.len() {
            if (is_hof_elem_method(&nodes[i].method) || matches!(nodes[i].method.as_ref(), "join"))
                && let ChainParent::Call(pidx) = nodes[i].parent
                && pidx < active.len()
                && active[pidx]
            {
                active[i] = true;
            }
        }
        let mut out = Vec::new();
        for i in (0..nodes.len()).rev() {
            if !active[i] && nodes[i].demanded_ret_ty.is_none() {
                continue;
            }
            let node = nodes[i].clone();
            let mut sig = self.build_demanded_callable_sig(&node.arg_tys, node.has_spread);
            sig.ret = node.demanded_ret_ty.unwrap_or(TypeStore::UNKNOWN);
            let fn_ty = self.store.function(sig);
            let prop = crate::ty::PropTy {
                name: node.method,
                ty: fn_ty,
                optional: false,
                readonly: false,
                visibility: crate::ty::PropVisibility::Public,
            };
            let obj_ty = self.store.open_object(vec![prop], None, None);
            match node.parent {
                ChainParent::Call(pidx) => {
                    if let Some(pnode) = nodes.get_mut(pidx) {
                        pnode.demanded_ret_ty = Some(match pnode.demanded_ret_ty {
                            Some(prev) => {
                                let m = self.store.meet(prev, obj_ty);
                                if m == TypeStore::NEVER { obj_ty } else { m }
                            }
                            None => obj_ty,
                        });
                    }
                }
                ChainParent::Param { binding, props } => {
                    let wrapped = self.wrap_chain_demand(&props, obj_ty, false);
                    out.push((binding, wrapped));
                }
            }
        }
        out
    }
}
