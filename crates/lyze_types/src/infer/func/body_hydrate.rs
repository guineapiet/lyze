use lyze_hir::{Expr, ExprId, FunctionData, Pattern, Stmt, StmtId};

use crate::ty::{Ty, TypeId, TypeStore};

use super::super::InferCtx;
use super::param_chain_demands::ChainCallNode;

impl<'a> InferCtx<'a> {
    fn update_hydrated_binding_slots(&mut self, idx: usize, new_ty: TypeId) -> bool {
        let Some(init_cur) = self.init_binding_types.get(idx).copied() else {
            return false;
        };
        if init_cur != TypeStore::DYNAMIC_PARAM && !matches!(self.store.get(init_cur), Ty::Unknown)
        {
            return false;
        }
        self.init_binding_types[idx] = new_ty;
        if let Some(base_cur) = self.base_binding_types.get(idx).copied() {
            if base_cur == TypeStore::NEVER
                || base_cur == TypeStore::DYNAMIC_PARAM
                || matches!(self.store.get(base_cur), Ty::Unknown)
            {
                self.base_binding_types[idx] = new_ty;
            } else if !self.store.is_assignable(new_ty, base_cur) {
                self.base_binding_types[idx] = self.store.union([base_cur, new_ty]);
            }
        }
        true
    }

    pub(super) fn hydrate_fn_body_after_generalize(
        &mut self,
        func: &FunctionData,
        params: &[crate::ty::ParamTy],
        chain_nodes: &[ChainCallNode],
    ) {
        let mut param_map: Vec<(lyze_hir::BindingId, TypeId)> = Vec::new();
        let mut non_rest = 0usize;
        for p in &func.params {
            if p.is_rest {
                continue;
            }
            if let (Some(b), Some(pt)) = (p.binding, params.get(non_rest))
                && pt.ty != TypeStore::DYNAMIC_PARAM
                && !matches!(self.store.get(pt.ty), Ty::Unknown)
                && !self.store.contains_type_param(pt.ty)
            {
                param_map.push((b, pt.ty));
                self.update_hydrated_binding_slots(b.0 as usize, pt.ty);
            }
            non_rest += 1;
        }
        let mut binding_map: rustc_hash::FxHashMap<lyze_hir::BindingId, TypeId> =
            param_map.iter().copied().collect();
        for node in chain_nodes {
            let Some(ret_ty) = node.demanded_ret_ty else {
                continue;
            };
            if ret_ty == TypeStore::DYNAMIC_PARAM
                || matches!(self.store.get(ret_ty), Ty::Unknown)
                || self.store.contains_type_param(ret_ty)
            {
                continue;
            }
            if (node.call_expr.0 as usize) < self.expr_types.len() {
                let cur = self.expr_types[node.call_expr.0 as usize];
                if cur == TypeStore::DYNAMIC_PARAM || matches!(self.store.get(cur), Ty::Unknown) {
                    self.expr_types[node.call_expr.0 as usize] = ret_ty;
                }
            }
            for &b in &node.bound_bindings {
                if self.update_hydrated_binding_slots(b.0 as usize, ret_ty) {
                    binding_map.insert(b, ret_ty);
                }
            }
        }
        if binding_map.is_empty() && chain_nodes.is_empty() {
            return;
        }
        if let Some(eb) = func.expr_body {
            self.hydrate_expr(eb, &binding_map, 0);
        } else {
            for &sid in &func.body {
                self.hydrate_stmt(sid, &mut binding_map, 0);
            }
        }
    }

    fn hydrate_stmt(
        &mut self,
        sid: StmtId,
        binding_map: &mut rustc_hash::FxHashMap<lyze_hir::BindingId, TypeId>,
        depth: u8,
    ) {
        if depth > 16 {
            return;
        }
        let stmt = self.hir.stmts[sid.0 as usize].clone();
        match stmt {
            Stmt::Expr(e) | Stmt::Throw(e) => self.hydrate_expr(e, binding_map, depth + 1),
            Stmt::Return(Some(e)) => self.hydrate_expr(e, binding_map, depth + 1),
            Stmt::VarDecl { declarators, .. } => {
                for d in declarators {
                    if let Some(init) = d.init {
                        self.hydrate_expr(init, binding_map, depth + 1);
                        if let Pattern::Ident(b) = d.pattern
                            && (init.0 as usize) < self.expr_types.len()
                        {
                            let it = self.expr_types[init.0 as usize];
                            if it != TypeStore::DYNAMIC_PARAM
                                && !matches!(self.store.get(it), Ty::Unknown)
                                && !self.store.contains_type_param(it)
                                && self.update_hydrated_binding_slots(b.0 as usize, it)
                            {
                                binding_map.insert(b, it);
                            }
                        }
                    }
                }
            }
            Stmt::Block(stmts) => {
                for s in stmts {
                    self.hydrate_stmt(s, binding_map, depth + 1);
                }
            }
            Stmt::If {
                test,
                consequent,
                alternate,
            } => {
                self.hydrate_expr(test, binding_map, depth + 1);
                self.hydrate_stmt(consequent, binding_map, depth + 1);
                if let Some(alt) = alternate {
                    self.hydrate_stmt(alt, binding_map, depth + 1);
                }
            }
            Stmt::ForOf {
                binding,
                right,
                body,
                ..
            } => {
                self.hydrate_expr(right, binding_map, depth + 1);
                if let Some(b) = binding
                    && (right.0 as usize) < self.expr_types.len()
                {
                    let rt = self.expr_types[right.0 as usize];
                    if let Some(elem) = self.store.iterable_elem_ty(rt)
                        && elem != TypeStore::DYNAMIC_PARAM
                        && !matches!(self.store.get(elem), Ty::Unknown)
                        && !self.store.contains_type_param(elem)
                        && self.update_hydrated_binding_slots(b.0 as usize, elem)
                    {
                        binding_map.insert(b, elem);
                    }
                }
                self.hydrate_stmt(body, binding_map, depth + 1);
            }
            Stmt::While { test, body } | Stmt::DoWhile { body, test } => {
                self.hydrate_expr(test, binding_map, depth + 1);
                self.hydrate_stmt(body, binding_map, depth + 1);
            }
            Stmt::For {
                init,
                test,
                update,
                body,
            } => {
                if let Some(i) = init {
                    self.hydrate_stmt(i, binding_map, depth + 1);
                }
                if let Some(t) = test {
                    self.hydrate_expr(t, binding_map, depth + 1);
                }
                if let Some(u) = update {
                    self.hydrate_expr(u, binding_map, depth + 1);
                }
                self.hydrate_stmt(body, binding_map, depth + 1);
            }
            Stmt::Try {
                block,
                catch_body,
                finally_body,
                ..
            } => {
                for s in block {
                    self.hydrate_stmt(s, binding_map, depth + 1);
                }
                if let Some(cb) = catch_body {
                    for s in cb {
                        self.hydrate_stmt(s, binding_map, depth + 1);
                    }
                }
                if let Some(fb) = finally_body {
                    for s in fb {
                        self.hydrate_stmt(s, binding_map, depth + 1);
                    }
                }
            }
            _ => {}
        }
    }

    fn hydrate_expr(
        &mut self,
        eid: ExprId,
        binding_map: &rustc_hash::FxHashMap<lyze_hir::BindingId, TypeId>,
        depth: u8,
    ) {
        if depth > 16 || (eid.0 as usize) >= self.expr_types.len() {
            return;
        }
        let expr = self.hir.exprs[eid.0 as usize].clone();
        match expr {
            Expr::Ident { ref_id } => {
                if let Some(b) = self.hir.references[ref_id.0 as usize].resolved
                    && let Some(&bt) = binding_map.get(&b)
                {
                    let cur = self.expr_types[eid.0 as usize];
                    if cur == TypeStore::DYNAMIC_PARAM || matches!(self.store.get(cur), Ty::Unknown)
                    {
                        self.expr_types[eid.0 as usize] = bt;
                    }
                }
            }
            Expr::Member { object, prop, .. } => {
                self.hydrate_expr(object, binding_map, depth + 1);
                let cur = self.expr_types[eid.0 as usize];
                if cur == TypeStore::DYNAMIC_PARAM || matches!(self.store.get(cur), Ty::Unknown) {
                    let obj_ty = self.expr_types[object.0 as usize];
                    if obj_ty != TypeStore::DYNAMIC_PARAM
                        && !matches!(self.store.get(obj_ty), Ty::Unknown)
                        && let Some(mty) =
                            crate::builtins::lookup_member_on_type(&mut self.store, obj_ty, &prop)
                        && mty != TypeStore::DYNAMIC_PARAM
                        && !matches!(self.store.get(mty), Ty::Unknown)
                        && !self.store.contains_type_param(mty)
                    {
                        self.expr_types[eid.0 as usize] = mty;
                    }
                }
            }
            Expr::Call { callee, args, .. } | Expr::New { callee, args } => {
                self.hydrate_expr(callee, binding_map, depth + 1);
                for a in args {
                    self.hydrate_expr(a.expr_id(), binding_map, depth + 1);
                }
                let cur = self.expr_types[eid.0 as usize];
                if (cur == TypeStore::DYNAMIC_PARAM || matches!(self.store.get(cur), Ty::Unknown))
                    && let Ty::Callable(c) = self.store.get(self.expr_types[callee.0 as usize])
                    && let Some(sig) = c.call_sigs.first()
                    && sig.ret != TypeStore::DYNAMIC_PARAM
                    && !matches!(self.store.get(sig.ret), Ty::Unknown)
                    && !self.store.contains_type_param(sig.ret)
                {
                    self.expr_types[eid.0 as usize] = sig.ret;
                }
            }
            Expr::Binary { left, right, .. } | Expr::Logical { left, right, .. } => {
                self.hydrate_expr(left, binding_map, depth + 1);
                self.hydrate_expr(right, binding_map, depth + 1);
            }
            Expr::Unary { arg, .. } | Expr::Await(arg) => {
                self.hydrate_expr(arg, binding_map, depth + 1);
            }
            Expr::Conditional {
                test,
                consequent,
                alternate,
            } => {
                self.hydrate_expr(test, binding_map, depth + 1);
                self.hydrate_expr(consequent, binding_map, depth + 1);
                self.hydrate_expr(alternate, binding_map, depth + 1);
            }
            Expr::Assign { value, .. } => {
                self.hydrate_expr(value, binding_map, depth + 1);
            }
            Expr::Array(items) => {
                for item in items {
                    let (lyze_hir::ArrayItem::Expr(e) | lyze_hir::ArrayItem::Spread(e)) = item;
                    self.hydrate_expr(e, binding_map, depth + 1);
                }
            }
            Expr::Object(props) => {
                for p in props {
                    match p {
                        lyze_hir::ObjectProp::Prop { value, .. }
                        | lyze_hir::ObjectProp::Spread(value) => {
                            self.hydrate_expr(value, binding_map, depth + 1);
                        }
                        lyze_hir::ObjectProp::Computed { key, value } => {
                            self.hydrate_expr(key, binding_map, depth + 1);
                            self.hydrate_expr(value, binding_map, depth + 1);
                        }
                    }
                }
            }
            _ => {}
        }
    }
}
