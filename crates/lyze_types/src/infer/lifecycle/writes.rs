use std::collections::{HashMap, HashSet};

use lyze_hir::{AssignOp, AssignTarget, BindingId, Expr, ExprId, FunctionData, Stmt, StmtId};

use crate::domain::NumDomain;
use crate::infer::{FlowEnv, InferCtx};
use crate::ty::{TypeId, TypeStore};

use super::{DeferredClosure, MAX_SETUP_CALL_DEPTH};

#[derive(Default)]
struct PathAnalysis {
    current: HashMap<BindingId, TypeId>,
    normal_returns: Vec<HashMap<BindingId, TypeId>>,
    terminated: bool,
}

impl PathAnalysis {
    fn from_writes(writes: HashMap<BindingId, TypeId>) -> Self {
        Self {
            current: writes,
            normal_returns: Vec::new(),
            terminated: false,
        }
    }
}

fn intersect_write_maps(
    store: &mut TypeStore,
    a: &HashMap<BindingId, TypeId>,
    b: &HashMap<BindingId, TypeId>,
) -> HashMap<BindingId, TypeId> {
    let mut out = HashMap::new();
    for (&k, &va) in a {
        if let Some(&vb) = b.get(&k) {
            let merged = if va == vb { va } else { store.union([va, vb]) };
            out.insert(k, merged);
        }
    }
    out
}

impl<'a> InferCtx<'a> {
    pub(in crate::infer) fn compute_fn_definite_outer_writes(
        &mut self,
        func: &FunctionData,
        depth: u8,
        visited: &mut HashSet<BindingId>,
    ) -> HashMap<BindingId, TypeId> {
        let target_scope = func.name.map(|b| self.hir.bindings[b.0 as usize].scope);
        let mut analysis = PathAnalysis::default();
        self.analyze_stmt_list_writes(&func.body, target_scope, depth, visited, &mut analysis);
        let mut paths = analysis.normal_returns;
        if !analysis.terminated {
            paths.push(analysis.current);
        }
        let Some(first) = paths.first().cloned() else {
            return HashMap::new();
        };
        let mut acc = first;
        for path in paths.iter().skip(1) {
            acc = intersect_write_maps(&mut self.store, &acc, path);
        }
        acc
    }

    fn analyze_stmt_list_writes(
        &mut self,
        stmts: &[StmtId],
        target_scope: Option<lyze_hir::ScopeId>,
        depth: u8,
        visited: &mut HashSet<BindingId>,
        analysis: &mut PathAnalysis,
    ) {
        for &sid in stmts {
            if analysis.terminated {
                break;
            }
            self.analyze_stmt_writes(sid, target_scope, depth, visited, analysis);
        }
    }

    fn analyze_stmt_writes(
        &mut self,
        sid: StmtId,
        target_scope: Option<lyze_hir::ScopeId>,
        depth: u8,
        visited: &mut HashSet<BindingId>,
        analysis: &mut PathAnalysis,
    ) {
        match self.hir.stmts[sid.0 as usize].clone() {
            Stmt::Expr(eid) => {
                self.analyze_expr_writes(eid, target_scope, depth, visited, &mut analysis.current)
            }
            Stmt::Block(stmts) => {
                self.analyze_stmt_list_writes(&stmts, target_scope, depth, visited, analysis)
            }
            Stmt::Return(_) => {
                analysis.normal_returns.push(analysis.current.clone());
                analysis.terminated = true;
            }
            Stmt::Throw(_) => {
                analysis.terminated = true;
            }
            Stmt::If {
                test,
                consequent,
                alternate,
            } => {
                let mut then_a = PathAnalysis::from_writes(analysis.current.clone());
                self.analyze_stmt_writes(consequent, target_scope, depth, visited, &mut then_a);
                let mut else_a = PathAnalysis::from_writes(analysis.current.clone());
                if let Some(alt) = alternate {
                    self.analyze_stmt_writes(alt, target_scope, depth, visited, &mut else_a);
                }
                analysis.normal_returns.extend(then_a.normal_returns);
                analysis.normal_returns.extend(else_a.normal_returns);
                match (then_a.terminated, else_a.terminated) {
                    (true, true) => {
                        analysis.terminated = true;
                    }
                    (true, false) => {
                        analysis.current = else_a.current;
                    }
                    (false, true) => {
                        analysis.current = then_a.current;
                    }
                    (false, false) => {
                        let mut joined =
                            intersect_write_maps(&mut self.store, &then_a.current, &else_a.current);
                        if alternate.is_none()
                            && let Some(guarded_b) = self.extract_nullish_init_guard(test)
                            && let Some(&written_ty) = then_a.current.get(&guarded_b)
                            && written_ty != TypeStore::UNKNOWN
                            && !self.store.is_nullable(written_ty)
                        {
                            joined.insert(guarded_b, written_ty);
                        }
                        analysis.current = joined;
                    }
                }
            }
            _ => {}
        }
    }

    fn extract_nullish_init_guard(&self, expr_id: ExprId) -> Option<BindingId> {
        match &self.hir.exprs[expr_id.0 as usize] {
            Expr::Logical {
                op: lyze_hir::LogicalOp::Or,
                left,
                right,
            } => self
                .extract_nullish_init_guard(*left)
                .or_else(|| self.extract_nullish_init_guard(*right)),
            Expr::Unary {
                op: lyze_hir::UnaryOp::Not,
                arg,
            } => {
                if let Expr::Ident { ref_id } = self.hir.exprs[arg.0 as usize] {
                    self.hir.references[ref_id.0 as usize].resolved
                } else {
                    None
                }
            }
            Expr::Binary {
                op: lyze_hir::BinaryOp::StrictEq | lyze_hir::BinaryOp::Eq,
                left,
                right,
            } => {
                let l_is_nullish = matches!(
                    self.hir.exprs[left.0 as usize],
                    Expr::Null | Expr::Undefined
                );
                let r_is_nullish = matches!(
                    self.hir.exprs[right.0 as usize],
                    Expr::Null | Expr::Undefined
                );
                if r_is_nullish && let Expr::Ident { ref_id } = self.hir.exprs[left.0 as usize] {
                    self.hir.references[ref_id.0 as usize].resolved
                } else if l_is_nullish
                    && let Expr::Ident { ref_id } = self.hir.exprs[right.0 as usize]
                {
                    self.hir.references[ref_id.0 as usize].resolved
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    fn analyze_expr_writes(
        &mut self,
        eid: ExprId,
        target_scope: Option<lyze_hir::ScopeId>,
        depth: u8,
        visited: &mut HashSet<BindingId>,
        writes: &mut HashMap<BindingId, TypeId>,
    ) {
        match self.hir.exprs[eid.0 as usize].clone() {
            Expr::Assign {
                target:
                    AssignTarget::Binding {
                        binding: Some(b), ..
                    },
                op: AssignOp::Assign,
                value,
            } => {
                let b_scope = self.hir.bindings[b.0 as usize].scope;
                let matches_outer =
                    target_scope.is_none_or(|ts| b_scope == ts) || self.is_uninit_placeholder(b);
                if matches_outer {
                    let val_ty = self.expr_types[value.0 as usize];
                    if val_ty != TypeStore::UNKNOWN && !self.store.is_nullable(val_ty) {
                        writes.insert(b, val_ty);
                    } else if self.store.is_nullable(val_ty) {
                        writes.remove(&b);
                    }
                }
                self.analyze_expr_writes(value, target_scope, depth, visited, writes);
            }
            Expr::Await(inner)
            | Expr::Yield {
                arg: Some(inner), ..
            } => {
                self.analyze_expr_writes(inner, target_scope, depth, visited, writes);
            }
            Expr::Call { callee, .. } => {
                if depth < MAX_SETUP_CALL_DEPTH
                    && let Expr::Ident { ref_id } = self.hir.exprs[callee.0 as usize]
                    && let Some(b) = self.hir.references[ref_id.0 as usize].resolved
                    && !visited.contains(&b)
                {
                    let cached = self
                        .lifecycle_frames
                        .iter()
                        .rev()
                        .find_map(|f| f.fn_writes.get(&b).cloned());
                    if let Some(c) = cached {
                        for (k, v) in c {
                            writes.insert(k, v);
                        }
                    } else if let Some(func) = self
                        .lifecycle_frames
                        .iter()
                        .rev()
                        .find_map(|f| f.fn_decls.get(&b).cloned())
                    {
                        visited.insert(b);
                        let inner =
                            self.compute_fn_definite_outer_writes(&func, depth + 1, visited);
                        visited.remove(&b);
                        for (k, v) in inner {
                            writes.insert(k, v);
                        }
                    }
                }
            }
            Expr::Assign {
                target: AssignTarget::Member { .. } | AssignTarget::Index { .. },
                op: AssignOp::Assign,
                value,
            } => {
                self.analyze_expr_writes(value, target_scope, depth, visited, writes);
            }
            _ => {}
        }
    }

    pub(super) fn build_post_capture_env(
        &mut self,
        dc: &DeferredClosure,
        checked_fns: &HashSet<BindingId>,
    ) -> FlowEnv {
        let mut env = dc.def_env.clone();
        env.terminated = false;
        let mut mutated_after: HashSet<BindingId> = HashSet::new();
        let mut assigned_nullable_after: HashSet<BindingId> = HashSet::new();

        for entry in self.write_log.iter().skip(dc.capture_mark) {
            if entry.is_for_let_update {
                continue;
            }
            let b = entry.binding;
            if checked_fns.contains(&b) || b.0 as usize >= env.bindings.len() {
                continue;
            }
            mutated_after.insert(b);
            if self.store.is_nullable(entry.ty) {
                assigned_nullable_after.insert(b);
            }
            let cur = env.bindings[b.0 as usize];
            if cur != entry.ty {
                let joined = if (cur == TypeStore::UNKNOWN
                    && entry.ty != TypeStore::UNKNOWN
                    && matches!(
                        self.hir.bindings[b.0 as usize].kind,
                        lyze_hir::BindingKind::Const | lyze_hir::BindingKind::Let
                    ))
                    || (self.promoted_bindings.contains(&b)
                        && matches!(
                            self.store.get(cur),
                            crate::ty::Ty::Undefined | crate::ty::Ty::Null
                        )
                        && entry.ty != TypeStore::UNKNOWN
                        && !self.store.is_nullable(entry.ty))
                {
                    entry.ty
                } else if let (Some(na), Some(nb)) = (
                    self.store.as_num_domain(cur),
                    self.store.as_num_domain(entry.ty),
                ) {
                    self.store.refined_number(na.union(&nb))
                } else {
                    self.store.union([cur, entry.ty])
                };
                env.bindings[b.0 as usize] = joined;
                if let Some(rev) = env.bind_rev.get_mut(b.0 as usize) {
                    *rev = rev.wrapping_add(1);
                }
            }
        }

        for &(lb, is_let_header) in &dc.loop_vars {
            if is_let_header || lb.0 as usize >= env.bindings.len() {
                continue;
            }
            mutated_after.insert(lb);
            let cur = env.bindings[lb.0 as usize];
            if let Some(nd) = self.store.as_num_domain(cur) {
                let widened = nd.add(&NumDomain::singleton(1.0));
                let joined = nd.union(&widened);
                env.bindings[lb.0 as usize] = self.store.refined_number(joined);
                if let Some(rev) = env.bind_rev.get_mut(lb.0 as usize) {
                    *rev = rev.wrapping_add(1);
                }
            }
            env.heap_mut().upper_bounds.retain(|edge| edge.var != lb);
            env.path_upper_bounds.retain(|edge| edge.var != lb);
        }

        for entry in self.heap_mut_log.iter().skip(dc.heap_mut_mark) {
            if entry.alloc.0 as usize >= env.heap.facts.len() {
                continue;
            }
            env.heap_mut().invalidate_alloc(entry.alloc, &self.store);
        }

        if !mutated_after.is_empty() {
            env.path_narrowings.retain(|p, _| match p.root {
                crate::infer::flow::AccessRoot::Binding(b) => !mutated_after.contains(&b),
                crate::infer::flow::AccessRoot::This
                | crate::infer::flow::AccessRoot::Global(_) => true,
            });
            env.predicate_aliases
                .retain(|b, _| !mutated_after.contains(b));
            env.heap_mut()
                .upper_bounds
                .retain(|edge| !mutated_after.contains(&edge.var));
            env.path_upper_bounds
                .retain(|edge| !mutated_after.contains(&edge.var));
        }

        for &b in checked_fns {
            if !mutated_after.contains(&b)
                && let Some(&updated) = self.base_binding_types.get(b.0 as usize)
                && updated != TypeStore::UNKNOWN
                && (b.0 as usize) < env.bindings.len()
            {
                env.bindings[b.0 as usize] = updated;
            }
        }
        for frame in &self.lifecycle_frames {
            for &b in &frame.checked_fns {
                if !mutated_after.contains(&b)
                    && let Some(&updated) = self.base_binding_types.get(b.0 as usize)
                    && updated != TypeStore::UNKNOWN
                    && (b.0 as usize) < env.bindings.len()
                {
                    env.bindings[b.0 as usize] = updated;
                }
            }
        }
        for &b in &self.promoted_bindings {
            if !assigned_nullable_after.contains(&b)
                && (b.0 as usize) < env.bindings.len()
                && let Some(&promoted_ty) = self.base_binding_types.get(b.0 as usize)
                && promoted_ty != TypeStore::UNKNOWN
                && !self.store.is_nullable(promoted_ty)
                && self.store.is_nullable(env.bindings[b.0 as usize])
            {
                env.bindings[b.0 as usize] = promoted_ty;
                if let Some(rev) = env.bind_rev.get_mut(b.0 as usize) {
                    *rev = rev.wrapping_add(1);
                }
            }
        }
        for (idx, &updated) in self.base_binding_types.iter().enumerate() {
            if idx >= env.bindings.len() || updated == TypeStore::UNKNOWN {
                continue;
            }
            let b = BindingId(idx as u32);
            if matches!(self.hir.bindings[idx].kind, lyze_hir::BindingKind::Const)
                && !mutated_after.contains(&b)
                && updated != env.bindings[idx]
                && let crate::ty::Ty::Object(upd_obj) = self.store.get(updated)
                && upd_obj.nominal.is_none()
                && let crate::ty::Ty::Object(cur_obj) = self.store.get(env.bindings[idx])
                && cur_obj.nominal.is_none()
            {
                env.bindings[idx] = updated;
                if let Some(rev) = env.bind_rev.get_mut(idx) {
                    *rev = rev.wrapping_add(1);
                }
            }
        }
        for (i, binding) in self.hir.bindings.iter().enumerate() {
            if i >= env.bindings.len() {
                break;
            }
            let b_id = BindingId(i as u32);
            let is_immutable = binding.kind == lyze_hir::BindingKind::Const
                || !self.reassigned_bindings.contains(&b_id);
            if !is_immutable
                && matches!(self.store.get(env.bindings[i]), crate::ty::Ty::Null)
                && binding.scope != lyze_hir::ScopeId(0)
            {
                let cur = env.bindings[i];
                env.bindings[i] = self.store.union([cur, TypeStore::DYNAMIC_UNRESOLVED]);
            }
        }

        env
    }
}
