use std::collections::{HashMap, HashSet};

use lyze_hir::{AssignOp, AssignTarget, BindingId, Expr, FunctionData, Stmt, StmtId};

use crate::ty::{Ty, TypeId, TypeStore};

use super::{FlowEnv, InferCtx};

const MAX_SETUP_CALL_DEPTH: u8 = 3;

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
    pub(super) fn collect_top_level_fn_decls(&mut self, stmts: &[StmtId]) {
        for &stmt_id in stmts {
            self.collect_top_level_fn_decl(stmt_id);
        }
    }

    fn collect_top_level_fn_decl(&mut self, stmt_id: StmtId) {
        match self.hir.stmts[stmt_id.0 as usize].clone() {
            Stmt::FunctionDecl(func) => {
                if let Some(b) = func.name {
                    self.top_level_fn_decls.insert(b, func);
                    self.top_level_fn_order.push(b);
                }
            }
            Stmt::ExportNamed { decl: Some(d), .. } | Stmt::ExportDefault { decl: Some(d), .. } => {
                self.collect_top_level_fn_decl(d);
            }
            _ => {}
        }
    }

    pub(super) fn infer_root_stmt_list(&mut self, stmts: &[StmtId], env: &mut FlowEnv) {
        for &stmt_id in stmts {
            if env.terminated {
                break;
            }
            match self.hir.stmts[stmt_id.0 as usize].clone() {
                Stmt::FunctionDecl(func) => {
                    if func.name.is_some() {
                        continue;
                    }
                    self.infer_stmt(stmt_id, env);
                }
                Stmt::ExportNamed { decl: Some(d), .. }
                    if matches!(self.hir.stmts[d.0 as usize], Stmt::FunctionDecl(_)) =>
                {
                    if let Stmt::FunctionDecl(func) = &self.hir.stmts[d.0 as usize]
                        && func.name.is_some()
                    {
                        continue;
                    }
                    self.infer_stmt(stmt_id, env);
                }
                Stmt::ExportDefault { decl: Some(d), .. }
                    if matches!(self.hir.stmts[d.0 as usize], Stmt::FunctionDecl(_)) =>
                {
                    if let Stmt::FunctionDecl(func) = &self.hir.stmts[d.0 as usize]
                        && func.name.is_some()
                    {
                        continue;
                    }
                    self.infer_stmt(stmt_id, env);
                }
                _ => {
                    self.infer_stmt(stmt_id, env);
                }
            }
        }
        let order = self.top_level_fn_order.clone();
        for b in order {
            if self.checked_top_level_fns.contains(&b) {
                continue;
            }
            self.infer_top_level_fn_decl(b, env, false);
        }
    }

    pub(super) fn infer_top_level_fn_decl(
        &mut self,
        b: BindingId,
        env: &mut FlowEnv,
        is_sync_setup: bool,
    ) {
        if self.checked_top_level_fns.contains(&b) || self.in_setup_fn_stack.contains(&b) {
            return;
        }
        let Some(func) = self.top_level_fn_decls.get(&b).cloned() else {
            return;
        };
        let jsdoc = self.jsdoc_map.get(&b).copied();
        let harvested = self.harvest_fn_this_props(&func);
        if !harvested.is_empty() {
            let nom = self.ensure_fn_prototype_nominal(b, env);
            let mut inst_ty = self
                .store
                .nominal_instance_ty(nom)
                .unwrap_or_else(|| self.store.open_object(Vec::new(), None, Some(nom)));
            for prop in &harvested {
                inst_ty = self
                    .store
                    .merge_object_prop(inst_ty, prop, TypeStore::DYNAMIC_OPEN_PROP);
            }
            self.store.set_nominal_instance_ty(nom, inst_ty);
            self.fn_ctor_bindings.insert(b);
        }

        self.in_setup_fn_stack.insert(b);
        if is_sync_setup {
            self.setup_call_depth += 1;
        }
        let fn_ty = self.infer_function(&func, env, None, jsdoc);
        if is_sync_setup {
            self.setup_call_depth -= 1;
        }
        self.in_setup_fn_stack.remove(&b);
        self.checked_top_level_fns.insert(b);
        let existing_ty = env.get_binding(b);
        let merged_fn_ty = match (
            self.store.get(existing_ty).clone(),
            self.store.get(fn_ty).clone(),
        ) {
            (Ty::Callable(old_c), Ty::Callable(mut new_c)) => {
                for p in old_c.static_props {
                    if !new_c.static_props.iter().any(|np| np.name == p.name) {
                        new_c.static_props.push(p);
                    }
                }
                if new_c.prototype_ty.is_none() {
                    new_c.prototype_ty = old_c.prototype_ty;
                }
                if new_c.nominal.is_none() {
                    new_c.nominal = old_c.nominal;
                }
                self.store.callable(new_c)
            }
            (Ty::Object(obj), Ty::Callable(mut new_c)) if !obj.properties.is_empty() => {
                new_c.static_props = obj.properties;
                self.store.callable(new_c)
            }
            _ => fn_ty,
        };
        self.define_binding_both(env, b, merged_fn_ty);
        if self.hir.root_stmts.iter().any(|&sid| {
            matches!(
                self.hir.stmts[sid.0 as usize],
                Stmt::ExportDefault { decl: Some(d), .. }
                    if matches!(&self.hir.stmts[d.0 as usize], Stmt::FunctionDecl(f) if f.name == Some(b))
            )
        }) {
            self.default_export_ty = Some(fn_ty);
        }

        if is_sync_setup {
            let mut visited = HashSet::new();
            visited.insert(b);
            let writes = self.compute_fn_definite_outer_writes(&func, 0, &mut visited);
            self.setup_fn_writes.insert(b, writes);
        }
    }

    pub(super) fn maybe_run_sync_setup_call(
        &mut self,
        b: BindingId,
        env: &mut FlowEnv,
    ) -> Option<TypeId> {
        if self.setup_call_depth >= MAX_SETUP_CALL_DEPTH {
            return None;
        }
        if !self.top_level_fn_decls.contains_key(&b) {
            return None;
        }
        if self.in_setup_fn_stack.contains(&b) {
            return None;
        }

        let apply_writes = self.in_fn_depth == 0 || self.setup_call_depth > 0;
        let pre_types: HashMap<BindingId, TypeId> = if apply_writes {
            self.uninit_or_placeholder_bindings
                .iter()
                .copied()
                .map(|wb| (wb, env.get_binding(wb)))
                .collect()
        } else {
            HashMap::new()
        };

        if !self.checked_top_level_fns.contains(&b) {
            self.infer_top_level_fn_decl(b, env, apply_writes);
        }

        if apply_writes && let Some(writes) = self.setup_fn_writes.get(&b).cloned() {
            for (wb, written_ty) in writes {
                if !self.uninit_or_placeholder_bindings.contains(&wb) {
                    continue;
                }
                let Some(&pre_ty) = pre_types.get(&wb) else {
                    continue;
                };
                if !matches!(self.store.get(pre_ty), Ty::Undefined | Ty::Null) {
                    continue;
                }
                if self.store.is_nullable(written_ty) || written_ty == TypeStore::UNKNOWN {
                    continue;
                }
                env.set_binding(wb, written_ty);
                let idx = wb.0 as usize;
                if let Some(slot) = self.base_binding_types.get_mut(idx) {
                    *slot = written_ty;
                }
                if let Some(slot) = self.init_binding_types.get_mut(idx) {
                    *slot = written_ty;
                }
                self.uninit_or_placeholder_bindings.remove(&wb);
                if self.options.trace_flow {
                    let from_fn = self.hir.bindings[b.0 as usize].name.clone();
                    self.trace_event(
                        Some(wb),
                        None,
                        crate::trace::FlowEventKind::SetupPromote { from_fn },
                        written_ty,
                    );
                }
            }
        }
        self.base_binding_types
            .get(b.0 as usize)
            .copied()
            .filter(|&ty| ty != TypeStore::UNKNOWN)
    }

    fn compute_fn_definite_outer_writes(
        &mut self,
        func: &FunctionData,
        depth: u8,
        visited: &mut HashSet<BindingId>,
    ) -> HashMap<BindingId, TypeId> {
        let mut analysis = PathAnalysis::default();
        self.analyze_stmt_list_writes(&func.body, depth, visited, &mut analysis);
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
        depth: u8,
        visited: &mut HashSet<BindingId>,
        analysis: &mut PathAnalysis,
    ) {
        for &sid in stmts {
            if analysis.terminated {
                break;
            }
            self.analyze_stmt_writes(sid, depth, visited, analysis);
        }
    }

    fn analyze_stmt_writes(
        &mut self,
        sid: StmtId,
        depth: u8,
        visited: &mut HashSet<BindingId>,
        analysis: &mut PathAnalysis,
    ) {
        match self.hir.stmts[sid.0 as usize].clone() {
            Stmt::Expr(eid) => self.analyze_expr_writes(eid, depth, visited, &mut analysis.current),
            Stmt::Block(stmts) => self.analyze_stmt_list_writes(&stmts, depth, visited, analysis),
            Stmt::Return(_) => {
                analysis.normal_returns.push(analysis.current.clone());
                analysis.terminated = true;
            }
            Stmt::Throw(_) => {
                analysis.terminated = true;
            }
            Stmt::If {
                consequent,
                alternate,
                ..
            } => {
                let mut then_a = PathAnalysis::from_writes(analysis.current.clone());
                self.analyze_stmt_writes(consequent, depth, visited, &mut then_a);
                let mut else_a = PathAnalysis::from_writes(analysis.current.clone());
                if let Some(alt) = alternate {
                    self.analyze_stmt_writes(alt, depth, visited, &mut else_a);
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
                        analysis.current =
                            intersect_write_maps(&mut self.store, &then_a.current, &else_a.current);
                    }
                }
            }
            _ => {}
        }
    }

    fn analyze_expr_writes(
        &mut self,
        eid: lyze_hir::ExprId,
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
                if self.hir.bindings[b.0 as usize].scope == lyze_hir::ScopeId(0) {
                    let val_ty = self.expr_types[value.0 as usize];
                    if val_ty != TypeStore::UNKNOWN && !self.store.is_nullable(val_ty) {
                        writes.insert(b, val_ty);
                    } else if self.store.is_nullable(val_ty) {
                        writes.remove(&b);
                    }
                }
                self.analyze_expr_writes(value, depth, visited, writes);
            }
            Expr::Await(inner) => {
                self.analyze_expr_writes(inner, depth, visited, writes);
            }
            Expr::Call { callee, .. } => {
                if depth < MAX_SETUP_CALL_DEPTH
                    && let Expr::Ident { ref_id } = self.hir.exprs[callee.0 as usize]
                    && let Some(b) = self.hir.references[ref_id.0 as usize].resolved
                    && !visited.contains(&b)
                {
                    if let Some(cached) = self.setup_fn_writes.get(&b).cloned() {
                        for (k, v) in cached {
                            writes.insert(k, v);
                        }
                    } else if let Some(func) = self.top_level_fn_decls.get(&b).cloned() {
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
            _ => {}
        }
    }
}
