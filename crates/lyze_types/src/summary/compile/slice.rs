use std::collections::{BTreeMap, HashMap, HashSet};

use lyze_hir::{BinaryOp, BindingId, Expr, ExprId, Pattern, Stmt, StmtId};

use crate::domain::{CmpMask, NanState};
use crate::ty::{ExportedTy, TypeId, export_ty};

use super::super::ir::{
    BddArena, ErrShape, EscapeKind, ExportedFnSummary, GuardAtom, GuardId, GuardedThrow,
    MAX_SYM_NODES, SymBinOp, SymId, SymNode, SymUnaryOp, ThrowKind,
};
use super::{CompiledSummary, SummaryCompiler};

impl<'a> SummaryCompiler<'a> {
    pub(super) fn compile_stmt_list(
        &mut self,
        stmts: &[StmtId],
        mut path_guard: GuardId,
    ) -> GuardId {
        for &sid in stmts {
            if self.bdd.is_false(path_guard) {
                break;
            }
            path_guard = self.compile_stmt(sid, path_guard);
        }
        path_guard
    }

    fn compile_stmt(&mut self, stmt_id: StmtId, path_guard: GuardId) -> GuardId {
        let stmt = self.hir.stmts[stmt_id.0 as usize].clone();
        match stmt {
            Stmt::Block(stmts) => self.compile_stmt_list(&stmts, path_guard),
            Stmt::Expr(eid) => {
                let _ = self.compile_expr(eid, path_guard);
                path_guard
            }
            Stmt::VarDecl { declarators, .. } => {
                for decl in declarators {
                    if let (Pattern::Ident(b), Some(init)) = (&decl.pattern, decl.init) {
                        let s = self.compile_expr(init, path_guard);
                        self.local_syms.insert(*b, s);
                    }
                }
                path_guard
            }
            Stmt::If {
                test,
                consequent,
                alternate,
            } => {
                let cond = self.compile_guard(test);
                let ncond = self.bdd.not(cond);
                let then_in = self.bdd.and(path_guard, cond);
                let else_in = self.bdd.and(path_guard, ncond);

                let saved = self.local_syms.clone();
                let saved_field_syms = self.this_field_syms.clone();
                let saved_field_deltas = self.this_field_deltas.clone();
                let then_out = self.compile_stmt(consequent, then_in);
                let then_locals = std::mem::replace(&mut self.local_syms, saved);
                let then_field_syms =
                    std::mem::replace(&mut self.this_field_syms, saved_field_syms);
                let then_field_deltas =
                    std::mem::replace(&mut self.this_field_deltas, saved_field_deltas);

                let else_out = if let Some(alt) = alternate {
                    self.compile_stmt(alt, else_in)
                } else {
                    else_in
                };
                let else_locals = self.local_syms.clone();
                let else_field_syms = self.this_field_syms.clone();
                let else_field_deltas = self.this_field_deltas.clone();

                let mut merged = HashMap::new();
                for (b, &es) in &else_locals {
                    if let Some(&ts) = then_locals.get(b) {
                        if ts == es || self.bdd.is_false(then_out) {
                            merged.insert(*b, es);
                        } else if self.bdd.is_false(else_out) {
                            merged.insert(*b, ts);
                        } else {
                            let phi = self
                                .intern_node(SymNode::Phi(vec![(then_out, ts), (else_out, es)]));
                            merged.insert(*b, phi);
                        }
                    } else {
                        merged.insert(*b, es);
                    }
                }
                self.local_syms = merged;
                if !self.bdd.is_false(then_out) && self.bdd.is_false(else_out) {
                    self.this_field_syms = then_field_syms;
                    self.this_field_deltas = then_field_deltas;
                } else if self.bdd.is_false(then_out) && !self.bdd.is_false(else_out) {
                    self.this_field_syms = else_field_syms;
                    self.this_field_deltas = else_field_deltas;
                } else {
                    let mut merged_fields = BTreeMap::new();
                    for (k, &vs) in &else_field_syms {
                        if let Some(&ts) = then_field_syms.get(k) {
                            if ts == vs {
                                merged_fields.insert(k.clone(), vs);
                            } else {
                                let phi = self.intern_node(SymNode::Phi(vec![
                                    (then_out, ts),
                                    (else_out, vs),
                                ]));
                                merged_fields.insert(k.clone(), phi);
                            }
                        }
                    }
                    self.this_field_syms = merged_fields;
                    self.this_field_deltas = then_field_deltas
                        .into_iter()
                        .filter(|d| else_field_deltas.contains(d))
                        .collect();
                }
                self.bdd.or(then_out, else_out)
            }
            Stmt::Return(expr_opt) => {
                let sym = if let Some(eid) = expr_opt {
                    self.compile_expr(eid, path_guard)
                } else {
                    self.intern_const(ExportedTy::Void)
                };
                if let Some(pidx) = self.sym_param_index(sym) {
                    self.contracts[pidx].escape = EscapeKind::ReturnAlias;
                }
                self.returns
                    .push((path_guard, sym, self.this_field_deltas.clone()));
                self.can_return = self.bdd.or(self.can_return, path_guard);
                GuardId::FALSE
            }
            Stmt::Throw(expr_id) => {
                let (err_shape, msg_opt) = self.extract_thrown_error(expr_id);
                if let Some(msg) = msg_opt {
                    self.record_throw_message(err_shape.display_name(), &msg);
                }
                let kind = if self.guard_has_typeof(path_guard) {
                    ThrowKind::GuardCheck
                } else {
                    ThrowKind::DomainFailure
                };
                self.push_throw(path_guard, err_shape, kind);
                GuardId::FALSE
            }
            Stmt::Try {
                block,
                catch_param,
                catch_body,
                finally_body,
            } => {
                self.throw_frames.push(Vec::new());
                let try_out = self.compile_stmt_list(&block, path_guard);
                let mut caught = self.throw_frames.pop().unwrap_or_default();

                let mut out_guard = try_out;
                if let Some(cb) = catch_body {
                    let caught_guard = caught
                        .iter()
                        .fold(GuardId::FALSE, |acc, gt| self.bdd.or(acc, gt.guard));
                    if let Some(cp) = catch_param
                        && !caught.is_empty()
                    {
                        self.compile_catch_with_subtraction(cp, &cb, &mut caught, caught_guard);
                        for gt in caught {
                            self.push_throw(gt.guard, gt.err_shape, gt.kind);
                        }
                    } else {
                        let _ = self.compile_stmt_list(&cb, caught_guard);
                    }
                    out_guard = self.bdd.or(out_guard, caught_guard);
                } else {
                    for gt in caught {
                        self.push_throw(gt.guard, gt.err_shape, gt.kind);
                    }
                }
                if let Some(fb) = finally_body {
                    out_guard = self.compile_stmt_list(&fb, out_guard);
                }
                out_guard
            }
            _ => path_guard,
        }
    }

    fn compile_catch_with_subtraction(
        &mut self,
        catch_param: BindingId,
        catch_body: &[StmtId],
        caught: &mut Vec<GuardedThrow>,
        caught_guard: GuardId,
    ) {
        let mut subtracted: HashSet<Box<str>> = HashSet::new();
        for &sid in catch_body {
            match &self.hir.stmts[sid.0 as usize] {
                Stmt::If {
                    test,
                    consequent,
                    alternate: None,
                } => {
                    if let Expr::Binary {
                        op: BinaryOp::Instanceof,
                        left,
                        right,
                    } = &self.hir.exprs[test.0 as usize]
                        && let Expr::Ident { ref_id: lr } = &self.hir.exprs[left.0 as usize]
                        && self.hir.references[lr.0 as usize].resolved == Some(catch_param)
                        && let Expr::Ident { ref_id: rr } = &self.hir.exprs[right.0 as usize]
                    {
                        let err_name = self.hir.references[rr.0 as usize].name.clone();
                        let sym = self.compile_stmt(*consequent, caught_guard);
                        if self.bdd.is_false(sym) {
                            subtracted.insert(err_name);
                        }
                    } else {
                        let _ = self.compile_stmt(sid, caught_guard);
                    }
                }
                Stmt::Throw(eid) => {
                    if let Expr::Ident { ref_id } = &self.hir.exprs[eid.0 as usize]
                        && self.hir.references[ref_id.0 as usize].resolved == Some(catch_param)
                    {
                        caught.retain(|gt| !subtracted.contains(gt.err_shape.display_name()));
                        return;
                    }
                    let _ = self.compile_stmt(sid, caught_guard);
                }
                _ => {
                    let _ = self.compile_stmt(sid, caught_guard);
                }
            }
        }
        caught.clear();
    }

    fn extract_thrown_error(&self, expr_id: ExprId) -> (ErrShape, Option<String>) {
        match &self.hir.exprs[expr_id.0 as usize] {
            Expr::New { callee, args } => {
                if let Expr::Ident { ref_id } = &self.hir.exprs[callee.0 as usize] {
                    let name = self.hir.references[ref_id.0 as usize].name.clone();
                    let msg = args
                        .first()
                        .and_then(|&a| match &self.hir.exprs[a.0 as usize] {
                            Expr::Str(s) => Some(s.to_string()),
                            _ => None,
                        });
                    return (ErrShape::Nominal(name), msg);
                }
                (ErrShape::Nominal("Error".into()), None)
            }
            Expr::Str(s) => (ErrShape::Arbitrary(ExportedTy::String), Some(s.to_string())),
            _ => (ErrShape::Nominal("Error".into()), None),
        }
    }

    fn guard_has_typeof(&self, g: GuardId) -> bool {
        let mut atoms = Vec::new();
        self.bdd.collect_atoms(g, &mut atoms);
        atoms.into_iter().any(|idx| {
            matches!(
                self.bdd.atoms.get(idx as usize),
                Some(GuardAtom::TypeOf { .. })
            )
        })
    }

    pub(super) fn import_callee_guard(
        &mut self,
        callee_bdd: &BddArena,
        g: GuardId,
        arg_syms: &[SymId],
    ) -> GuardId {
        if g == GuardId::FALSE {
            return GuardId::FALSE;
        }
        if g == GuardId::TRUE {
            return GuardId::TRUE;
        }
        let Some(node) = callee_bdd.node(g).cloned() else {
            return GuardId::TRUE;
        };
        let Some(atom) = callee_bdd.atoms.get(node.atom_idx as usize).cloned() else {
            return GuardId::TRUE;
        };
        let remapped = atom.remap_syms(|s| {
            arg_syms
                .get(s.0 as usize)
                .copied()
                .unwrap_or_else(|| self.intern_const(ExportedTy::Unknown))
        });
        let a_id = self.bdd.atom(remapped);
        let na_id = self.bdd.not(a_id);
        let hi = self.import_callee_guard(callee_bdd, node.high, arg_syms);
        let lo = self.import_callee_guard(callee_bdd, node.low, arg_syms);
        let t = self.bdd.and(a_id, hi);
        let f = self.bdd.and(na_id, lo);
        self.bdd.or(t, f)
    }

    fn merge_throws(&mut self) {
        let mut merged: BTreeMap<(Box<str>, bool), (GuardId, ErrShape, ThrowKind)> =
            BTreeMap::new();
        let old = std::mem::take(&mut self.throws);
        for gt in old {
            let key = (
                gt.err_shape.display_name().into(),
                matches!(gt.kind, ThrowKind::GuardCheck),
            );
            if let Some((g, _, _)) = merged.get_mut(&key) {
                *g = self.bdd.or(*g, gt.guard);
            } else {
                merged.insert(key, (gt.guard, gt.err_shape, gt.kind));
            }
        }
        self.throws = merged
            .into_values()
            .filter(|(g, _, _)| !self.bdd.is_false(*g))
            .map(|(guard, err_shape, kind)| GuardedThrow {
                guard,
                err_shape,
                kind,
            })
            .collect();
    }

    fn compute_pred_corr(&mut self) -> Option<(GuardId, GuardId)> {
        if self.returns.is_empty() {
            return None;
        }
        let mut when_true = GuardId::FALSE;
        let mut when_false = GuardId::FALSE;
        let returns = self.returns.clone();
        for (g, s, _) in returns {
            match self.nodes.get(s.0 as usize).cloned() {
                Some(SymNode::Const(ExportedTy::BoolLiteral(true))) => {
                    when_true = self.bdd.or(when_true, g);
                }
                Some(SymNode::Const(ExportedTy::BoolLiteral(false))) => {
                    when_false = self.bdd.or(when_false, g);
                }
                Some(SymNode::Binary { op, lhs, rhs })
                    if matches!(
                        op,
                        SymBinOp::StrictEq
                            | SymBinOp::StrictNeq
                            | SymBinOp::Eq
                            | SymBinOp::Neq
                            | SymBinOp::Lt
                            | SymBinOp::Lte
                            | SymBinOp::Gt
                            | SymBinOp::Gte
                            | SymBinOp::Instanceof
                    ) =>
                {
                    let cond = self.sym_to_guard(op, lhs, rhs)?;
                    let ncond = self.bdd.not(cond);
                    let t = self.bdd.and(g, cond);
                    let f = self.bdd.and(g, ncond);
                    when_true = self.bdd.or(when_true, t);
                    when_false = self.bdd.or(when_false, f);
                }
                _ => return None,
            }
        }
        if self.bdd.is_false(when_true) && self.bdd.is_false(when_false) {
            return None;
        }
        Some((when_true, when_false))
    }

    fn sym_to_guard(&mut self, op: SymBinOp, lhs: SymId, rhs: SymId) -> Option<GuardId> {
        if matches!(op, SymBinOp::StrictEq | SymBinOp::StrictNeq)
            && let Some(SymNode::Unary {
                op: SymUnaryOp::Typeof,
                arg,
            }) = self.nodes.get(lhs.0 as usize).cloned()
            && let Some(SymNode::Const(ExportedTy::StringLiteral(tag))) =
                self.nodes.get(rhs.0 as usize).cloned()
        {
            let a = self.bdd.atom(GuardAtom::TypeOf { sym: arg, tag });
            return Some(if op == SymBinOp::StrictNeq {
                self.bdd.not(a)
            } else {
                a
            });
        }
        let mask = match op {
            SymBinOp::Lt => CmpMask::lt(),
            SymBinOp::Lte => CmpMask::lte(),
            SymBinOp::Gt => CmpMask::gt(),
            SymBinOp::Gte => CmpMask::gte(),
            SymBinOp::StrictEq => CmpMask::eq(),
            SymBinOp::StrictNeq => CmpMask::eq().complement(),
            _ => return None,
        };
        Some(self.bdd.atom(GuardAtom::RelCmp { mask, lhs, rhs }))
    }

    pub(super) fn finish(mut self, jsdoc_throws: &[TypeId]) -> CompiledSummary {
        self.merge_throws();
        let pred_corr = self.compute_pred_corr();
        let post_guard = self.can_return;

        let mut roots: Vec<GuardId> = vec![self.can_return, post_guard];
        for &(g, _, _) in &self.returns {
            roots.push(g);
        }
        for gt in &self.throws {
            roots.push(gt.guard);
        }
        if let Some((wt, wf)) = pred_corr {
            roots.push(wt);
            roots.push(wf);
        }

        let mut reachable: HashSet<SymId> = HashSet::new();
        let mut worklist: Vec<SymId> = Vec::new();
        for &(_, s, _) in &self.returns {
            if reachable.insert(s) {
                worklist.push(s);
            }
        }
        for &r in &roots {
            self.bdd.collect_syms(r, &mut |s| {
                if reachable.insert(s) {
                    worklist.push(s);
                }
            });
        }

        while let Some(s) = worklist.pop() {
            if let Some(node) = self.nodes.get(s.0 as usize) {
                match node {
                    SymNode::Prop { base, .. } => {
                        if reachable.insert(*base) {
                            worklist.push(*base);
                        }
                    }
                    SymNode::Unary { arg, .. } => {
                        if reachable.insert(*arg) {
                            worklist.push(*arg);
                        }
                    }
                    SymNode::Binary { lhs, rhs, .. } => {
                        if reachable.insert(*lhs) {
                            worklist.push(*lhs);
                        }
                        if reachable.insert(*rhs) {
                            worklist.push(*rhs);
                        }
                    }
                    SymNode::CallMethod { receiver, args, .. } => {
                        if reachable.insert(*receiver) {
                            worklist.push(*receiver);
                        }
                        for &a in args {
                            if reachable.insert(a) {
                                worklist.push(a);
                            }
                        }
                    }
                    SymNode::CallCallee { args, .. } => {
                        for &a in args {
                            if reachable.insert(a) {
                                worklist.push(a);
                            }
                        }
                    }
                    SymNode::Phi(arms) => {
                        for &(g, sym) in arms {
                            self.bdd.collect_syms(g, &mut |gs| {
                                if reachable.insert(gs) {
                                    worklist.push(gs);
                                }
                            });
                            if reachable.insert(sym) {
                                worklist.push(sym);
                            }
                        }
                    }
                    SymNode::Const(_) | SymNode::Param(_) | SymNode::This => {}
                }
            }
        }

        let mut kept: Vec<SymId> = reachable.into_iter().collect();
        kept.sort_by_key(|s| s.0);
        if kept.len() > MAX_SYM_NODES {
            kept.truncate(MAX_SYM_NODES);
        }

        let mut sym_map: HashMap<SymId, SymId> = HashMap::new();
        let mut new_nodes: Vec<SymNode> = Vec::with_capacity(kept.len());
        for old_id in kept {
            let new_id = SymId(new_nodes.len() as u16);
            sym_map.insert(old_id, new_id);
            new_nodes.push(self.nodes[old_id.0 as usize].clone());
        }

        let remap_sym = |s: SymId| sym_map.get(&s).copied().unwrap_or(SymId(0));

        let (new_bdd, guard_map) = self.bdd.rebuild_canonical(&roots, remap_sym);
        let remap_g = |g: GuardId| guard_map.get(&g).copied().unwrap_or(GuardId::TRUE);

        for node in &mut new_nodes {
            match node {
                SymNode::Prop { base, .. } => *base = remap_sym(*base),
                SymNode::Unary { arg, .. } => *arg = remap_sym(*arg),
                SymNode::Binary { lhs, rhs, .. } => {
                    *lhs = remap_sym(*lhs);
                    *rhs = remap_sym(*rhs);
                }
                SymNode::CallMethod { receiver, args, .. } => {
                    *receiver = remap_sym(*receiver);
                    for a in args {
                        *a = remap_sym(*a);
                    }
                }
                SymNode::CallCallee { args, .. } => {
                    for a in args {
                        *a = remap_sym(*a);
                    }
                }
                SymNode::Phi(arms) => {
                    for (g, s) in arms {
                        *g = remap_g(*g);
                        *s = remap_sym(*s);
                    }
                }
                SymNode::Const(_) | SymNode::Param(_) | SymNode::This => {}
            }
        }

        let returns = self
            .returns
            .into_iter()
            .map(|(g, s, delta)| (remap_g(g), remap_sym(s), delta))
            .collect();
        let can_return = remap_g(self.can_return);
        let post_guard = remap_g(post_guard);
        let throws: Vec<GuardedThrow> = self
            .throws
            .into_iter()
            .map(|gt| GuardedThrow {
                guard: remap_g(gt.guard),
                err_shape: gt.err_shape,
                kind: gt.kind,
            })
            .collect();
        let pred_corr = pred_corr.map(|(wt, wf)| (remap_g(wt), remap_g(wf)));

        let mut declared_throws: Vec<Box<str>> = throws
            .iter()
            .map(|gt| gt.err_shape.display_name().into())
            .collect();
        for &tid in jsdoc_throws {
            let exp = export_ty(self.store, tid);
            if let ExportedTy::Object(obj) = exp
                && let Some(nom) = obj.nominal_name
            {
                declared_throws.push(nom);
            }
        }
        declared_throws.sort();
        declared_throws.dedup();

        let _ = NanState::Absent;

        CompiledSummary {
            summary: ExportedFnSummary {
                nodes: new_nodes,
                bdd: new_bdd,
                returns,
                can_return,
                throws,
                post_guard,
                pred_corr,
                params: self.contracts,
                is_async: self.is_async,
            },
            throw_messages: self.throw_messages,
            declared_throws,
        }
    }
}
