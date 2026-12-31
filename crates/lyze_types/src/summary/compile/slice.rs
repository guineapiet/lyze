use std::collections::{BTreeMap, HashSet};

use rustc_hash::FxHashMap;

use lyze_hir::{BinaryOp, BindingId, Expr, ExprId, Pattern, Stmt, StmtId};

use crate::domain::CmpMask;
use crate::ty::ExportedTy;

use super::super::ir::{
    BddArena, ErrShape, EscapeKind, GuardAtom, GuardId, GuardedThrow, SymBinOp, SymId, SymNode,
    SymUnaryOp, ThrowKind,
};
use super::BreakFrame;
use super::SummaryCompiler;
use super::finish::union_exported_ty;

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
                let cond_has_typeof = self.guard_has_typeof(cond);
                let then_in = self.bdd.and(path_guard, cond);
                let else_in = self.bdd.and(path_guard, ncond);

                let saved = self.local_syms.clone();
                let saved_field_syms = self.this_field_syms.clone();
                let saved_field_deltas = self.this_field_deltas.clone();
                let saved_branch_deltas = self.branch_field_deltas.clone();
                let saved_typeof = self.in_typeof_branch;
                self.in_typeof_branch = cond_has_typeof;
                let then_out = self.compile_stmt(consequent, then_in);
                self.in_typeof_branch = saved_typeof;
                let then_locals = std::mem::replace(&mut self.local_syms, saved);
                let then_field_syms =
                    std::mem::replace(&mut self.this_field_syms, saved_field_syms.clone());
                let then_field_deltas =
                    std::mem::replace(&mut self.this_field_deltas, saved_field_deltas.clone());
                let then_branch_deltas =
                    std::mem::replace(&mut self.branch_field_deltas, saved_branch_deltas);

                let else_out = if let Some(alt) = alternate {
                    self.in_typeof_branch = cond_has_typeof;
                    let res = self.compile_stmt(alt, else_in);
                    self.in_typeof_branch = saved_typeof;
                    res
                } else {
                    else_in
                };
                let else_locals = self.local_syms.clone();
                let else_field_syms = self.this_field_syms.clone();
                let else_field_deltas = self.this_field_deltas.clone();
                let else_branch_deltas = self.branch_field_deltas.clone();

                let mut merged = FxHashMap::default();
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
                    self.branch_field_deltas = then_branch_deltas;
                } else if self.bdd.is_false(then_out) && !self.bdd.is_false(else_out) {
                    self.this_field_syms = else_field_syms;
                    self.this_field_deltas = else_field_deltas;
                    self.branch_field_deltas = else_branch_deltas;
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
                        } else if let Some(&pre) = saved_field_syms.get(k) {
                            if pre == vs {
                                merged_fields.insert(k.clone(), vs);
                            } else {
                                let phi = self.intern_node(SymNode::Phi(vec![
                                    (then_out, pre),
                                    (else_out, vs),
                                ]));
                                merged_fields.insert(k.clone(), phi);
                            }
                        }
                    }
                    for (k, &ts) in &then_field_syms {
                        if !else_field_syms.contains_key(k)
                            && let Some(&pre) = saved_field_syms.get(k)
                        {
                            if pre == ts {
                                merged_fields.insert(k.clone(), ts);
                            } else {
                                let phi = self.intern_node(SymNode::Phi(vec![
                                    (then_out, ts),
                                    (else_out, pre),
                                ]));
                                merged_fields.insert(k.clone(), phi);
                            }
                        }
                    }
                    self.this_field_syms = merged_fields;
                    let mut merged_deltas = Vec::new();
                    let mut seen_keys = HashSet::new();
                    for (k, ty_a) in &then_field_deltas {
                        if !seen_keys.insert(k.clone()) {
                            continue;
                        }
                        if let Some((_, ty_b)) = else_field_deltas.iter().find(|(ek, _)| ek == k) {
                            let merged = if ty_a == ty_b {
                                ty_a.clone()
                            } else {
                                union_exported_ty(ty_a.clone(), ty_b.clone())
                            };
                            merged_deltas.push((k.clone(), merged));
                        } else if let Some((_, pre_ty)) =
                            saved_field_deltas.iter().find(|(sk, _)| sk == k)
                        {
                            merged_deltas
                                .push((k.clone(), union_exported_ty(pre_ty.clone(), ty_a.clone())));
                        } else {
                            merged_deltas.push((k.clone(), ExportedTy::Unknown));
                        }
                    }
                    for (k, ty_b) in &else_field_deltas {
                        if !seen_keys.insert(k.clone()) {
                            continue;
                        }
                        if let Some((_, pre_ty)) = saved_field_deltas.iter().find(|(sk, _)| sk == k)
                        {
                            merged_deltas
                                .push((k.clone(), union_exported_ty(pre_ty.clone(), ty_b.clone())));
                        } else {
                            merged_deltas.push((k.clone(), ExportedTy::Unknown));
                        }
                    }
                    self.this_field_deltas = merged_deltas;
                    if then_field_deltas != else_field_deltas
                        || !then_branch_deltas.is_empty()
                        || !else_branch_deltas.is_empty()
                    {
                        let mut next_branches = Vec::new();
                        if then_branch_deltas.is_empty() {
                            if !self.bdd.is_false(then_out) {
                                next_branches.push((then_out, then_field_deltas));
                            }
                        } else {
                            for (g, d) in then_branch_deltas {
                                let cg = self.bdd.and(then_out, g);
                                if !self.bdd.is_false(cg) {
                                    next_branches.push((cg, d));
                                }
                            }
                        }
                        if else_branch_deltas.is_empty() {
                            if !self.bdd.is_false(else_out) {
                                next_branches.push((else_out, else_field_deltas));
                            }
                        } else {
                            for (g, d) in else_branch_deltas {
                                let cg = self.bdd.and(else_out, g);
                                if !self.bdd.is_false(cg) {
                                    next_branches.push((cg, d));
                                }
                            }
                        }
                        if next_branches.len() <= 8 {
                            self.branch_field_deltas = next_branches;
                        } else {
                            self.branch_field_deltas.clear();
                        }
                    } else {
                        self.branch_field_deltas.clear();
                    }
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
                let kind = if self.in_typeof_branch {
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
            Stmt::For {
                init,
                test,
                update,
                body,
            } => {
                if let Some(i) = init {
                    self.havoc_written_in_stmt(i);
                }
                if let Some(t) = test {
                    self.havoc_written_in_expr(t);
                }
                if let Some(u) = update {
                    self.havoc_written_in_expr(u);
                }
                self.break_frames.push(BreakFrame::Loop);
                self.havoc_written_in_stmt(body);
                self.break_frames.pop();
                path_guard
            }
            Stmt::ForIn { right, body, .. } | Stmt::ForOf { right, body, .. } => {
                self.havoc_written_in_expr(right);
                self.break_frames.push(BreakFrame::Loop);
                self.havoc_written_in_stmt(body);
                self.break_frames.pop();
                path_guard
            }
            Stmt::Labeled { body, .. } => {
                self.havoc_written_in_stmt(body);
                path_guard
            }
            Stmt::While { test, body } | Stmt::DoWhile { test, body } => {
                self.havoc_written_in_expr(test);
                self.break_frames.push(BreakFrame::Loop);
                self.havoc_written_in_stmt(body);
                self.break_frames.pop();
                path_guard
            }
            Stmt::Break(None) => {
                if let Some(BreakFrame::Switch(exit)) = self.break_frames.last_mut() {
                    *exit = self.bdd.or(*exit, path_guard);
                    GuardId::FALSE
                } else {
                    path_guard
                }
            }
            Stmt::Switch {
                discriminant,
                cases,
            } => {
                let disc_sym = self.compile_expr(discriminant, path_guard);
                let mut remaining_guard = path_guard;
                let mut fallthrough_guard = GuardId::FALSE;
                let mut has_default = false;
                self.break_frames.push(BreakFrame::Switch(GuardId::FALSE));

                let mut default_idx = None;
                let mut case_match_guards: Vec<GuardId> = Vec::with_capacity(cases.len());
                for (i, case) in cases.iter().enumerate() {
                    if let Some(t) = case.test {
                        let test_sym = self.compile_expr(t, path_guard);
                        let eq_atom = self.bdd.atom(GuardAtom::RelCmp {
                            mask: CmpMask::eq(),
                            lhs: disc_sym,
                            rhs: test_sym,
                        });
                        let match_g = self.bdd.and(remaining_guard, eq_atom);
                        let not_eq = self.bdd.not(eq_atom);
                        remaining_guard = self.bdd.and(remaining_guard, not_eq);
                        case_match_guards.push(match_g);
                    } else {
                        has_default = true;
                        default_idx = Some(i);
                        case_match_guards.push(GuardId::FALSE);
                    }
                }
                if let Some(di) = default_idx {
                    case_match_guards[di] = remaining_guard;
                }

                let saved_locals = self.local_syms.clone();
                let saved_field_syms = self.this_field_syms.clone();
                let saved_field_deltas = self.this_field_deltas.clone();
                let saved_branch_deltas = self.branch_field_deltas.clone();

                let mut exit_guard = GuardId::FALSE;
                for (i, case) in cases.iter().enumerate() {
                    let entry_g = self.bdd.or(case_match_guards[i], fallthrough_guard);
                    if self.bdd.is_false(entry_g) {
                        fallthrough_guard = GuardId::FALSE;
                        continue;
                    }
                    let case_out = self.compile_stmt_list(&case.stmts, entry_g);
                    fallthrough_guard = case_out;
                    let case_locals = self.local_syms.clone();
                    for (b, s) in &saved_locals {
                        if let Some(&cs) = case_locals.get(b)
                            && cs != *s
                        {
                            self.local_syms.insert(*b, s.to_owned());
                        }
                    }
                    self.this_field_syms = saved_field_syms.clone();
                    self.this_field_deltas = saved_field_deltas.clone();
                    self.branch_field_deltas = saved_branch_deltas.clone();
                }
                if let Some(BreakFrame::Switch(brk)) = self.break_frames.pop() {
                    exit_guard = self.bdd.or(exit_guard, brk);
                }
                exit_guard = self.bdd.or(exit_guard, fallthrough_guard);
                if !has_default {
                    exit_guard = self.bdd.or(exit_guard, remaining_guard);
                }
                self.local_syms = saved_locals;
                self.this_field_syms = saved_field_syms;
                self.this_field_deltas = saved_field_deltas;
                self.branch_field_deltas = saved_branch_deltas;
                exit_guard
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
        let mut rethrown: HashSet<Box<str>> = HashSet::new();
        let mut swallowed: HashSet<Box<str>> = HashSet::new();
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
                        let err_name = self.hir.references[rr.0 as usize]
                            .resolved
                            .map(|b| self.hir.bindings[b.0 as usize].name.clone())
                            .unwrap_or_else(|| self.hir.references[rr.0 as usize].name.clone());
                        let is_rethrow = match &self.hir.stmts[consequent.0 as usize] {
                            Stmt::Throw(eid) => matches!(
                                &self.hir.exprs[eid.0 as usize],
                                Expr::Ident { ref_id }
                                    if self.hir.references[ref_id.0 as usize].resolved == Some(catch_param)
                            ),
                            Stmt::Block(stmts) if stmts.len() == 1 => matches!(
                                &self.hir.stmts[stmts[0].0 as usize],
                                Stmt::Throw(eid)
                                    if matches!(
                                        &self.hir.exprs[eid.0 as usize],
                                        Expr::Ident { ref_id }
                                            if self.hir.references[ref_id.0 as usize].resolved == Some(catch_param)
                                    )
                            ),
                            _ => false,
                        };
                        if is_rethrow {
                            rethrown.insert(err_name);
                        } else {
                            let sym = self.compile_stmt(*consequent, caught_guard);
                            if self.bdd.is_false(sym) {
                                swallowed.insert(err_name);
                            }
                        }
                    } else {
                        let _ = self.compile_stmt(sid, caught_guard);
                    }
                }
                Stmt::Throw(eid) => {
                    if let Expr::Ident { ref_id } = &self.hir.exprs[eid.0 as usize]
                        && self.hir.references[ref_id.0 as usize].resolved == Some(catch_param)
                    {
                        caught.retain(|gt| !swallowed.contains(gt.err_shape.display_name()));
                        return;
                    }
                    let _ = self.compile_stmt(sid, caught_guard);
                }
                _ => {
                    let _ = self.compile_stmt(sid, caught_guard);
                }
            }
        }
        caught.retain(|gt| rethrown.contains(gt.err_shape.display_name()));
    }

    fn extract_thrown_error(&self, expr_id: ExprId) -> (ErrShape, Option<String>) {
        match &self.hir.exprs[expr_id.0 as usize] {
            Expr::New { callee, args } => {
                if let Expr::Ident { ref_id } = &self.hir.exprs[callee.0 as usize] {
                    let name = self.hir.references[ref_id.0 as usize].name.clone();
                    let msg =
                        args.first()
                            .and_then(|&a| match &self.hir.exprs[a.expr_id().0 as usize] {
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
        callee_nodes: &[SymNode],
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
        let remapped = atom.remap_syms(|s| match callee_nodes.get(s.0 as usize) {
            Some(SymNode::Param(pidx)) => arg_syms
                .get(*pidx as usize)
                .copied()
                .unwrap_or_else(|| self.intern_const(ExportedTy::Undefined)),
            Some(SymNode::Const(exp)) => self.intern_const(exp.clone()),
            _ => self.intern_const(ExportedTy::Unknown),
        });
        let a_id = self.bdd.atom(remapped);
        let na_id = self.bdd.not(a_id);
        let hi = self.import_callee_guard(callee_nodes, callee_bdd, node.high, arg_syms);
        let lo = self.import_callee_guard(callee_nodes, callee_bdd, node.low, arg_syms);
        let t = self.bdd.and(a_id, hi);
        let f = self.bdd.and(na_id, lo);
        self.bdd.or(t, f)
    }

    pub(super) fn merge_throws(&mut self) {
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

    pub(super) fn compute_pred_corr(&mut self) -> Option<(GuardId, GuardId)> {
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
}
