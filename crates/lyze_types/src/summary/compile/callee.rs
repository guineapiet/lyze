use lyze_hir::{CallArg, Expr, ExprId};

use crate::domain::NumDomain;
use crate::ty::ExportedTy;

use super::super::ir::{
    BddArena, CallbackTemporal, GuardId, ParamMutation, SymId, SymNode, ThrowKind,
};
use super::SummaryCompiler;

impl<'a> SummaryCompiler<'a> {
    pub(super) fn compile_call_expr(
        &mut self,
        callee: ExprId,
        args: &[CallArg],
        path_guard: GuardId,
    ) -> (SymId, GuardId) {
        let hir = self.hir;
        if let Expr::Member { object, prop, .. } = &hir.exprs[callee.0 as usize] {
            if let Expr::Ident { ref_id } = &hir.exprs[object.0 as usize] {
                let name = hir.references[ref_id.0 as usize].name.as_ref();
                if name == "console" {
                    return (self.intern_const(ExportedTy::Undefined), path_guard);
                }
                if name == "Math"
                    && hir.references[ref_id.0 as usize].resolved.is_none()
                    && prop.as_ref() == "random"
                {
                    return (
                        self.intern_const(ExportedTy::RefinedNumber(NumDomain::unit_open_hi())),
                        path_guard,
                    );
                }
                if name == "Math"
                    && hir.references[ref_id.0 as usize].resolved.is_none()
                    && let Some(res) = self.try_compile_math_minmax(prop, args, path_guard)
                {
                    return res;
                }
                if name == "Date"
                    && hir.references[ref_id.0 as usize].resolved.is_none()
                    && prop.as_ref() == "now"
                {
                    return (
                        self.intern_const(ExportedTy::RefinedNumber(NumDomain::closed(
                            0.0,
                            8_640_000_000_000_000.0,
                            true,
                            crate::domain::NanState::Absent,
                        ))),
                        path_guard,
                    );
                }
            }
            let (recv, mut cur_guard) = self.compile_expr(*object, path_guard);
            if let Some(pidx) = self.sym_param_index(recv) {
                self.contracts[pidx].calls_methods = true;
                if matches!(prop.as_ref(), "push" | "unshift") {
                    self.contracts[pidx].mutation = match self.contracts[pidx].mutation {
                        ParamMutation::ReadOnly => ParamMutation::LengthGrowOnly,
                        other => other,
                    };
                } else if matches!(
                    prop.as_ref(),
                    "pop" | "shift" | "splice" | "sort" | "reverse"
                ) {
                    self.contracts[pidx].mutation = ParamMutation::MayMutate;
                }
            }
            let mut arg_syms = Vec::with_capacity(args.len());
            for &a in args {
                let (s, next_g) = self.compile_expr(a.expr_id(), cur_guard);
                arg_syms.push(s);
                cur_guard = next_g;
            }
            if matches!(
                prop.as_ref(),
                "startsWith" | "endsWith" | "includes" | "trim" | "test"
            ) || (matches!(self.nodes.get(recv.0 as usize), Some(SymNode::Param(_)))
                && self.nodes.len() < 64)
            {
                return (
                    self.intern_node(SymNode::CallMethod {
                        receiver: recv,
                        method: prop.clone(),
                        args: arg_syms,
                    }),
                    cur_guard,
                );
            }
            self.has_opaque_return = true;
            return (self.intern_const(ExportedTy::Unknown), cur_guard);
        }

        if let Expr::Ident { ref_id } = &hir.exprs[callee.0 as usize]
            && hir.references[ref_id.0 as usize].resolved.is_none()
            && hir.references[ref_id.0 as usize].name.as_ref() == "BigInt"
        {
            let mut cur_guard = path_guard;
            for &a in args {
                let (_, next_g) = self.compile_expr(a.expr_id(), cur_guard);
                cur_guard = next_g;
            }
            return (self.intern_const(ExportedTy::BigInt), cur_guard);
        }

        let mut cur_guard = path_guard;
        let mut arg_syms = Vec::with_capacity(args.len());
        for &a in args {
            let (s, next_g) = self.compile_expr(a.expr_id(), cur_guard);
            arg_syms.push(s);
            cur_guard = next_g;
        }

        if let Expr::Ident { ref_id } = hir.exprs[callee.0 as usize]
            && let Some(b) = hir.references[ref_id.0 as usize].resolved
        {
            if let Some(&pidx) = self.param_bindings.get(&b) {
                self.contracts[pidx as usize].callback =
                    match self.contracts[pidx as usize].callback {
                        CallbackTemporal::NotCalled => CallbackTemporal::SyncOnce,
                        CallbackTemporal::SyncOnce => CallbackTemporal::SyncMany,
                        other => other,
                    };
                return (
                    self.intern_node(SymNode::CallCallee {
                        summary_ref: None,
                        callee_param: Some(pidx),
                        args: arg_syms,
                    }),
                    cur_guard,
                );
            }
            if let Some(Some(callee_sum)) = self.known_summaries.get(&b).cloned() {
                let callee_name = self.hir.bindings[b.0 as usize].name.as_ref();
                for gt in &callee_sum.throws {
                    let remapped_g = self.import_callee_guard(
                        &callee_sum.nodes,
                        &callee_sum.bdd,
                        gt.guard,
                        &arg_syms,
                    );
                    let combined = self.bdd.and(cur_guard, remapped_g);
                    let kind =
                        if self.in_typeof_branch && gt.err_shape.display_name() == "TypeError" {
                            ThrowKind::GuardCheck
                        } else {
                            gt.kind
                        };
                    self.push_throw(combined, gt.err_shape.clone(), kind);
                    if !self.bdd.is_false(combined) {
                        let key = format!("{callee_name}::{}", gt.err_shape.display_name());
                        if let Some(msg) = self.existing_throw_messages.get(key.as_str()) {
                            self.record_throw_message(gt.err_shape.display_name(), msg);
                        }
                    }
                }
                let remapped_ret = self.import_callee_guard(
                    &callee_sum.nodes,
                    &callee_sum.bdd,
                    callee_sum.can_return,
                    &arg_syms,
                );
                let post_guard = self.bdd.and(cur_guard, remapped_ret);
                if self.external_summaries.contains(&b) {
                    self.has_opaque_return = true;
                    return (self.intern_const(ExportedTy::Unknown), post_guard);
                }
                return (
                    self.intern_node(SymNode::CallCallee {
                        summary_ref: Some(callee_sum),
                        callee_param: None,
                        args: arg_syms,
                    }),
                    post_guard,
                );
            }
        }

        self.has_opaque_return = true;
        (self.intern_const(ExportedTy::Unknown), cur_guard)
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
        let remapped = atom.remap_syms(|s| self.import_callee_sym(callee_nodes, s, arg_syms, 0));
        let a_id = self.bdd.atom(remapped);
        let na_id = self.bdd.not(a_id);
        let hi = self.import_callee_guard(callee_nodes, callee_bdd, node.high, arg_syms);
        let lo = self.import_callee_guard(callee_nodes, callee_bdd, node.low, arg_syms);
        let t = self.bdd.and(a_id, hi);
        let f = self.bdd.and(na_id, lo);
        self.bdd.or(t, f)
    }

    fn import_callee_sym(
        &mut self,
        callee_nodes: &[SymNode],
        s: SymId,
        arg_syms: &[SymId],
        depth: u8,
    ) -> SymId {
        if depth > 6 {
            return self.intern_const(ExportedTy::Unknown);
        }
        match callee_nodes.get(s.0 as usize) {
            Some(SymNode::Param(pidx)) => arg_syms
                .get(*pidx as usize)
                .copied()
                .unwrap_or_else(|| self.intern_const(ExportedTy::Undefined)),
            Some(SymNode::Const(exp)) => self.intern_const(exp.clone()),
            Some(SymNode::Prop { base, key }) => {
                let base_id = *base;
                let key = key.clone();
                let nb = self.import_callee_sym(callee_nodes, base_id, arg_syms, depth + 1);
                self.intern_node(SymNode::Prop { base: nb, key })
            }
            Some(SymNode::Unary { op, arg }) => {
                let op = *op;
                let arg_id = *arg;
                let na = self.import_callee_sym(callee_nodes, arg_id, arg_syms, depth + 1);
                self.intern_node(SymNode::Unary { op, arg: na })
            }
            Some(SymNode::Binary { op, lhs, rhs }) => {
                let op = *op;
                let lhs_id = *lhs;
                let rhs_id = *rhs;
                let nl = self.import_callee_sym(callee_nodes, lhs_id, arg_syms, depth + 1);
                let nr = self.import_callee_sym(callee_nodes, rhs_id, arg_syms, depth + 1);
                self.intern_node(SymNode::Binary {
                    op,
                    lhs: nl,
                    rhs: nr,
                })
            }
            _ => self.intern_const(ExportedTy::Unknown),
        }
    }
}
