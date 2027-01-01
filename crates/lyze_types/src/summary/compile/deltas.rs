use lyze_hir::{AssignOp, AssignTarget, Expr, ExprId};

use crate::summary::ir::{GuardId, ParamMutation, SymBinOp, SymId, SymNode};
use crate::ty::{ExportedTy, TypeId};

use super::{SummaryCompiler, finish};

impl<'a> SummaryCompiler<'a> {
    pub(super) fn compile_assign_expr(
        &mut self,
        target: AssignTarget,
        op: AssignOp,
        value: ExprId,
        path_guard: GuardId,
    ) -> (SymId, GuardId) {
        match target {
            AssignTarget::Member { object, prop } => {
                let (obj, g1) = self.compile_expr(object, path_guard);
                let (rhs, g2) = self.compile_expr(value, g1);
                let val = if matches!(op, AssignOp::AddAssign) {
                    let prev = self.intern_node(SymNode::Prop {
                        base: obj,
                        key: prop.clone(),
                    });
                    self.intern_node(SymNode::Binary {
                        op: SymBinOp::JsAdd,
                        lhs: prev,
                        rhs,
                    })
                } else {
                    rhs
                };
                if let Some(pidx) = self.sym_param_index(obj) {
                    self.contracts[pidx].mutation = match self.contracts[pidx].mutation {
                        ParamMutation::ReadOnly => ParamMutation::PropWrite,
                        other => other,
                    };
                    let delta_ty = self.resolve_delta_ty(val, value);
                    let key_idx = pidx as u8;
                    if let Some(slot) = self
                        .param_field_deltas
                        .iter_mut()
                        .find(|(i, k, _)| *i == key_idx && k == &prop)
                    {
                        slot.2 = finish::union_exported_ty(slot.2.clone(), delta_ty);
                    } else if self.param_field_deltas.len() < 16 {
                        self.param_field_deltas
                            .push((key_idx, prop.clone(), delta_ty));
                    }
                }
                if matches!(self.hir.exprs[object.0 as usize], Expr::This) {
                    self.mutated_this_fields.insert(prop.clone());
                    self.this_field_syms.insert(prop.clone(), val);
                    let delta_opt = match self.nodes.get(val.0 as usize).cloned() {
                        Some(SymNode::Const(exp_ty))
                            if !matches!(
                                exp_ty,
                                ExportedTy::Null
                                    | ExportedTy::Undefined
                                    | ExportedTy::Unknown
                                    | ExportedTy::Never
                            ) =>
                        {
                            Some(exp_ty)
                        }
                        _ => None,
                    };
                    if let Some(exp_ty) = delta_opt {
                        if let Some(slot) =
                            self.this_field_deltas.iter_mut().find(|(k, _)| k == &prop)
                        {
                            slot.1 = exp_ty;
                        } else if self.this_field_deltas.len() < 8 {
                            self.this_field_deltas.push((prop, exp_ty));
                        }
                    }
                }
                (val, g2)
            }
            AssignTarget::Binding {
                binding: Some(b), ..
            } => {
                let (rhs, g1) = self.compile_expr(value, path_guard);
                let val = if matches!(op, AssignOp::AddAssign) {
                    let prev = self
                        .local_syms
                        .get(&b)
                        .copied()
                        .unwrap_or_else(|| self.intern_const(ExportedTy::Unknown));
                    self.intern_node(SymNode::Binary {
                        op: SymBinOp::JsAdd,
                        lhs: prev,
                        rhs,
                    })
                } else {
                    rhs
                };
                self.local_syms.insert(b, val);
                (val, g1)
            }
            AssignTarget::Index { object, index } => {
                let (obj, g1) = self.compile_expr(object, path_guard);
                let (_, g2) = self.compile_expr(index, g1);
                let (rhs, g3) = self.compile_expr(value, g2);
                if let Some(pidx) = self.sym_param_index(obj) {
                    let delta_ty = self.resolve_widen_delta_ty(rhs, value);
                    self.record_param_elem_write(pidx as u8, Some(rhs), delta_ty);
                }
                (rhs, g3)
            }
            _ => {
                let (_, g1) = self.compile_expr(value, path_guard);
                (self.intern_const(ExportedTy::Unknown), g1)
            }
        }
    }

    pub(super) fn record_param_elem_write(
        &mut self,
        pidx: u8,
        sym: Option<SymId>,
        fallback: ExportedTy,
    ) {
        let widened = widen_exported_ty(fallback);
        if let Some(c) = self.contracts.get_mut(pidx as usize) {
            c.mutation = ParamMutation::ElemWrite;
        }
        if self.param_elem_writes.len() < 24 {
            self.param_elem_writes
                .push(crate::summary::ir::ParamElemWrite::Elem {
                    param: pidx,
                    sym,
                    fallback: widened,
                });
        }
    }

    pub(super) fn record_param_spread_elem_write(
        &mut self,
        pidx: u8,
        sym: Option<SymId>,
        fallback: ExportedTy,
    ) {
        let widened = widen_exported_ty(fallback);
        if let Some(c) = self.contracts.get_mut(pidx as usize) {
            c.mutation = ParamMutation::ElemWrite;
        }
        if self.param_elem_writes.len() < 24 {
            self.param_elem_writes
                .push(crate::summary::ir::ParamElemWrite::SpreadElem {
                    param: pidx,
                    sym,
                    fallback: widened,
                });
        }
    }

    pub(super) fn record_param_map_entry_write(
        &mut self,
        pidx: u8,
        key_sym: Option<SymId>,
        val_sym: Option<SymId>,
        key_fallback: ExportedTy,
        val_fallback: ExportedTy,
    ) {
        if let Some(c) = self.contracts.get_mut(pidx as usize) {
            c.mutation = ParamMutation::ElemWrite;
        }
        if self.param_elem_writes.len() < 24 {
            self.param_elem_writes
                .push(crate::summary::ir::ParamElemWrite::MapEntry {
                    param: pidx,
                    key_sym,
                    val_sym,
                    key_fallback: widen_exported_ty(key_fallback),
                    val_fallback: widen_exported_ty(val_fallback),
                });
        }
    }

    pub(super) fn record_param_field_delta(
        &mut self,
        pidx: u8,
        prop: Box<str>,
        delta_ty: ExportedTy,
    ) {
        if let Some(c) = self.contracts.get_mut(pidx as usize) {
            c.mutation = match c.mutation {
                ParamMutation::ReadOnly => ParamMutation::PropWrite,
                other => other,
            };
        }
        if let Some(slot) = self
            .param_field_deltas
            .iter_mut()
            .find(|(i, k, _)| *i == pidx && k == &prop)
        {
            slot.2 = finish::union_exported_ty(slot.2.clone(), delta_ty);
        } else if self.param_field_deltas.len() < 16 {
            self.param_field_deltas.push((pidx, prop, delta_ty));
        }
    }

    pub(super) fn resolve_widen_delta_ty(&self, val: SymId, value_expr: ExprId) -> ExportedTy {
        widen_exported_ty(self.resolve_delta_ty(val, value_expr))
    }

    fn resolve_delta_ty(&self, val: SymId, value_expr: ExprId) -> ExportedTy {
        if let Some(SymNode::Const(exp_ty)) = self.nodes.get(val.0 as usize)
            && !matches!(exp_ty, ExportedTy::Unknown)
        {
            return exp_ty.clone();
        }
        if let Some(&ty_id) = self.expr_types.get(value_expr.0 as usize)
            && ty_id != TypeId(crate::ty::TypeStore::UNKNOWN.0)
        {
            return crate::ty::export_ty_nominal_ref(self.store, ty_id);
        }
        ExportedTy::Unknown
    }
}

pub(super) fn widen_exported_ty(ty: ExportedTy) -> ExportedTy {
    match ty {
        ExportedTy::StringLiteral(_) | ExportedTy::RefinedString(_) => ExportedTy::String,
        ExportedTy::NumberLiteral(_) | ExportedTy::RefinedNumber(_) => ExportedTy::Number,
        ExportedTy::BoolLiteral(_) => ExportedTy::Boolean,
        ExportedTy::RefinedBigInt(_) => ExportedTy::BigInt,
        ExportedTy::RefinedSymbol(_) => ExportedTy::Symbol,
        ExportedTy::Union(ms) => {
            let mut it = ms.into_iter().map(widen_exported_ty);
            let Some(first) = it.next() else {
                return ExportedTy::Never;
            };
            it.fold(first, finish::union_exported_ty)
        }
        other => other,
    }
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn compile_fn_summary_with_outer_tps(
    hir: &lyze_hir::HirUnit,
    store: &crate::ty::TypeStore,
    expr_types: &[TypeId],
    known_summaries: &rustc_hash::FxHashMap<
        lyze_hir::BindingId,
        Option<std::sync::Arc<crate::summary::ir::ExportedFnSummary>>,
    >,
    external_summaries: &rustc_hash::FxHashSet<lyze_hir::BindingId>,
    existing_throw_messages: &std::collections::HashMap<Box<str>, Box<str>>,
    fn_name: &str,
    func: &lyze_hir::FunctionData,
    jsdoc_throws: &[TypeId],
    outer_prov_tps: &rustc_hash::FxHashMap<lyze_hir::BindingId, u8>,
) -> super::CompiledSummary {
    let mut compiler = SummaryCompiler::new(
        hir,
        store,
        expr_types,
        known_summaries,
        external_summaries,
        existing_throw_messages,
        fn_name,
        func,
        outer_prov_tps,
    );
    for (i, p) in func.params.iter().enumerate() {
        if let Some(def_expr) = p.default {
            let param_sym = compiler.intern_node(SymNode::Param(i as u16));
            let is_nullish = compiler
                .bdd
                .atom(crate::summary::ir::GuardAtom::Nullish(param_sym));
            let not_nullish = compiler.bdd.not(is_nullish);
            let (def_sym, _) = compiler.compile_expr(def_expr, is_nullish);
            let phi = compiler.intern_node(SymNode::Phi(vec![
                (is_nullish, def_sym),
                (not_nullish, param_sym),
            ]));
            if let Some(b) = p.binding {
                compiler.local_syms.insert(b, phi);
            }
        }
    }
    if let Some(expr_body) = func.expr_body {
        let (sym, ret_g) = compiler.compile_expr(expr_body, GuardId::TRUE);
        if !compiler.bdd.is_false(ret_g) {
            if let Some(pidx) = compiler.sym_param_index(sym) {
                compiler.contracts[pidx].escape = crate::summary::ir::EscapeKind::ReturnAlias;
            }
            compiler.returns.push((ret_g, sym, Vec::new()));
            compiler.can_return = ret_g;
        }
    } else {
        let fallthrough = compiler.compile_stmt_list(&func.body, GuardId::TRUE);
        if !compiler.bdd.is_false(fallthrough) {
            let void_sym = compiler.intern_const(ExportedTy::Void);
            if !compiler.branch_field_deltas.is_empty() {
                let branches = std::mem::take(&mut compiler.branch_field_deltas);
                for (bg, bdelta) in branches {
                    let g = compiler.bdd.and(fallthrough, bg);
                    if !compiler.bdd.is_false(g) {
                        compiler.returns.push((g, void_sym, bdelta));
                        compiler.can_return = compiler.bdd.or(compiler.can_return, g);
                    }
                }
            } else {
                let deltas = compiler.this_field_deltas.clone();
                compiler.returns.push((fallthrough, void_sym, deltas));
                compiler.can_return = compiler.bdd.or(compiler.can_return, fallthrough);
            }
        }
    }
    compiler.finish(jsdoc_throws)
}
