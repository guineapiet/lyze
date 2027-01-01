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
            _ => {
                let (_, g1) = self.compile_expr(value, path_guard);
                (self.intern_const(ExportedTy::Unknown), g1)
            }
        }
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
