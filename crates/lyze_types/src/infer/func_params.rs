use lyze_hir::{
    AssignTarget, BinaryOp, BindingId, Expr, ExprId, FunctionData, HirUnit, JsDocInfo, Stmt,
    StmtId, TypeExpr, UnaryOp,
};

use crate::ty::{ArityMode, FnCallKind, FnSig, ParamTy, TypeStore};

use super::InferCtx;

pub(super) fn has_typed_jsdoc_params(jsdoc: Option<&JsDocInfo>) -> bool {
    jsdoc.is_some_and(|j| j.params.iter().any(|p| p.ty.is_some()))
}

pub(super) fn is_optional_jsdoc_type(expr: &TypeExpr) -> bool {
    match expr {
        TypeExpr::Undefined | TypeExpr::Void => true,
        TypeExpr::Union(items) => items.iter().any(is_optional_jsdoc_type),
        _ => false,
    }
}

pub(super) fn param_undef_guarded_in_body(
    hir: &HirUnit,
    body: &[StmtId],
    binding: BindingId,
) -> bool {
    stmts_guard_undef(hir, body, binding)
}

fn stmts_guard_undef(hir: &HirUnit, stmts: &[StmtId], binding: BindingId) -> bool {
    stmts
        .iter()
        .any(|&sid| stmt_guards_undef(hir, sid, binding))
}

fn stmt_guards_undef(hir: &HirUnit, sid: StmtId, binding: BindingId) -> bool {
    match &hir.stmts[sid.0 as usize] {
        Stmt::Block(ss) => stmts_guard_undef(hir, ss, binding),
        Stmt::If {
            test,
            consequent,
            alternate,
        } => {
            expr_checks_undef(hir, *test, binding)
                || stmt_guards_undef(hir, *consequent, binding)
                || alternate.is_some_and(|a| stmt_guards_undef(hir, a, binding))
        }
        Stmt::Expr(e) => expr_defaults_binding(hir, *e, binding),
        _ => false,
    }
}

fn is_binding_ident(hir: &HirUnit, eid: ExprId, binding: BindingId) -> bool {
    matches!(&hir.exprs[eid.0 as usize], Expr::Ident { ref_id } if hir.references[ref_id.0 as usize].resolved == Some(binding))
}

fn is_undefined_expr(hir: &HirUnit, eid: ExprId) -> bool {
    match &hir.exprs[eid.0 as usize] {
        Expr::Undefined => true,
        Expr::Str(s) => s.as_ref() == "undefined",
        Expr::Ident { ref_id } => hir.references[ref_id.0 as usize].name.as_ref() == "undefined",
        _ => false,
    }
}

fn is_typeof_binding(hir: &HirUnit, eid: ExprId, binding: BindingId) -> bool {
    matches!(
        &hir.exprs[eid.0 as usize],
        Expr::Unary {
            op: UnaryOp::Typeof,
            arg
        } if is_binding_ident(hir, *arg, binding)
    )
}

fn expr_checks_undef(hir: &HirUnit, eid: ExprId, binding: BindingId) -> bool {
    match &hir.exprs[eid.0 as usize] {
        Expr::Binary {
            op: BinaryOp::StrictEq | BinaryOp::StrictNeq | BinaryOp::Eq | BinaryOp::Neq,
            left,
            right,
        } => {
            ((is_binding_ident(hir, *left, binding) || is_typeof_binding(hir, *left, binding))
                && is_undefined_expr(hir, *right))
                || ((is_binding_ident(hir, *right, binding)
                    || is_typeof_binding(hir, *right, binding))
                    && is_undefined_expr(hir, *left))
        }
        Expr::Logical { left, right, .. } => {
            expr_checks_undef(hir, *left, binding) || expr_checks_undef(hir, *right, binding)
        }
        _ => false,
    }
}

fn expr_defaults_binding(hir: &HirUnit, eid: ExprId, binding: BindingId) -> bool {
    match &hir.exprs[eid.0 as usize] {
        Expr::Assign {
            target: AssignTarget::Binding { binding: b, .. },
            value,
            ..
        } if *b == Some(binding) => match &hir.exprs[value.0 as usize] {
            Expr::Logical { left, .. } => is_binding_ident(hir, *left, binding),
            Expr::Conditional { test, .. } => expr_checks_undef(hir, *test, binding),
            _ => false,
        },
        _ => false,
    }
}

impl<'a> InferCtx<'a> {
    pub(super) fn make_placeholder_fn_sig(
        &mut self,
        func: &FunctionData,
        jsdoc: Option<&JsDocInfo>,
    ) -> FnSig {
        let mut params = Vec::new();
        let mut rest_param = None;
        let param_count = func.params.len().max(jsdoc.map_or(0, |j| j.params.len()));
        for i in 0..param_count {
            let (param_name, doc_param, ast_rest, ast_default) = if let Some(p) = func.params.get(i)
            {
                let pname = p
                    .binding
                    .map(|b| self.hir.bindings[b.0 as usize].name.clone())
                    .unwrap_or_else(|| "_".into());
                let dp = jsdoc.and_then(|j| {
                    j.params
                        .iter()
                        .find(|dp| dp.name == pname)
                        .or_else(|| j.params.get(i))
                });
                (pname, dp, p.is_rest, p.default.is_some())
            } else {
                let Some(dp) = jsdoc.and_then(|j| j.params.get(i)) else {
                    continue;
                };
                if dp.name.contains('.') {
                    continue;
                }
                (dp.name.clone(), Some(dp), false, false)
            };
            let doc_ty = doc_param
                .and_then(|dp| dp.ty.as_ref())
                .map(|expr| self.eval_type(expr));
            let is_rest = ast_rest || doc_param.is_some_and(|dp| dp.is_rest);
            let is_optional = ast_default || doc_param.is_some_and(|dp| dp.optional);
            let base_ty = doc_ty.unwrap_or_else(|| self.unannotated_param_ty());
            let ty = if is_optional && !is_rest && doc_ty.is_some() {
                self.store.union([base_ty, TypeStore::UNDEFINED])
            } else {
                base_ty
            };
            if is_rest {
                rest_param = Some(ty);
            } else {
                params.push(ParamTy {
                    name: param_name,
                    ty,
                    optional: is_optional,
                });
            }
        }
        let ret = if let Some(exp) = jsdoc
            .and_then(|j| j.returns.as_ref())
            .map(|e| self.eval_type(e))
        {
            if func.is_async {
                let inner = self.store.awaited(exp);
                self.store.promise(inner)
            } else {
                exp
            }
        } else {
            self.placeholder_ty()
        };
        let mut sig = FnSig::simple(params, rest_param, ret);
        sig.arity = if has_typed_jsdoc_params(jsdoc) {
            ArityMode::Declared
        } else {
            ArityMode::PlainJs
        };
        sig.call_kind = if func.is_arrow || func.is_async {
            FnCallKind::NonConstructible
        } else {
            FnCallKind::Function
        };
        sig
    }
}
