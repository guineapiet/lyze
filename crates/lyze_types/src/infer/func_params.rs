use lyze_hir::{
    ArrayItem, AssignTarget, BinaryOp, BindingId, Expr, ExprId, FunctionData, HirUnit, JsDocInfo,
    ObjectProp, Stmt, StmtId, TypeExpr, UnaryOp,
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

pub(super) fn param_is_unused_in_fn(
    hir: &HirUnit,
    func: &FunctionData,
    binding: BindingId,
) -> bool {
    let used_in_expr_body = func
        .expr_body
        .is_some_and(|e| expr_refs_binding(hir, e, binding));
    !used_in_expr_body && !stmts_ref_binding(hir, &func.body, binding)
}

fn stmts_ref_binding(hir: &HirUnit, stmts: &[StmtId], binding: BindingId) -> bool {
    stmts
        .iter()
        .any(|&sid| stmt_refs_binding(hir, sid, binding))
}

fn stmt_refs_binding(hir: &HirUnit, sid: StmtId, binding: BindingId) -> bool {
    match &hir.stmts[sid.0 as usize] {
        Stmt::Expr(e) | Stmt::Throw(e) => expr_refs_binding(hir, *e, binding),
        Stmt::Return(Some(e)) => expr_refs_binding(hir, *e, binding),
        Stmt::VarDecl { declarators, .. } => declarators
            .iter()
            .any(|d| d.init.is_some_and(|e| expr_refs_binding(hir, e, binding))),
        Stmt::Block(ss) => stmts_ref_binding(hir, ss, binding),
        Stmt::If {
            test,
            consequent,
            alternate,
        } => {
            expr_refs_binding(hir, *test, binding)
                || stmt_refs_binding(hir, *consequent, binding)
                || alternate.is_some_and(|a| stmt_refs_binding(hir, a, binding))
        }
        Stmt::While { test, body } | Stmt::DoWhile { test, body } => {
            expr_refs_binding(hir, *test, binding) || stmt_refs_binding(hir, *body, binding)
        }
        Stmt::For {
            init,
            test,
            update,
            body,
        } => {
            init.is_some_and(|i| stmt_refs_binding(hir, i, binding))
                || test.is_some_and(|t| expr_refs_binding(hir, t, binding))
                || update.is_some_and(|u| expr_refs_binding(hir, u, binding))
                || stmt_refs_binding(hir, *body, binding)
        }
        Stmt::ForIn { right, body, .. } | Stmt::ForOf { right, body, .. } => {
            expr_refs_binding(hir, *right, binding) || stmt_refs_binding(hir, *body, binding)
        }
        Stmt::Labeled { body, .. } => stmt_refs_binding(hir, *body, binding),
        Stmt::Switch {
            discriminant,
            cases,
        } => {
            expr_refs_binding(hir, *discriminant, binding)
                || cases.iter().any(|c| {
                    c.test.is_some_and(|t| expr_refs_binding(hir, t, binding))
                        || stmts_ref_binding(hir, &c.stmts, binding)
                })
        }
        Stmt::Try {
            block,
            catch_body,
            finally_body,
            ..
        } => {
            stmts_ref_binding(hir, block, binding)
                || catch_body
                    .as_deref()
                    .is_some_and(|cb| stmts_ref_binding(hir, cb, binding))
                || finally_body
                    .as_deref()
                    .is_some_and(|fb| stmts_ref_binding(hir, fb, binding))
        }
        Stmt::FunctionDecl(f) => {
            f.expr_body
                .is_some_and(|e| expr_refs_binding(hir, e, binding))
                || stmts_ref_binding(hir, &f.body, binding)
        }
        _ => false,
    }
}

fn expr_refs_binding(hir: &HirUnit, eid: ExprId, binding: BindingId) -> bool {
    match &hir.exprs[eid.0 as usize] {
        Expr::Ident { ref_id } => hir.references[ref_id.0 as usize].resolved == Some(binding),
        Expr::Function(f) => {
            f.expr_body
                .is_some_and(|e| expr_refs_binding(hir, e, binding))
                || stmts_ref_binding(hir, &f.body, binding)
        }
        Expr::Member { object, .. }
        | Expr::Await(object)
        | Expr::Yield {
            arg: Some(object), ..
        }
        | Expr::Unary { arg: object, .. } => expr_refs_binding(hir, *object, binding),
        Expr::Index { object, index, .. } => {
            expr_refs_binding(hir, *object, binding) || expr_refs_binding(hir, *index, binding)
        }
        Expr::Call { callee, args, .. } | Expr::New { callee, args } => {
            expr_refs_binding(hir, *callee, binding)
                || args
                    .iter()
                    .any(|&a| expr_refs_binding(hir, a.expr_id(), binding))
        }
        Expr::Sequence(exprs) => exprs.iter().any(|&e| expr_refs_binding(hir, e, binding)),
        Expr::Binary { left, right, .. } | Expr::Logical { left, right, .. } => {
            expr_refs_binding(hir, *left, binding) || expr_refs_binding(hir, *right, binding)
        }
        Expr::Conditional {
            test,
            consequent,
            alternate,
        } => {
            expr_refs_binding(hir, *test, binding)
                || expr_refs_binding(hir, *consequent, binding)
                || expr_refs_binding(hir, *alternate, binding)
        }
        Expr::Assign { target, value, .. } => {
            let target_uses = match target {
                AssignTarget::Binding { binding: b, .. } => *b == Some(binding),
                AssignTarget::Member { object, .. } => expr_refs_binding(hir, *object, binding),
                AssignTarget::Index { object, index } => {
                    expr_refs_binding(hir, *object, binding)
                        || expr_refs_binding(hir, *index, binding)
                }
                AssignTarget::Pattern { .. } | AssignTarget::Other => false,
            };
            target_uses || expr_refs_binding(hir, *value, binding)
        }
        Expr::Array(items) => items.iter().any(|it| match it {
            ArrayItem::Expr(e) | ArrayItem::Spread(e) => expr_refs_binding(hir, *e, binding),
        }),
        Expr::Object(props) => props.iter().any(|p| match p {
            ObjectProp::Prop { value, .. } | ObjectProp::Spread(value) => {
                expr_refs_binding(hir, *value, binding)
            }
            ObjectProp::Computed { key, value } => {
                expr_refs_binding(hir, *key, binding) || expr_refs_binding(hir, *value, binding)
            }
        }),
        Expr::Template { exprs, .. } => exprs.iter().any(|&e| expr_refs_binding(hir, e, binding)),
        _ => false,
    }
}

pub(super) fn param_undef_guarded_in_fn(
    hir: &HirUnit,
    func: &FunctionData,
    binding: BindingId,
) -> bool {
    func.expr_body
        .is_some_and(|e| expr_guards_undef_in_expr(hir, e, binding))
        || stmts_guard_undef(hir, &func.body, binding)
}

pub(super) fn param_has_default_fallback_in_fn(
    hir: &HirUnit,
    func: &FunctionData,
    binding: BindingId,
) -> bool {
    func.body
        .iter()
        .any(|&sid| match &hir.stmts[sid.0 as usize] {
            Stmt::VarDecl { declarators, .. } => declarators.iter().any(|d| {
                d.init.is_some_and(|e| match &hir.exprs[e.0 as usize] {
                    Expr::Logical {
                        op: lyze_hir::LogicalOp::Or | lyze_hir::LogicalOp::NullishCoalesce,
                        left,
                        ..
                    } => is_binding_ident(hir, *left, binding),
                    _ => false,
                })
            }),
            Stmt::Expr(e) => expr_defaults_binding(hir, *e, binding),
            _ => false,
        })
}

pub(super) fn param_is_conditionally_used_in_body(
    hir: &HirUnit,
    body: &[StmtId],
    binding: BindingId,
) -> bool {
    let mut top_if_matches = false;
    let mut used_outside = false;
    let mut saw_early_return_guard = false;
    let mut used_before_guard = false;
    for &sid in body {
        match &hir.stmts[sid.0 as usize] {
            Stmt::If {
                test,
                consequent,
                alternate,
            } => {
                if expr_refs_binding(hir, *test, binding) {
                    return true;
                }
                if !saw_early_return_guard
                    && alternate.is_none()
                    && stmt_always_returns(hir, *consequent)
                {
                    if !used_before_guard && !stmt_refs_binding(hir, *consequent, binding) {
                        saw_early_return_guard = true;
                    }
                    continue;
                }
                let in_cons = stmt_refs_binding(hir, *consequent, binding);
                let in_alt = alternate.is_some_and(|a| stmt_refs_binding(hir, a, binding));
                if in_cons != in_alt {
                    top_if_matches = true;
                } else if in_cons || in_alt {
                    used_outside = true;
                }
            }
            _ => {
                if stmt_refs_binding(hir, sid, binding) {
                    used_outside = true;
                    if !saw_early_return_guard {
                        used_before_guard = true;
                    }
                }
            }
        }
    }
    saw_early_return_guard || (top_if_matches && !used_outside)
}

fn stmt_always_returns(hir: &HirUnit, sid: StmtId) -> bool {
    match &hir.stmts[sid.0 as usize] {
        Stmt::Return(_) | Stmt::Throw(_) => true,
        Stmt::Block(ss) => ss.iter().any(|&s| stmt_always_returns(hir, s)),
        _ => false,
    }
}

fn stmt_always_throws(hir: &HirUnit, sid: StmtId) -> bool {
    match &hir.stmts[sid.0 as usize] {
        Stmt::Throw(_) => true,
        Stmt::Block(ss) => ss.iter().any(|&s| stmt_always_throws(hir, s)),
        _ => false,
    }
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
            if alternate.is_none() && stmt_always_throws(hir, *consequent) {
                return false;
            }
            expr_checks_undef(hir, *test, binding)
                || expr_checks_truthy(hir, *test, binding)
                || stmt_guards_undef(hir, *consequent, binding)
                || alternate.is_some_and(|a| stmt_guards_undef(hir, a, binding))
        }
        Stmt::While { body, .. } | Stmt::DoWhile { body, .. } | Stmt::For { body, .. } => {
            stmt_guards_undef(hir, *body, binding)
        }
        Stmt::ForIn { body, .. } | Stmt::ForOf { body, .. } | Stmt::Labeled { body, .. } => {
            stmt_guards_undef(hir, *body, binding)
        }
        Stmt::Switch { cases, .. } => cases
            .iter()
            .any(|c| stmts_guard_undef(hir, &c.stmts, binding)),
        Stmt::Try {
            block,
            catch_body,
            finally_body,
            ..
        } => {
            stmts_guard_undef(hir, block, binding)
                || catch_body
                    .as_deref()
                    .is_some_and(|cb| stmts_guard_undef(hir, cb, binding))
                || finally_body
                    .as_deref()
                    .is_some_and(|fb| stmts_guard_undef(hir, fb, binding))
        }
        Stmt::VarDecl { declarators, .. } => declarators.iter().any(|d| {
            d.init
                .is_some_and(|e| expr_guards_undef_in_expr(hir, e, binding))
        }),
        Stmt::Return(Some(e)) | Stmt::Expr(e) => {
            expr_defaults_binding(hir, *e, binding) || expr_guards_undef_in_expr(hir, *e, binding)
        }
        Stmt::FunctionDecl(f) => stmts_guard_undef(hir, &f.body, binding),
        _ => false,
    }
}

fn expr_guards_undef_in_expr(hir: &HirUnit, eid: ExprId, binding: BindingId) -> bool {
    match &hir.exprs[eid.0 as usize] {
        Expr::Conditional { test, .. } => {
            expr_checks_undef(hir, *test, binding) || expr_checks_truthy(hir, *test, binding)
        }
        Expr::Member {
            object, optional, ..
        } => {
            (*optional && is_binding_ident(hir, *object, binding))
                || expr_guards_undef_in_expr(hir, *object, binding)
        }
        Expr::Logical { left, right, .. } => {
            is_binding_ident(hir, *left, binding)
                || expr_checks_undef(hir, *left, binding)
                || expr_guards_undef_in_expr(hir, *left, binding)
                || expr_guards_undef_in_expr(hir, *right, binding)
        }
        Expr::Function(f) => {
            f.expr_body
                .is_some_and(|e| expr_guards_undef_in_expr(hir, e, binding))
                || stmts_guard_undef(hir, &f.body, binding)
        }
        Expr::Call { callee, args, .. } | Expr::New { callee, args } => {
            expr_guards_undef_in_expr(hir, *callee, binding)
                || args
                    .iter()
                    .any(|&a| expr_guards_undef_in_expr(hir, a.expr_id(), binding))
        }
        _ => false,
    }
}

fn expr_checks_truthy(hir: &HirUnit, eid: ExprId, binding: BindingId) -> bool {
    match &hir.exprs[eid.0 as usize] {
        Expr::Ident { ref_id } => hir.references[ref_id.0 as usize].resolved == Some(binding),
        Expr::Unary {
            op: UnaryOp::Not,
            arg,
        } => is_binding_ident(hir, *arg, binding),
        Expr::Logical { left, right, .. } => {
            expr_checks_truthy(hir, *left, binding) || expr_checks_truthy(hir, *right, binding)
        }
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
            let is_fn_str = |e: ExprId| matches!(&hir.exprs[e.0 as usize], Expr::Str(s) if s.as_ref() == "function");
            ((is_binding_ident(hir, *left, binding) || is_typeof_binding(hir, *left, binding))
                && is_undefined_expr(hir, *right))
                || ((is_binding_ident(hir, *right, binding)
                    || is_typeof_binding(hir, *right, binding))
                    && is_undefined_expr(hir, *left))
                || (is_typeof_binding(hir, *left, binding) && is_fn_str(*right))
                || (is_typeof_binding(hir, *right, binding) && is_fn_str(*left))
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

pub(super) fn param_only_forwarded_to_optional(
    hir: &HirUnit,
    store: &crate::ty::TypeStore,
    expr_types: &[crate::ty::TypeId],
    func: &FunctionData,
    binding: BindingId,
) -> bool {
    let mut forwarded = false;
    let mut ok = true;
    if let Some(e) = func.expr_body {
        check_expr_forwarded_only(hir, store, expr_types, e, binding, &mut forwarded, &mut ok);
    }
    check_stmts_forwarded_only(
        hir,
        store,
        expr_types,
        &func.body,
        binding,
        &mut forwarded,
        &mut ok,
    );
    forwarded && ok
}

fn check_stmts_forwarded_only(
    hir: &HirUnit,
    store: &crate::ty::TypeStore,
    expr_types: &[crate::ty::TypeId],
    stmts: &[StmtId],
    binding: BindingId,
    forwarded: &mut bool,
    ok: &mut bool,
) {
    for &sid in stmts {
        if !*ok {
            return;
        }
        match &hir.stmts[sid.0 as usize] {
            Stmt::Expr(e) | Stmt::Throw(e) => {
                check_expr_forwarded_only(hir, store, expr_types, *e, binding, forwarded, ok)
            }
            Stmt::Return(Some(e)) => {
                check_expr_forwarded_only(hir, store, expr_types, *e, binding, forwarded, ok)
            }
            Stmt::VarDecl { declarators, .. } => {
                for d in declarators {
                    if let Some(e) = d.init {
                        check_expr_forwarded_only(
                            hir, store, expr_types, e, binding, forwarded, ok,
                        );
                    }
                }
            }
            Stmt::Block(ss) => {
                check_stmts_forwarded_only(hir, store, expr_types, ss, binding, forwarded, ok)
            }
            Stmt::If {
                test,
                consequent,
                alternate,
            } => {
                check_expr_forwarded_only(hir, store, expr_types, *test, binding, forwarded, ok);
                check_stmts_forwarded_only(
                    hir,
                    store,
                    expr_types,
                    &[*consequent],
                    binding,
                    forwarded,
                    ok,
                );
                if let Some(a) = alternate {
                    check_stmts_forwarded_only(
                        hir,
                        store,
                        expr_types,
                        &[*a],
                        binding,
                        forwarded,
                        ok,
                    );
                }
            }
            _ => {
                if stmt_refs_binding(hir, sid, binding) {
                    *ok = false;
                }
            }
        }
    }
}

fn check_expr_forwarded_only(
    hir: &HirUnit,
    store: &crate::ty::TypeStore,
    expr_types: &[crate::ty::TypeId],
    eid: ExprId,
    binding: BindingId,
    forwarded: &mut bool,
    ok: &mut bool,
) {
    if !*ok {
        return;
    }
    match &hir.exprs[eid.0 as usize] {
        Expr::Ident { ref_id } => {
            if hir.references[ref_id.0 as usize].resolved == Some(binding) {
                *ok = false;
            }
        }
        Expr::Call { callee, args, .. } | Expr::New { callee, args } => {
            let is_new = matches!(hir.exprs[eid.0 as usize], Expr::New { .. });
            check_expr_forwarded_only(hir, store, expr_types, *callee, binding, forwarded, ok);
            let callee_ty = expr_types.get(callee.0 as usize).copied();
            for (i, &arg) in args.iter().enumerate() {
                if is_binding_ident(hir, arg.expr_id(), binding) {
                    let is_opt = callee_ty.is_some_and(|ct| match store.get(ct) {
                        crate::ty::Ty::Callable(c) => {
                            let sigs = if is_new { &c.ctor_sigs } else { &c.call_sigs };
                            !sigs.is_empty()
                                && sigs.iter().any(|s| {
                                    s.params.get(i).is_some_and(|p| p.optional)
                                        || (i >= s.params.len() && s.rest_param.is_some())
                                })
                        }
                        _ => false,
                    });
                    if is_opt {
                        *forwarded = true;
                    } else {
                        *ok = false;
                    }
                } else {
                    check_expr_forwarded_only(
                        hir,
                        store,
                        expr_types,
                        arg.expr_id(),
                        binding,
                        forwarded,
                        ok,
                    );
                }
            }
        }
        _ => {
            if expr_refs_binding(hir, eid, binding) {
                *ok = false;
            }
        }
    }
}

impl<'a> InferCtx<'a> {
    pub(super) fn make_placeholder_fn_sig(
        &mut self,
        func: &FunctionData,
        jsdoc: Option<&JsDocInfo>,
    ) -> FnSig {
        let empty_templates: &[Box<str>] = &[];
        let fn_templates = jsdoc
            .map(|j| j.templates.as_slice())
            .unwrap_or(empty_templates);
        let fn_template_defs = jsdoc.map(|j| j.template_defs.as_slice()).unwrap_or(&[]);
        self.push_template_scope_with_defs(fn_templates, fn_template_defs);
        let mut params = Vec::new();
        let mut param_doc_exprs: Vec<(Option<BindingId>, Option<&TypeExpr>)> = Vec::new();
        let mut rest_param = None;
        let param_count = func.params.len().max(jsdoc.map_or(0, |j| j.params.len()));
        for i in 0..param_count {
            let (param_name, doc_param, binding, ast_rest, ast_default) =
                if let Some(p) = func.params.get(i) {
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
                    (pname, dp, p.binding, p.is_rest, p.default.is_some())
                } else {
                    let Some(dp) = jsdoc.and_then(|j| j.params.get(i)) else {
                        continue;
                    };
                    if dp.name.contains('.') {
                        continue;
                    }
                    (dp.name.clone(), Some(dp), None, false, false)
                };
            let doc_ty = doc_param
                .and_then(|dp| dp.ty.as_ref())
                .map(|expr| self.eval_type(expr));
            let is_rest = ast_rest || doc_param.is_some_and(|dp| dp.is_rest);
            let is_optional = ast_default || doc_param.is_some_and(|dp| dp.optional);
            let base_ty = doc_ty.unwrap_or_else(|| self.unannotated_param_ty());
            let ty = if is_optional && !is_rest && doc_ty.is_some() && !ast_default {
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
                param_doc_exprs.push((binding, doc_param.and_then(|dp| dp.ty.as_ref())));
            }
        }
        if !func.is_arrow
            && rest_param.is_none()
            && super::func_summary::fn_uses_arguments(self.hir, func)
        {
            rest_param = Some(self.unannotated_param_ty());
        }
        if !self.options.strict && jsdoc.is_some() {
            for i in (0..params.len()).rev() {
                if params[i].optional {
                    continue;
                }
                let (binding, doc_expr) = param_doc_exprs[i];
                let nullable_doc = doc_expr.is_some_and(is_optional_jsdoc_type);
                let can_opt = if doc_expr.is_some() {
                    nullable_doc
                        || binding
                            .is_some_and(|b| param_has_default_fallback_in_fn(self.hir, func, b))
                } else {
                    let unused = binding.is_some_and(|b| param_is_unused_in_fn(self.hir, func, b));
                    let undef_guarded =
                        binding.is_some_and(|b| param_undef_guarded_in_fn(self.hir, func, b));
                    let cond_used = binding.is_some_and(|b| {
                        param_is_conditionally_used_in_body(self.hir, &func.body, b)
                    });
                    unused || undef_guarded || cond_used
                };
                if can_opt {
                    params[i].optional = true;
                } else {
                    break;
                }
            }
        }
        let (ret, type_predicate) = if let Some(ret_expr) = jsdoc.and_then(|j| j.returns.as_ref()) {
            if let TypeExpr::TypePredicate { param, ty, asserts } = ret_expr {
                let pidx = params
                    .iter()
                    .position(|p| p.name == *param)
                    .or_else(|| jsdoc.and_then(|j| j.params.iter().position(|p| p.name == *param)));
                let pred_ty = ty.as_deref().map(|t| self.eval_type(t));
                let pred = pidx.map(|i| (i as u8, pred_ty, *asserts));
                let ret_ty = if *asserts {
                    TypeStore::VOID
                } else {
                    TypeStore::BOOLEAN
                };
                (ret_ty, pred)
            } else {
                let exp = self.eval_type(ret_expr);
                let ret_ty = if func.is_async && !func.is_generator {
                    let inner = self.store.awaited(exp);
                    self.store.promise(inner)
                } else {
                    exp
                };
                (ret_ty, None)
            }
        } else {
            (self.placeholder_ty(), None)
        };
        let mut sig = FnSig::simple(params, rest_param, ret);
        sig.type_predicate = type_predicate;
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
        self.pop_template_scope(fn_templates);
        sig
    }
}
