use lyze_hir::{ArrayItem, Expr, ExprId, FunctionData, HirUnit, ObjectProp, Stmt, StmtId};

use crate::ty::{Ty, TypeStore};

use super::InferCtx;

pub(super) fn fn_uses_this_or_super(hir: &HirUnit, func: &FunctionData) -> bool {
    if let Some(e) = func.expr_body
        && expr_uses_this_or_super(hir, e)
    {
        return true;
    }
    stmts_use_this_or_super(hir, &func.body)
}

fn stmts_use_this_or_super(hir: &HirUnit, stmts: &[StmtId]) -> bool {
    stmts.iter().any(|&sid| stmt_uses_this_or_super(hir, sid))
}

fn stmt_uses_this_or_super(hir: &HirUnit, sid: StmtId) -> bool {
    match &hir.stmts[sid.0 as usize] {
        Stmt::Expr(e) | Stmt::Throw(e) => expr_uses_this_or_super(hir, *e),
        Stmt::Return(Some(e)) => expr_uses_this_or_super(hir, *e),
        Stmt::VarDecl { declarators, .. } => declarators
            .iter()
            .any(|d| d.init.is_some_and(|e| expr_uses_this_or_super(hir, e))),
        Stmt::Block(ss) => stmts_use_this_or_super(hir, ss),
        Stmt::If {
            test,
            consequent,
            alternate,
        } => {
            expr_uses_this_or_super(hir, *test)
                || stmt_uses_this_or_super(hir, *consequent)
                || alternate.is_some_and(|a| stmt_uses_this_or_super(hir, a))
        }
        Stmt::While { test, body } | Stmt::DoWhile { test, body } => {
            expr_uses_this_or_super(hir, *test) || stmt_uses_this_or_super(hir, *body)
        }
        Stmt::For {
            init,
            test,
            update,
            body,
        } => {
            init.is_some_and(|i| stmt_uses_this_or_super(hir, i))
                || test.is_some_and(|t| expr_uses_this_or_super(hir, t))
                || update.is_some_and(|u| expr_uses_this_or_super(hir, u))
                || stmt_uses_this_or_super(hir, *body)
        }
        Stmt::ForIn { right, body, .. } | Stmt::ForOf { right, body, .. } => {
            expr_uses_this_or_super(hir, *right) || stmt_uses_this_or_super(hir, *body)
        }
        Stmt::Labeled { body, .. } => stmt_uses_this_or_super(hir, *body),
        Stmt::Switch {
            discriminant,
            cases,
        } => {
            expr_uses_this_or_super(hir, *discriminant)
                || cases.iter().any(|c| {
                    c.test.is_some_and(|t| expr_uses_this_or_super(hir, t))
                        || stmts_use_this_or_super(hir, &c.stmts)
                })
        }
        Stmt::Try {
            block,
            catch_body,
            finally_body,
            ..
        } => {
            stmts_use_this_or_super(hir, block)
                || catch_body
                    .as_deref()
                    .is_some_and(|cb| stmts_use_this_or_super(hir, cb))
                || finally_body
                    .as_deref()
                    .is_some_and(|fb| stmts_use_this_or_super(hir, fb))
        }
        Stmt::ExportNamed { decl: Some(d), .. } | Stmt::ExportDefault { decl: Some(d), .. } => {
            stmt_uses_this_or_super(hir, *d)
        }
        Stmt::ExportDefault { expr: Some(e), .. } => expr_uses_this_or_super(hir, *e),
        _ => false,
    }
}

pub(super) fn fn_uses_arguments(hir: &HirUnit, func: &FunctionData) -> bool {
    if func.is_arrow {
        return false;
    }
    if let Some(e) = func.expr_body
        && expr_uses_arguments(hir, e)
    {
        return true;
    }
    stmts_use_arguments(hir, &func.body)
}

fn stmts_use_arguments(hir: &HirUnit, stmts: &[StmtId]) -> bool {
    stmts.iter().any(|&sid| stmt_uses_arguments(hir, sid))
}

fn stmt_uses_arguments(hir: &HirUnit, sid: StmtId) -> bool {
    match &hir.stmts[sid.0 as usize] {
        Stmt::Expr(e) | Stmt::Throw(e) => expr_uses_arguments(hir, *e),
        Stmt::Return(Some(e)) => expr_uses_arguments(hir, *e),
        Stmt::VarDecl { declarators, .. } => declarators
            .iter()
            .any(|d| d.init.is_some_and(|e| expr_uses_arguments(hir, e))),
        Stmt::Block(ss) => stmts_use_arguments(hir, ss),
        Stmt::If {
            test,
            consequent,
            alternate,
        } => {
            expr_uses_arguments(hir, *test)
                || stmt_uses_arguments(hir, *consequent)
                || alternate.is_some_and(|a| stmt_uses_arguments(hir, a))
        }
        Stmt::While { test, body } | Stmt::DoWhile { test, body } => {
            expr_uses_arguments(hir, *test) || stmt_uses_arguments(hir, *body)
        }
        Stmt::For {
            init,
            test,
            update,
            body,
        } => {
            init.is_some_and(|i| stmt_uses_arguments(hir, i))
                || test.is_some_and(|t| expr_uses_arguments(hir, t))
                || update.is_some_and(|u| expr_uses_arguments(hir, u))
                || stmt_uses_arguments(hir, *body)
        }
        Stmt::ForIn { right, body, .. } | Stmt::ForOf { right, body, .. } => {
            expr_uses_arguments(hir, *right) || stmt_uses_arguments(hir, *body)
        }
        Stmt::Labeled { body, .. } => stmt_uses_arguments(hir, *body),
        Stmt::Switch {
            discriminant,
            cases,
        } => {
            expr_uses_arguments(hir, *discriminant)
                || cases.iter().any(|c| {
                    c.test.is_some_and(|t| expr_uses_arguments(hir, t))
                        || stmts_use_arguments(hir, &c.stmts)
                })
        }
        Stmt::Try {
            block,
            catch_body,
            finally_body,
            ..
        } => {
            stmts_use_arguments(hir, block)
                || catch_body
                    .as_deref()
                    .is_some_and(|cb| stmts_use_arguments(hir, cb))
                || finally_body
                    .as_deref()
                    .is_some_and(|fb| stmts_use_arguments(hir, fb))
        }
        _ => false,
    }
}

fn expr_uses_arguments(hir: &HirUnit, eid: ExprId) -> bool {
    match &hir.exprs[eid.0 as usize] {
        Expr::Ident { ref_id } => {
            let r = &hir.references[ref_id.0 as usize];
            r.resolved.is_none() && r.name.as_ref() == "arguments"
        }
        Expr::Function(f) if f.is_arrow => {
            f.expr_body.is_some_and(|e| expr_uses_arguments(hir, e))
                || stmts_use_arguments(hir, &f.body)
        }
        Expr::Function(_) | Expr::Class(_) => false,
        Expr::Member { object, .. }
        | Expr::Await(object)
        | Expr::Yield {
            arg: Some(object), ..
        }
        | Expr::Unary { arg: object, .. } => expr_uses_arguments(hir, *object),
        Expr::Index { object, index, .. } => {
            expr_uses_arguments(hir, *object) || expr_uses_arguments(hir, *index)
        }
        Expr::Call { callee, args, .. } | Expr::New { callee, args } => {
            expr_uses_arguments(hir, *callee)
                || args.iter().any(|&a| expr_uses_arguments(hir, a.expr_id()))
        }
        Expr::Sequence(exprs) => exprs.iter().any(|&e| expr_uses_arguments(hir, e)),
        Expr::Binary { left, right, .. } | Expr::Logical { left, right, .. } => {
            expr_uses_arguments(hir, *left) || expr_uses_arguments(hir, *right)
        }
        Expr::Conditional {
            test,
            consequent,
            alternate,
        } => {
            expr_uses_arguments(hir, *test)
                || expr_uses_arguments(hir, *consequent)
                || expr_uses_arguments(hir, *alternate)
        }
        Expr::Assign { target, value, .. } => {
            let target_uses = match target {
                lyze_hir::AssignTarget::Member { object, .. } => expr_uses_arguments(hir, *object),
                lyze_hir::AssignTarget::Index { object, index } => {
                    expr_uses_arguments(hir, *object) || expr_uses_arguments(hir, *index)
                }
                lyze_hir::AssignTarget::Binding { .. }
                | lyze_hir::AssignTarget::Pattern { .. }
                | lyze_hir::AssignTarget::Other => false,
            };
            target_uses || expr_uses_arguments(hir, *value)
        }
        Expr::Array(items) => items.iter().any(|it| match it {
            ArrayItem::Expr(e) | ArrayItem::Spread(e) => expr_uses_arguments(hir, *e),
        }),
        Expr::Object(props) => props.iter().any(|p| match p {
            ObjectProp::Prop { value, .. } | ObjectProp::Spread(value) => {
                expr_uses_arguments(hir, *value)
            }
            ObjectProp::Computed { key, value } => {
                expr_uses_arguments(hir, *key) || expr_uses_arguments(hir, *value)
            }
        }),
        Expr::Template { exprs, .. } => exprs.iter().any(|&e| expr_uses_arguments(hir, e)),
        _ => false,
    }
}

pub(super) fn fn_returns_this_with_lookup(
    hir: &HirUnit,
    func: &FunctionData,
    store: &crate::ty::TypeStore,
    class_nom: Option<crate::ty::NominalId>,
) -> bool {
    if func.is_arrow || func.is_async {
        return false;
    }
    if let Some(e) = func.expr_body {
        return expr_returns_this(hir, e, store, class_nom);
    }
    let mut saw_return_this = false;
    let mut ok = true;
    check_stmts_return_this(
        hir,
        &func.body,
        store,
        class_nom,
        &mut saw_return_this,
        &mut ok,
    );
    saw_return_this && ok
}

fn expr_returns_this(
    hir: &HirUnit,
    eid: ExprId,
    store: &crate::ty::TypeStore,
    class_nom: Option<crate::ty::NominalId>,
) -> bool {
    match &hir.exprs[eid.0 as usize] {
        Expr::This => true,
        Expr::Call { callee, .. } => {
            if let Expr::Member { object, prop, .. } = &hir.exprs[callee.0 as usize] {
                let is_super = matches!(hir.exprs[object.0 as usize], Expr::Super);
                let is_this = matches!(hir.exprs[object.0 as usize], Expr::This);
                if (is_super || is_this)
                    && let Some(nom) = class_nom
                {
                    let start = if is_super {
                        store.nominal_parent(nom)
                    } else {
                        Some(nom)
                    };
                    let mut cur = start;
                    let mut steps = 0usize;
                    while let Some(pid) = cur {
                        if let Some(inst) = store.nominal_instance_ty(pid)
                            && let crate::ty::Ty::Object(obj) = store.get(inst)
                            && let Some(p) = obj.properties.iter().find(|p| p.name == *prop)
                            && let crate::ty::Ty::Callable(c) = store.get(p.ty)
                            && let Some(sig) = c.call_sigs.first()
                        {
                            return sig.returns_this;
                        }
                        cur = store.nominal_parent(pid);
                        steps += 1;
                        if steps > 32 {
                            break;
                        }
                    }
                }
            }
            false
        }
        _ => false,
    }
}

fn check_stmts_return_this(
    hir: &HirUnit,
    stmts: &[StmtId],
    store: &crate::ty::TypeStore,
    class_nom: Option<crate::ty::NominalId>,
    saw: &mut bool,
    ok: &mut bool,
) {
    for &sid in stmts {
        if !*ok {
            return;
        }
        match &hir.stmts[sid.0 as usize] {
            Stmt::Return(Some(e)) => {
                if expr_returns_this(hir, *e, store, class_nom) {
                    *saw = true;
                } else {
                    *ok = false;
                }
            }
            Stmt::Return(None) => *ok = false,
            Stmt::Block(ss) => check_stmts_return_this(hir, ss, store, class_nom, saw, ok),
            Stmt::If {
                consequent,
                alternate,
                ..
            } => {
                check_stmts_return_this(hir, &[*consequent], store, class_nom, saw, ok);
                if let Some(a) = alternate {
                    check_stmts_return_this(hir, &[*a], store, class_nom, saw, ok);
                }
            }
            Stmt::While { body, .. } | Stmt::DoWhile { body, .. } | Stmt::For { body, .. } => {
                check_stmts_return_this(hir, &[*body], store, class_nom, saw, ok);
            }
            Stmt::ForIn { body, .. } | Stmt::ForOf { body, .. } | Stmt::Labeled { body, .. } => {
                check_stmts_return_this(hir, &[*body], store, class_nom, saw, ok);
            }
            Stmt::Switch { cases, .. } => {
                for c in cases {
                    check_stmts_return_this(hir, &c.stmts, store, class_nom, saw, ok);
                }
            }
            Stmt::Try {
                block,
                catch_body,
                finally_body,
                ..
            } => {
                check_stmts_return_this(hir, block, store, class_nom, saw, ok);
                if let Some(cb) = catch_body.as_deref() {
                    check_stmts_return_this(hir, cb, store, class_nom, saw, ok);
                }
                if let Some(fb) = finally_body.as_deref() {
                    check_stmts_return_this(hir, fb, store, class_nom, saw, ok);
                }
            }
            _ => {}
        }
    }
}

fn expr_uses_this_or_super(hir: &HirUnit, eid: ExprId) -> bool {
    match &hir.exprs[eid.0 as usize] {
        Expr::This | Expr::Super => true,
        Expr::Function(f) if f.is_arrow => fn_uses_this_or_super(hir, f),
        Expr::Function(_) | Expr::Class(_) => false,
        Expr::Member { object, .. }
        | Expr::Await(object)
        | Expr::Yield {
            arg: Some(object), ..
        }
        | Expr::Unary { arg: object, .. } => expr_uses_this_or_super(hir, *object),
        Expr::Index { object, index, .. } => {
            expr_uses_this_or_super(hir, *object) || expr_uses_this_or_super(hir, *index)
        }
        Expr::Call { callee, args, .. } | Expr::New { callee, args } => {
            expr_uses_this_or_super(hir, *callee)
                || args
                    .iter()
                    .any(|&a| expr_uses_this_or_super(hir, a.expr_id()))
        }
        Expr::Sequence(exprs) => exprs.iter().any(|&e| expr_uses_this_or_super(hir, e)),
        Expr::Binary { left, right, .. } | Expr::Logical { left, right, .. } => {
            expr_uses_this_or_super(hir, *left) || expr_uses_this_or_super(hir, *right)
        }
        Expr::Conditional {
            test,
            consequent,
            alternate,
        } => {
            expr_uses_this_or_super(hir, *test)
                || expr_uses_this_or_super(hir, *consequent)
                || expr_uses_this_or_super(hir, *alternate)
        }
        Expr::Assign { target, value, .. } => {
            let target_uses = match target {
                lyze_hir::AssignTarget::Member { object, .. } => {
                    expr_uses_this_or_super(hir, *object)
                }
                lyze_hir::AssignTarget::Index { object, index } => {
                    expr_uses_this_or_super(hir, *object) || expr_uses_this_or_super(hir, *index)
                }
                lyze_hir::AssignTarget::Binding { .. }
                | lyze_hir::AssignTarget::Pattern { .. }
                | lyze_hir::AssignTarget::Other => false,
            };
            target_uses || expr_uses_this_or_super(hir, *value)
        }
        Expr::Array(items) => items.iter().any(|it| match it {
            ArrayItem::Expr(e) | ArrayItem::Spread(e) => expr_uses_this_or_super(hir, *e),
        }),
        Expr::Object(props) => props.iter().any(|p| match p {
            ObjectProp::Prop { value, .. } | ObjectProp::Spread(value) => {
                expr_uses_this_or_super(hir, *value)
            }
            ObjectProp::Computed { key, value } => {
                expr_uses_this_or_super(hir, *key) || expr_uses_this_or_super(hir, *value)
            }
        }),
        Expr::Template { exprs, .. } => exprs.iter().any(|&e| expr_uses_this_or_super(hir, e)),
        _ => false,
    }
}

impl<'a> InferCtx<'a> {
    fn stmt_may_return(&self, sid: StmtId) -> bool {
        match &self.hir.stmts[sid.0 as usize] {
            Stmt::Return(_) => true,
            Stmt::Block(ss) => ss.iter().any(|&s| self.stmt_may_return(s)),
            Stmt::If {
                consequent,
                alternate,
                ..
            } => {
                self.stmt_may_return(*consequent)
                    || alternate.is_some_and(|a| self.stmt_may_return(a))
            }
            Stmt::Try {
                block,
                catch_body,
                finally_body,
                ..
            } => {
                block.iter().any(|&s| self.stmt_may_return(s))
                    || catch_body
                        .as_ref()
                        .is_some_and(|h| h.iter().any(|&s| self.stmt_may_return(s)))
                    || finally_body
                        .as_ref()
                        .is_some_and(|f| f.iter().any(|&s| self.stmt_may_return(s)))
            }
            _ => false,
        }
    }

    pub(super) fn enrich_this_field_deltas(
        &self,
        stmts: &[StmtId],
        exit_env: Option<&super::FlowEnv>,
        deltas: &mut Vec<(Box<str>, crate::ty::ExportedTy)>,
    ) {
        let prefix = if stmts.len() > 1 {
            &stmts[..stmts.len() - 1]
        } else {
            &[]
        };
        if prefix.iter().any(|&sid| self.stmt_may_return(sid)) {
            return;
        }
        if let Some(env) = exit_env {
            for (path, &ty) in &env.path_narrowings {
                if path.root != super::flow::AccessRoot::This || path.props.len() != 1 {
                    continue;
                }
                let prop = &path.props[0];
                if matches!(
                    self.store.get(ty),
                    Ty::Unknown | Ty::Any | Ty::Dynamic(_) | Ty::Never | Ty::Error | Ty::Void
                ) || self.store.is_nullable(ty)
                {
                    continue;
                }
                let exp_ty = crate::ty::export_ty_nominal_ref(&self.store, ty);
                if matches!(
                    exp_ty,
                    crate::ty::ExportedTy::Unknown
                        | crate::ty::ExportedTy::Any
                        | crate::ty::ExportedTy::Null
                        | crate::ty::ExportedTy::Undefined
                        | crate::ty::ExportedTy::Never
                        | crate::ty::ExportedTy::Error
                ) {
                    continue;
                }
                if let Some(slot) = deltas.iter_mut().find(|(k, _)| k == prop) {
                    slot.1 = exp_ty;
                } else if deltas.len() < 8 {
                    deltas.push((prop.clone(), exp_ty));
                }
            }
        }
        for &stmt_id in stmts {
            if let Stmt::Expr(expr_id) = &self.hir.stmts[stmt_id.0 as usize]
                && let Expr::Assign {
                    target: lyze_hir::AssignTarget::Member { object, prop },
                    op: lyze_hir::AssignOp::Assign,
                    value,
                } = &self.hir.exprs[expr_id.0 as usize]
                && matches!(self.hir.exprs[object.0 as usize], Expr::This)
            {
                self.push_this_field_delta_from_expr(*value, prop, deltas);
            } else if let Stmt::If {
                test,
                consequent,
                alternate: None,
            } = &self.hir.stmts[stmt_id.0 as usize]
                && let Some(guard_prop) = self.match_this_null_guard(*test)
            {
                self.collect_guarded_this_new_deltas(*consequent, &guard_prop, deltas);
            }
        }
    }

    pub(super) fn extract_interface_this_field_deltas(
        &self,
        func: &FunctionData,
        env: &super::FlowEnv,
    ) -> Vec<(Box<str>, crate::ty::ExportedTy)> {
        let mut deltas = Vec::new();
        for &stmt_id in &func.body {
            if let Stmt::Expr(expr_id) = &self.hir.stmts[stmt_id.0 as usize]
                && let Expr::Assign {
                    target: lyze_hir::AssignTarget::Member { object, prop },
                    op: lyze_hir::AssignOp::Assign,
                    value,
                } = &self.hir.exprs[expr_id.0 as usize]
                && matches!(self.hir.exprs[object.0 as usize], Expr::This)
            {
                if let Some(ty) = self.resolve_interface_rhs_ty(*value, env) {
                    self.push_this_field_delta_ty(ty, prop, &mut deltas);
                }
            } else if let Stmt::If {
                test,
                consequent,
                alternate: None,
            } = &self.hir.stmts[stmt_id.0 as usize]
                && let Some(guard_prop) = self.match_this_null_guard(*test)
                && let Some(val_expr) = self.find_this_assign_in_stmt(*consequent, &guard_prop)
                && let Some(ty) = self.resolve_interface_rhs_ty(val_expr, env)
            {
                self.push_this_field_delta_ty(ty, &guard_prop, &mut deltas);
            }
        }
        deltas
    }

    fn resolve_interface_rhs_ty(
        &self,
        expr_id: ExprId,
        env: &super::FlowEnv,
    ) -> Option<crate::ty::TypeId> {
        match &self.hir.exprs[expr_id.0 as usize] {
            Expr::New { callee, .. } => {
                if let Expr::Ident { ref_id } = &self.hir.exprs[callee.0 as usize]
                    && let Some(b) = self.hir.references[ref_id.0 as usize].resolved
                {
                    let ctor_ty = env.get_binding(b);
                    if let Ty::Callable(c) = self.store.get(ctor_ty)
                        && let Some(sig) = c.ctor_sigs.first()
                    {
                        return Some(sig.ret);
                    }
                    if let Some(&inst) = self.class_instances.get(&b) {
                        return Some(inst);
                    }
                }
                None
            }
            Expr::Ident { ref_id } => {
                let b = self.hir.references[ref_id.0 as usize].resolved?;
                let ty = env.get_binding(b);
                if matches!(
                    self.store.get(ty),
                    Ty::Unknown | Ty::Any | Ty::Dynamic(_) | Ty::Never | Ty::Error | Ty::Void
                ) || self.store.is_nullable(ty)
                {
                    None
                } else {
                    Some(ty)
                }
            }
            _ => None,
        }
    }

    fn match_this_null_guard(&self, test: ExprId) -> Option<Box<str>> {
        match &self.hir.exprs[test.0 as usize] {
            Expr::Binary {
                op: lyze_hir::BinaryOp::StrictEq | lyze_hir::BinaryOp::Eq,
                left,
                right,
            } => {
                let is_right_null = matches!(
                    self.hir.exprs[right.0 as usize],
                    Expr::Null | Expr::Undefined
                );
                let is_left_null = matches!(
                    self.hir.exprs[left.0 as usize],
                    Expr::Null | Expr::Undefined
                );
                let target = if is_right_null {
                    *left
                } else if is_left_null {
                    *right
                } else {
                    return None;
                };
                if let Expr::Member { object, prop, .. } = &self.hir.exprs[target.0 as usize]
                    && matches!(self.hir.exprs[object.0 as usize], Expr::This)
                {
                    return Some(prop.clone());
                }
                None
            }
            Expr::Unary {
                op: lyze_hir::UnaryOp::Not,
                arg,
            } => {
                if let Expr::Member { object, prop, .. } = &self.hir.exprs[arg.0 as usize]
                    && matches!(self.hir.exprs[object.0 as usize], Expr::This)
                {
                    return Some(prop.clone());
                }
                None
            }
            _ => None,
        }
    }

    fn find_this_assign_in_stmt(&self, sid: StmtId, prop: &str) -> Option<ExprId> {
        match &self.hir.stmts[sid.0 as usize] {
            Stmt::Expr(eid) => {
                if let Expr::Assign {
                    target: lyze_hir::AssignTarget::Member { object, prop: p },
                    op: lyze_hir::AssignOp::Assign,
                    value,
                } = &self.hir.exprs[eid.0 as usize]
                    && matches!(self.hir.exprs[object.0 as usize], Expr::This)
                    && p.as_ref() == prop
                {
                    return Some(*value);
                }
                None
            }
            Stmt::Block(ss) => ss
                .iter()
                .find_map(|&s| self.find_this_assign_in_stmt(s, prop)),
            _ => None,
        }
    }

    fn collect_guarded_this_new_deltas(
        &self,
        consequent: StmtId,
        guard_prop: &str,
        deltas: &mut Vec<(Box<str>, crate::ty::ExportedTy)>,
    ) {
        if let Some(value) = self.find_this_assign_in_stmt(consequent, guard_prop) {
            self.push_this_field_delta_from_expr(value, guard_prop, deltas);
        }
    }

    fn push_this_field_delta_from_expr(
        &self,
        value: ExprId,
        prop: &str,
        deltas: &mut Vec<(Box<str>, crate::ty::ExportedTy)>,
    ) {
        let rhs_ty = self
            .expr_types
            .get(value.0 as usize)
            .copied()
            .unwrap_or(TypeStore::UNKNOWN);
        self.push_this_field_delta_ty(rhs_ty, prop, deltas);
    }

    fn push_this_field_delta_ty(
        &self,
        rhs_ty: crate::ty::TypeId,
        prop: &str,
        deltas: &mut Vec<(Box<str>, crate::ty::ExportedTy)>,
    ) {
        if matches!(
            self.store.get(rhs_ty),
            Ty::Unknown | Ty::Any | Ty::Dynamic(_) | Ty::Never | Ty::Error | Ty::Void
        ) || self.store.is_nullable(rhs_ty)
        {
            return;
        }
        let exp_ty = crate::ty::export_ty_nominal_ref(&self.store, rhs_ty);
        if matches!(
            exp_ty,
            crate::ty::ExportedTy::Unknown
                | crate::ty::ExportedTy::Any
                | crate::ty::ExportedTy::Null
                | crate::ty::ExportedTy::Undefined
                | crate::ty::ExportedTy::Never
                | crate::ty::ExportedTy::Error
        ) {
            return;
        }
        if let Some(slot) = deltas.iter_mut().find(|(k, _)| k.as_ref() == prop) {
            slot.1 = exp_ty;
        } else if deltas.len() < 8 {
            deltas.push((Box::from(prop), exp_ty));
        }
    }
}
