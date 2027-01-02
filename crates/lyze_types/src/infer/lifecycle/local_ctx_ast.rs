use std::collections::HashSet;

use lyze_hir::{BindingId, Expr, ExprId, FunctionData, HirUnit, Stmt, StmtId};

use crate::ty::{Ty, TypeId, TypeStore};

#[derive(Clone, Debug)]
pub(in crate::infer) struct LocalFnCallSite {
    pub(in crate::infer) args: Vec<TypeId>,
    pub(in crate::infer) outer_reads: Vec<(BindingId, TypeId)>,
}

pub(super) fn store_contains_unknown_or_dynamic(store: &TypeStore, ty: TypeId, depth: u8) -> bool {
    if depth > 6 {
        return false;
    }
    match store.get(ty) {
        Ty::Unknown | Ty::Dynamic(_) => true,
        Ty::Array(e) | Ty::Promise(e) | Ty::Set(e) => {
            store_contains_unknown_or_dynamic(store, *e, depth + 1)
        }
        Ty::Map(k, v) => {
            store_contains_unknown_or_dynamic(store, *k, depth + 1)
                || store_contains_unknown_or_dynamic(store, *v, depth + 1)
        }
        Ty::Tuple(ts) | Ty::Union(ts) => ts
            .iter()
            .any(|&t| store_contains_unknown_or_dynamic(store, t, depth + 1)),
        Ty::Object(obj) => {
            if let Some(nom) = obj.nominal
                && store.is_stdlib_nominal(nom)
            {
                return false;
            }
            obj.properties
                .iter()
                .any(|p| store_contains_unknown_or_dynamic(store, p.ty, depth + 1))
                || obj
                    .string_index
                    .is_some_and(|i| store_contains_unknown_or_dynamic(store, i, depth + 1))
                || obj
                    .number_index
                    .is_some_and(|i| store_contains_unknown_or_dynamic(store, i, depth + 1))
        }
        _ => false,
    }
}

pub(super) fn fn_runtime_guards_param(
    hir: &HirUnit,
    func: &FunctionData,
    param_b: BindingId,
) -> bool {
    let mut visited = HashSet::new();
    if let Some(e) = func.expr_body
        && expr_guards_param(hir, e, param_b, &mut visited)
    {
        return true;
    }
    func.body
        .iter()
        .any(|&sid| stmt_guards_param(hir, sid, param_b, &mut visited))
}

fn is_param_ident(hir: &HirUnit, eid: ExprId, param_b: BindingId) -> bool {
    matches!(
        &hir.exprs[eid.0 as usize],
        Expr::Ident { ref_id } if hir.references[ref_id.0 as usize].resolved == Some(param_b)
    )
}

fn is_null_or_undef(hir: &HirUnit, eid: ExprId) -> bool {
    matches!(&hir.exprs[eid.0 as usize], Expr::Null | Expr::Undefined)
}

fn is_array_is_array_of(hir: &HirUnit, eid: ExprId, param_b: BindingId) -> bool {
    let Expr::Call { callee, args, .. } = &hir.exprs[eid.0 as usize] else {
        return false;
    };
    if args.len() != 1 || !is_param_ident(hir, args[0].expr_id(), param_b) {
        return false;
    }
    matches!(
        &hir.exprs[callee.0 as usize],
        Expr::Member { object, prop, .. }
            if prop.as_ref() == "isArray"
                && matches!(
                    &hir.exprs[object.0 as usize],
                    Expr::Ident { ref_id } if hir.references[ref_id.0 as usize].name.as_ref() == "Array"
                )
    )
}

fn test_guards_param(hir: &HirUnit, test: ExprId, param_b: BindingId) -> bool {
    if is_param_ident(hir, test, param_b) || is_array_is_array_of(hir, test, param_b) {
        return true;
    }
    match &hir.exprs[test.0 as usize] {
        Expr::Unary {
            op: lyze_hir::UnaryOp::Not | lyze_hir::UnaryOp::Typeof,
            arg,
        } => test_guards_param(hir, *arg, param_b),
        Expr::Binary { op, left, right } => {
            if matches!(op, lyze_hir::BinaryOp::Instanceof) && is_param_ident(hir, *left, param_b) {
                return true;
            }
            if matches!(
                op,
                lyze_hir::BinaryOp::Eq
                    | lyze_hir::BinaryOp::Neq
                    | lyze_hir::BinaryOp::StrictEq
                    | lyze_hir::BinaryOp::StrictNeq
            ) {
                let l_is_typeof = matches!(
                    &hir.exprs[left.0 as usize],
                    Expr::Unary { op: lyze_hir::UnaryOp::Typeof, arg }
                        if is_param_ident(hir, *arg, param_b)
                );
                let r_is_typeof = matches!(
                    &hir.exprs[right.0 as usize],
                    Expr::Unary { op: lyze_hir::UnaryOp::Typeof, arg }
                        if is_param_ident(hir, *arg, param_b)
                );
                if l_is_typeof || r_is_typeof {
                    return true;
                }
                if (is_param_ident(hir, *left, param_b) && is_null_or_undef(hir, *right))
                    || (is_param_ident(hir, *right, param_b) && is_null_or_undef(hir, *left))
                {
                    return true;
                }
            }
            false
        }
        Expr::Logical { left, right, .. } => {
            test_guards_param(hir, *left, param_b) || test_guards_param(hir, *right, param_b)
        }
        _ => false,
    }
}

fn stmt_guards_param(
    hir: &HirUnit,
    sid: StmtId,
    param_b: BindingId,
    visited: &mut HashSet<ExprId>,
) -> bool {
    match &hir.stmts[sid.0 as usize] {
        Stmt::If {
            test,
            consequent,
            alternate,
        } => {
            test_guards_param(hir, *test, param_b)
                || expr_guards_param(hir, *test, param_b, visited)
                || stmt_guards_param(hir, *consequent, param_b, visited)
                || alternate.is_some_and(|a| stmt_guards_param(hir, a, param_b, visited))
        }
        Stmt::Block(ss) => ss
            .iter()
            .any(|&s| stmt_guards_param(hir, s, param_b, visited)),
        Stmt::Expr(e) | Stmt::Throw(e) => expr_guards_param(hir, *e, param_b, visited),
        Stmt::Return(Some(e)) => expr_guards_param(hir, *e, param_b, visited),
        Stmt::VarDecl { declarators, .. } => declarators
            .iter()
            .filter_map(|d| d.init)
            .any(|e| expr_guards_param(hir, e, param_b, visited)),
        Stmt::While { test, body } | Stmt::DoWhile { body, test } => {
            expr_guards_param(hir, *test, param_b, visited)
                || stmt_guards_param(hir, *body, param_b, visited)
        }
        Stmt::For {
            init,
            test,
            update,
            body,
        } => {
            init.is_some_and(|s| stmt_guards_param(hir, s, param_b, visited))
                || test.is_some_and(|e| expr_guards_param(hir, e, param_b, visited))
                || update.is_some_and(|e| expr_guards_param(hir, e, param_b, visited))
                || stmt_guards_param(hir, *body, param_b, visited)
        }
        Stmt::ForOf { right, body, .. } | Stmt::ForIn { right, body, .. } => {
            expr_guards_param(hir, *right, param_b, visited)
                || stmt_guards_param(hir, *body, param_b, visited)
        }
        Stmt::Try {
            block,
            catch_body,
            finally_body,
            ..
        } => {
            block
                .iter()
                .any(|&s| stmt_guards_param(hir, s, param_b, visited))
                || catch_body.as_ref().is_some_and(|cb| {
                    cb.iter()
                        .any(|&s| stmt_guards_param(hir, s, param_b, visited))
                })
                || finally_body.as_ref().is_some_and(|fb| {
                    fb.iter()
                        .any(|&s| stmt_guards_param(hir, s, param_b, visited))
                })
        }
        Stmt::Labeled { body, .. } => stmt_guards_param(hir, *body, param_b, visited),
        _ => false,
    }
}

fn expr_guards_param(
    hir: &HirUnit,
    eid: ExprId,
    param_b: BindingId,
    visited: &mut HashSet<ExprId>,
) -> bool {
    if !visited.insert(eid) {
        return false;
    }
    if is_array_is_array_of(hir, eid, param_b) {
        return true;
    }
    match &hir.exprs[eid.0 as usize] {
        Expr::Conditional {
            test,
            consequent,
            alternate,
        } => {
            test_guards_param(hir, *test, param_b)
                || expr_guards_param(hir, *test, param_b, visited)
                || expr_guards_param(hir, *consequent, param_b, visited)
                || expr_guards_param(hir, *alternate, param_b, visited)
        }
        Expr::Unary {
            op: lyze_hir::UnaryOp::Typeof,
            arg,
        } => is_param_ident(hir, *arg, param_b),
        Expr::Binary { op, left, right } => {
            if matches!(op, lyze_hir::BinaryOp::Instanceof) && is_param_ident(hir, *left, param_b) {
                return true;
            }
            if matches!(
                op,
                lyze_hir::BinaryOp::Eq
                    | lyze_hir::BinaryOp::Neq
                    | lyze_hir::BinaryOp::StrictEq
                    | lyze_hir::BinaryOp::StrictNeq
            ) && ((is_param_ident(hir, *left, param_b) && is_null_or_undef(hir, *right))
                || (is_param_ident(hir, *right, param_b) && is_null_or_undef(hir, *left)))
            {
                return true;
            }
            expr_guards_param(hir, *left, param_b, visited)
                || expr_guards_param(hir, *right, param_b, visited)
        }
        Expr::Logical { left, right, .. } => {
            expr_guards_param(hir, *left, param_b, visited)
                || expr_guards_param(hir, *right, param_b, visited)
        }
        Expr::Call { callee, args, .. } | Expr::New { callee, args } => {
            expr_guards_param(hir, *callee, param_b, visited)
                || args
                    .iter()
                    .any(|a| expr_guards_param(hir, a.expr_id(), param_b, visited))
        }
        Expr::Assign { value, .. } => expr_guards_param(hir, *value, param_b, visited),
        Expr::Member { object, .. } => expr_guards_param(hir, *object, param_b, visited),
        _ => false,
    }
}

pub(super) fn collect_fn_body_ids(
    hir: &HirUnit,
    func: &FunctionData,
    exprs: &mut HashSet<ExprId>,
    bindings: &mut HashSet<BindingId>,
) {
    for p in &func.params {
        if let Some(b) = p.binding {
            bindings.insert(b);
        }
        if let Some(e) = p.default {
            collect_expr_ids(hir, e, exprs, bindings);
        }
    }
    if let Some(e) = func.expr_body {
        collect_expr_ids(hir, e, exprs, bindings);
    }
    for &sid in &func.body {
        collect_stmt_ids(hir, sid, exprs, bindings);
    }
}

fn collect_stmt_ids(
    hir: &HirUnit,
    sid: StmtId,
    exprs: &mut HashSet<ExprId>,
    bindings: &mut HashSet<BindingId>,
) {
    match &hir.stmts[sid.0 as usize] {
        Stmt::Expr(e) | Stmt::Throw(e) => collect_expr_ids(hir, *e, exprs, bindings),
        Stmt::Return(Some(e)) => collect_expr_ids(hir, *e, exprs, bindings),
        Stmt::Block(ss) => {
            for &s in ss {
                collect_stmt_ids(hir, s, exprs, bindings);
            }
        }
        Stmt::VarDecl { declarators, .. } => {
            for d in declarators {
                if let lyze_hir::Pattern::Ident(b) = d.pattern {
                    bindings.insert(b);
                }
                if let Some(e) = d.init {
                    collect_expr_ids(hir, e, exprs, bindings);
                }
            }
        }
        Stmt::If {
            test,
            consequent,
            alternate,
        } => {
            collect_expr_ids(hir, *test, exprs, bindings);
            collect_stmt_ids(hir, *consequent, exprs, bindings);
            if let Some(alt) = alternate {
                collect_stmt_ids(hir, *alt, exprs, bindings);
            }
        }
        Stmt::While { test, body } | Stmt::DoWhile { body, test } => {
            collect_expr_ids(hir, *test, exprs, bindings);
            collect_stmt_ids(hir, *body, exprs, bindings);
        }
        Stmt::For {
            init,
            test,
            update,
            body,
        } => {
            if let Some(i) = init {
                collect_stmt_ids(hir, *i, exprs, bindings);
            }
            if let Some(t) = test {
                collect_expr_ids(hir, *t, exprs, bindings);
            }
            if let Some(u) = update {
                collect_expr_ids(hir, *u, exprs, bindings);
            }
            collect_stmt_ids(hir, *body, exprs, bindings);
        }
        Stmt::ForOf {
            binding,
            right,
            body,
            ..
        }
        | Stmt::ForIn {
            binding,
            right,
            body,
            ..
        } => {
            if let Some(b) = binding {
                bindings.insert(*b);
            }
            collect_expr_ids(hir, *right, exprs, bindings);
            collect_stmt_ids(hir, *body, exprs, bindings);
        }
        Stmt::Try {
            block,
            catch_param,
            catch_body,
            finally_body,
        } => {
            for &s in block {
                collect_stmt_ids(hir, s, exprs, bindings);
            }
            if let Some(b) = catch_param {
                bindings.insert(*b);
            }
            if let Some(cb) = catch_body {
                for &s in cb {
                    collect_stmt_ids(hir, s, exprs, bindings);
                }
            }
            if let Some(fb) = finally_body {
                for &s in fb {
                    collect_stmt_ids(hir, s, exprs, bindings);
                }
            }
        }
        Stmt::Switch {
            discriminant,
            cases,
        } => {
            collect_expr_ids(hir, *discriminant, exprs, bindings);
            for c in cases {
                if let Some(t) = c.test {
                    collect_expr_ids(hir, t, exprs, bindings);
                }
                for &s in &c.stmts {
                    collect_stmt_ids(hir, s, exprs, bindings);
                }
            }
        }
        Stmt::Labeled { body, .. } => collect_stmt_ids(hir, *body, exprs, bindings),
        Stmt::FunctionDecl(f) => {
            if let Some(b) = f.name {
                bindings.insert(b);
            }
            collect_fn_body_ids(hir, f, exprs, bindings);
        }
        _ => {}
    }
}

fn collect_expr_ids(
    hir: &HirUnit,
    eid: ExprId,
    exprs: &mut HashSet<ExprId>,
    bindings: &mut HashSet<BindingId>,
) {
    if !exprs.insert(eid) {
        return;
    }
    match &hir.exprs[eid.0 as usize] {
        Expr::Member { object, .. } => collect_expr_ids(hir, *object, exprs, bindings),
        Expr::Index { object, index, .. } => {
            collect_expr_ids(hir, *object, exprs, bindings);
            collect_expr_ids(hir, *index, exprs, bindings);
        }
        Expr::Call { callee, args, .. } | Expr::New { callee, args } => {
            collect_expr_ids(hir, *callee, exprs, bindings);
            for a in args {
                collect_expr_ids(hir, a.expr_id(), exprs, bindings);
            }
        }
        Expr::Binary { left, right, .. } | Expr::Logical { left, right, .. } => {
            collect_expr_ids(hir, *left, exprs, bindings);
            collect_expr_ids(hir, *right, exprs, bindings);
        }
        Expr::Unary { arg, .. } | Expr::Await(arg) | Expr::Yield { arg: Some(arg), .. } => {
            collect_expr_ids(hir, *arg, exprs, bindings);
        }
        Expr::Conditional {
            test,
            consequent,
            alternate,
        } => {
            collect_expr_ids(hir, *test, exprs, bindings);
            collect_expr_ids(hir, *consequent, exprs, bindings);
            collect_expr_ids(hir, *alternate, exprs, bindings);
        }
        Expr::Assign { target, value, .. } => {
            match target {
                lyze_hir::AssignTarget::Member { object, .. } => {
                    collect_expr_ids(hir, *object, exprs, bindings);
                }
                lyze_hir::AssignTarget::Index { object, index } => {
                    collect_expr_ids(hir, *object, exprs, bindings);
                    collect_expr_ids(hir, *index, exprs, bindings);
                }
                _ => {}
            }
            collect_expr_ids(hir, *value, exprs, bindings);
        }
        Expr::Array(items) => {
            for item in items {
                let (lyze_hir::ArrayItem::Expr(e) | lyze_hir::ArrayItem::Spread(e)) = item;
                collect_expr_ids(hir, *e, exprs, bindings);
            }
        }
        Expr::Object(props) => {
            for p in props {
                match p {
                    lyze_hir::ObjectProp::Prop { value, .. }
                    | lyze_hir::ObjectProp::Spread(value) => {
                        collect_expr_ids(hir, *value, exprs, bindings);
                    }
                    lyze_hir::ObjectProp::Computed { key, value } => {
                        collect_expr_ids(hir, *key, exprs, bindings);
                        collect_expr_ids(hir, *value, exprs, bindings);
                    }
                }
            }
        }
        Expr::Template {
            exprs: tpl_exprs, ..
        } => {
            for &p in tpl_exprs {
                collect_expr_ids(hir, p, exprs, bindings);
            }
        }
        Expr::Sequence(es) => {
            for &e in es {
                collect_expr_ids(hir, e, exprs, bindings);
            }
        }
        Expr::Function(f) => collect_fn_body_ids(hir, f, exprs, bindings),
        _ => {}
    }
}
