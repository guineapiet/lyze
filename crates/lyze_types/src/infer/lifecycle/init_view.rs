use std::collections::HashSet;

use lyze_hir::{
    AssignOp, AssignTarget, ClassData, ClassMethod, Expr, ExprId, HirUnit, Stmt, StmtId,
};

use crate::ty::{Ty, TypeId, TypeStore};

pub(crate) fn is_init_method_name(name: &str) -> bool {
    matches!(name, "init" | "_init" | "setup")
}

pub(crate) fn is_dispose_method_name(name: &str) -> bool {
    name.starts_with("dispose")
}

pub(crate) fn is_init_excluded_method(name: &str) -> bool {
    name == "constructor" || is_init_method_name(name) || is_dispose_method_name(name)
}

#[derive(Default)]
struct InitWriteState {
    definite: HashSet<Box<str>>,
    terminated: bool,
}

pub(crate) fn compute_monotonic_init_fields_split(
    hir: &HirUnit,
    store: &TypeStore,
    class: &ClassData,
    annotated_nullable_fields: &HashSet<Box<str>>,
    expr_types: &[TypeId],
    strict: bool,
) -> (HashSet<Box<str>>, HashSet<Box<str>>) {
    if strict || annotated_nullable_fields.is_empty() {
        return (HashSet::new(), HashSet::new());
    }

    let mut ctor_written: HashSet<Box<str>> = HashSet::new();
    let mut init_written: HashSet<Box<str>> = HashSet::new();
    if let Some(ctor) = &class.constructor {
        let mut guaranteed_non_null_init = HashSet::new();
        for &sid in &ctor.body {
            if let Stmt::Expr(eid) = &hir.stmts[sid.0 as usize]
                && let Expr::Assign {
                    target: AssignTarget::Member { object, prop },
                    value,
                    ..
                } = &hir.exprs[eid.0 as usize]
                && matches!(hir.exprs[object.0 as usize], Expr::This)
                && matches!(
                    hir.exprs[value.0 as usize],
                    Expr::Object(_)
                        | Expr::Array(_)
                        | Expr::New { .. }
                        | Expr::Str(_)
                        | Expr::Number(_)
                        | Expr::Bool(_)
                        | Expr::Template { .. }
                        | Expr::Function(_)
                        | Expr::Class(_)
                )
            {
                guaranteed_non_null_init.insert(prop.clone());
            }
        }
        let mut state = InitWriteState::default();
        analyze_stmts(hir, store, &ctor.body, expr_types, &mut state);
        for field in state.definite {
            if annotated_nullable_fields.contains(&field)
                && guaranteed_non_null_init.contains(&field)
            {
                ctor_written.insert(field.clone());
                init_written.insert(field);
            }
        }
    }
    for m in class
        .methods
        .iter()
        .filter(|m| !m.is_static && is_init_method_name(&m.name))
    {
        let writes = method_definite_non_null_this_writes(hir, store, m, expr_types);
        for field in writes {
            if annotated_nullable_fields.contains(&field) {
                init_written.insert(field);
            }
        }
    }

    if init_written.is_empty() {
        return (HashSet::new(), HashSet::new());
    }

    let mut reset_fields: HashSet<Box<str>> = HashSet::new();
    for m in class
        .methods
        .iter()
        .filter(|m| !m.is_static && !is_dispose_method_name(&m.name))
    {
        collect_nullable_this_writes_in_stmts(
            hir,
            store,
            &m.func.body,
            expr_types,
            &mut reset_fields,
        );
    }

    let ctor_init = ctor_written
        .into_iter()
        .filter(|f| !reset_fields.contains(f))
        .collect();
    let post_init = init_written
        .into_iter()
        .filter(|f| !reset_fields.contains(f))
        .collect();
    (ctor_init, post_init)
}

pub(crate) fn compute_ctor_param_truthy_non_null_fields(
    hir: &HirUnit,
    store: &TypeStore,
    class: &ClassData,
    expr_types: &[TypeId],
) -> Vec<(u8, Box<str>)> {
    let Some(ctor) = &class.constructor else {
        return Vec::new();
    };
    let mut param_map = Vec::new();
    for (idx, p) in ctor.params.iter().enumerate() {
        if idx < 8
            && let Some(b) = p.binding
        {
            param_map.push((b, idx as u8));
        }
    }
    if param_map.is_empty() {
        return Vec::new();
    }
    let mut result: Vec<(u8, Box<str>)> = Vec::new();
    for &sid in &ctor.body {
        if let Stmt::If {
            test,
            consequent,
            alternate: _,
        } = &hir.stmts[sid.0 as usize]
            && let Expr::Ident { ref_id } = hir.exprs[test.0 as usize]
            && let Some(b) = hir.references[ref_id.0 as usize].resolved
            && let Some(&(_, pidx)) = param_map.iter().find(|(pb, _)| *pb == b)
        {
            let mut state = InitWriteState::default();
            analyze_stmt(hir, store, *consequent, expr_types, &mut state);
            for field in state.definite {
                let entry = (pidx, field);
                if !result.contains(&entry) {
                    result.push(entry);
                }
            }
        }
    }
    if result.is_empty() {
        return result;
    }
    let mut reset_fields: HashSet<Box<str>> = HashSet::new();
    for m in class
        .methods
        .iter()
        .filter(|m| !m.is_static && !is_dispose_method_name(&m.name))
    {
        collect_nullable_this_writes_in_stmts(
            hir,
            store,
            &m.func.body,
            expr_types,
            &mut reset_fields,
        );
    }
    result.retain(|(_, f)| !reset_fields.contains(f));
    result
}

fn method_definite_non_null_this_writes(
    hir: &HirUnit,
    store: &TypeStore,
    method: &ClassMethod,
    expr_types: &[TypeId],
) -> HashSet<Box<str>> {
    let mut state = InitWriteState::default();
    analyze_stmts(hir, store, &method.func.body, expr_types, &mut state);
    state.definite
}

fn analyze_stmts(
    hir: &HirUnit,
    store: &TypeStore,
    stmts: &[StmtId],
    expr_types: &[TypeId],
    state: &mut InitWriteState,
) {
    for &sid in stmts {
        if state.terminated {
            break;
        }
        analyze_stmt(hir, store, sid, expr_types, state);
    }
}

fn is_reject_then_return_guard(
    hir: &HirUnit,
    consequent: StmtId,
    alternate: Option<StmtId>,
) -> bool {
    if alternate.is_some() {
        return false;
    }
    match &hir.stmts[consequent.0 as usize] {
        Stmt::Block(ss) if ss.len() >= 2 => {
            let last_is_ret = matches!(hir.stmts[ss[ss.len() - 1].0 as usize], Stmt::Return(_));
            let has_reject = ss[..ss.len() - 1].iter().any(|&sid| {
                matches!(&hir.stmts[sid.0 as usize], Stmt::Expr(eid) if is_reject_call(hir, *eid))
            });
            last_is_ret && has_reject
        }
        _ => false,
    }
}

fn is_reject_call(hir: &HirUnit, eid: ExprId) -> bool {
    if let Expr::Call { callee, .. } = &hir.exprs[eid.0 as usize]
        && let Expr::Ident { ref_id } = hir.exprs[callee.0 as usize]
    {
        return hir.references[ref_id.0 as usize].name.as_ref() == "reject";
    }
    false
}

fn analyze_stmt(
    hir: &HirUnit,
    store: &TypeStore,
    sid: StmtId,
    expr_types: &[TypeId],
    state: &mut InitWriteState,
) {
    match &hir.stmts[sid.0 as usize] {
        Stmt::Expr(eid) => {
            if is_reject_call(hir, *eid) {
                state.terminated = true;
                return;
            }
            analyze_expr(hir, store, *eid, expr_types, state);
        }
        Stmt::Return(Some(eid)) => {
            if let Expr::New { callee, args } = &hir.exprs[eid.0 as usize]
                && let Expr::Ident { ref_id } = hir.exprs[callee.0 as usize]
                && hir.references[ref_id.0 as usize].name.as_ref() == "Promise"
                && let Some(arg0) = args.first()
                && let Expr::Function(exec) = &hir.exprs[arg0.expr_id().0 as usize]
            {
                let mut inner = InitWriteState {
                    definite: state.definite.clone(),
                    terminated: false,
                };
                analyze_stmts(hir, store, &exec.body, expr_types, &mut inner);
                state.definite = inner.definite;
                state.terminated = true;
                return;
            }
            state.terminated = true;
        }
        Stmt::Return(None) | Stmt::Throw(_) => {
            state.terminated = true;
        }
        Stmt::Block(stmts) => {
            analyze_stmts(hir, store, stmts, expr_types, state);
        }
        Stmt::If {
            consequent,
            alternate,
            ..
        } => {
            if is_reject_then_return_guard(hir, *consequent, *alternate) {
                return;
            }
            let mut then_s = InitWriteState {
                definite: state.definite.clone(),
                terminated: false,
            };
            analyze_stmt(hir, store, *consequent, expr_types, &mut then_s);
            let mut else_s = InitWriteState {
                definite: state.definite.clone(),
                terminated: false,
            };
            if let Some(alt) = alternate {
                analyze_stmt(hir, store, *alt, expr_types, &mut else_s);
            }
            match (then_s.terminated, else_s.terminated) {
                (true, true) => {
                    state.terminated = true;
                }
                (true, false) => {
                    state.definite = else_s.definite;
                }
                (false, true) => {
                    state.definite = then_s.definite;
                }
                (false, false) => {
                    state.definite = then_s
                        .definite
                        .intersection(&else_s.definite)
                        .cloned()
                        .collect();
                }
            }
        }
        Stmt::Try { block, .. } => {
            analyze_stmts(hir, store, block, expr_types, state);
        }
        _ => {}
    }
}

fn analyze_expr(
    hir: &HirUnit,
    store: &TypeStore,
    eid: ExprId,
    expr_types: &[TypeId],
    state: &mut InitWriteState,
) {
    match &hir.exprs[eid.0 as usize] {
        Expr::Assign {
            target: AssignTarget::Member { object, prop },
            op: AssignOp::Assign,
            value,
        } if matches!(hir.exprs[object.0 as usize], Expr::This) => {
            if let Expr::New { callee, args } = &hir.exprs[value.0 as usize]
                && let Expr::Ident { ref_id } = hir.exprs[callee.0 as usize]
                && hir.references[ref_id.0 as usize].name.as_ref() == "Promise"
                && let Some(arg0) = args.first()
                && let Expr::Function(exec) = &hir.exprs[arg0.expr_id().0 as usize]
            {
                let mut inner = InitWriteState {
                    definite: state.definite.clone(),
                    terminated: false,
                };
                analyze_stmts(hir, store, &exec.body, expr_types, &mut inner);
                state.definite = inner.definite;
                return;
            }
            let vt = expr_types[value.0 as usize];
            let is_non_null = vt != TypeStore::UNKNOWN
                && !store.is_nullable(vt)
                && !matches!(store.get(vt), Ty::Null | Ty::Undefined);
            let is_literal_non_null = matches!(
                hir.exprs[value.0 as usize],
                Expr::New { .. }
                    | Expr::Object(_)
                    | Expr::Array(_)
                    | Expr::Str(_)
                    | Expr::Number(_)
                    | Expr::Bool(_)
                    | Expr::Function(_)
            );
            if is_non_null || is_literal_non_null {
                state.definite.insert(prop.clone());
            } else if matches!(store.get(vt), Ty::Null | Ty::Undefined) {
                state.definite.remove(prop);
            }
        }
        Expr::New { callee, args } => {
            if let Expr::Ident { ref_id } = hir.exprs[callee.0 as usize]
                && hir.references[ref_id.0 as usize].name.as_ref() == "Promise"
                && let Some(arg0) = args.first()
                && let Expr::Function(exec) = &hir.exprs[arg0.expr_id().0 as usize]
            {
                let mut inner = InitWriteState {
                    definite: state.definite.clone(),
                    terminated: false,
                };
                analyze_stmts(hir, store, &exec.body, expr_types, &mut inner);
                state.definite = inner.definite;
            }
        }
        Expr::Await(inner)
        | Expr::Yield {
            arg: Some(inner), ..
        } => {
            analyze_expr(hir, store, *inner, expr_types, state);
        }
        Expr::Sequence(exprs) => {
            for &e in exprs {
                analyze_expr(hir, store, e, expr_types, state);
            }
        }
        _ => {}
    }
}

fn collect_nullable_this_writes_in_stmts(
    hir: &HirUnit,
    store: &TypeStore,
    stmts: &[StmtId],
    expr_types: &[TypeId],
    out: &mut HashSet<Box<str>>,
) {
    for &sid in stmts {
        collect_nullable_this_writes_in_stmt(hir, store, sid, expr_types, out);
    }
}

fn collect_nullable_this_writes_in_stmt(
    hir: &HirUnit,
    store: &TypeStore,
    sid: StmtId,
    expr_types: &[TypeId],
    out: &mut HashSet<Box<str>>,
) {
    match &hir.stmts[sid.0 as usize] {
        Stmt::Expr(eid) => {
            if let Expr::Assign {
                target: AssignTarget::Member { object, prop },
                value,
                ..
            } = &hir.exprs[eid.0 as usize]
                && matches!(hir.exprs[object.0 as usize], Expr::This)
            {
                let is_lit_null =
                    matches!(hir.exprs[value.0 as usize], Expr::Null | Expr::Undefined);
                let vt = expr_types[value.0 as usize];
                if is_lit_null || (vt != TypeStore::UNKNOWN && store.is_nullable(vt)) {
                    out.insert(prop.clone());
                }
            }
        }
        Stmt::Block(stmts) => {
            collect_nullable_this_writes_in_stmts(hir, store, stmts, expr_types, out);
        }
        Stmt::If {
            consequent,
            alternate,
            ..
        } => {
            collect_nullable_this_writes_in_stmt(hir, store, *consequent, expr_types, out);
            if let Some(a) = alternate {
                collect_nullable_this_writes_in_stmt(hir, store, *a, expr_types, out);
            }
        }
        Stmt::While { body, .. }
        | Stmt::DoWhile { body, .. }
        | Stmt::For { body, .. }
        | Stmt::ForIn { body, .. }
        | Stmt::ForOf { body, .. }
        | Stmt::Labeled { body, .. } => {
            collect_nullable_this_writes_in_stmt(hir, store, *body, expr_types, out);
        }
        Stmt::Switch { cases, .. } => {
            for c in cases {
                collect_nullable_this_writes_in_stmts(hir, store, &c.stmts, expr_types, out);
            }
        }
        Stmt::Try {
            block,
            catch_body,
            finally_body,
            ..
        } => {
            collect_nullable_this_writes_in_stmts(hir, store, block, expr_types, out);
            if let Some(cb) = catch_body {
                collect_nullable_this_writes_in_stmts(hir, store, cb, expr_types, out);
            }
            if let Some(fb) = finally_body {
                collect_nullable_this_writes_in_stmts(hir, store, fb, expr_types, out);
            }
        }
        _ => {}
    }
}
