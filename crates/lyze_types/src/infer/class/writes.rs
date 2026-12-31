use lyze_hir::{AssignTarget, ClassData, Expr, ExprId, HirUnit, Stmt, StmtId};
use rustc_hash::{FxHashMap, FxHashSet};

pub(super) type MethodThisWrites = FxHashMap<Box<str>, Option<FxHashSet<Box<str>>>>;

struct MethodScan {
    writes: FxHashSet<Box<str>>,
    this_calls: FxHashSet<Box<str>>,
    unknown_this_escape: bool,
}

pub(super) fn compute_class_method_this_writes(
    hir: &HirUnit,
    class: &ClassData,
) -> MethodThisWrites {
    let method_names: FxHashSet<Box<str>> = class
        .methods
        .iter()
        .filter(|m| !m.is_static)
        .map(|m| m.name.clone())
        .collect();
    let mut scans: FxHashMap<Box<str>, MethodScan> = FxHashMap::default();
    for m in class.methods.iter().filter(|m| !m.is_static) {
        let mut scan = MethodScan {
            writes: FxHashSet::default(),
            this_calls: FxHashSet::default(),
            unknown_this_escape: false,
        };
        if let Some(expr_body) = m.func.expr_body {
            scan_expr(hir, expr_body, &method_names, &mut scan);
        }
        for &sid in &m.func.body {
            scan_stmt(hir, sid, &method_names, &mut scan);
        }
        scans
            .entry(m.name.clone())
            .and_modify(|existing| {
                existing.writes.extend(scan.writes.iter().cloned());
                existing.this_calls.extend(scan.this_calls.iter().cloned());
                existing.unknown_this_escape |= scan.unknown_this_escape;
            })
            .or_insert(scan);
    }

    let names: Vec<Box<str>> = scans.keys().cloned().collect();
    let mut out: MethodThisWrites = FxHashMap::default();
    for name in &names {
        let s = &scans[name];
        if s.unknown_this_escape {
            out.insert(name.clone(), None);
        } else {
            out.insert(name.clone(), Some(s.writes.clone()));
        }
    }

    let max_iters = names.len() + 1;
    for _ in 0..max_iters {
        let mut changed = false;
        for name in &names {
            let calls = scans[name].this_calls.clone();
            let mut cur = out[name].clone();
            for callee in calls {
                match out.get(&callee) {
                    Some(Some(callee_writes)) => {
                        if let Some(ref mut set) = cur {
                            for f in callee_writes {
                                if set.insert(f.clone()) {
                                    changed = true;
                                }
                            }
                        }
                    }
                    Some(None) | None => {
                        if cur.is_some() {
                            cur = None;
                            changed = true;
                        }
                    }
                }
            }
            out.insert(name.clone(), cur);
        }
        if !changed {
            break;
        }
    }
    out
}

fn is_this(hir: &HirUnit, eid: ExprId) -> bool {
    matches!(hir.exprs[eid.0 as usize], Expr::This)
}

fn scan_stmt(
    hir: &HirUnit,
    sid: StmtId,
    method_names: &FxHashSet<Box<str>>,
    scan: &mut MethodScan,
) {
    match &hir.stmts[sid.0 as usize] {
        Stmt::Expr(e) | Stmt::Throw(e) => scan_expr(hir, *e, method_names, scan),
        Stmt::Return(Some(e)) => scan_expr(hir, *e, method_names, scan),
        Stmt::VarDecl { declarators, .. } => {
            for d in declarators {
                if let Some(init) = d.init {
                    scan_expr(hir, init, method_names, scan);
                }
            }
        }
        Stmt::Block(stmts) => {
            for &s in stmts {
                scan_stmt(hir, s, method_names, scan);
            }
        }
        Stmt::If {
            test,
            consequent,
            alternate,
        } => {
            scan_expr(hir, *test, method_names, scan);
            scan_stmt(hir, *consequent, method_names, scan);
            if let Some(alt) = alternate {
                scan_stmt(hir, *alt, method_names, scan);
            }
        }
        Stmt::While { test, body } | Stmt::DoWhile { body, test } => {
            scan_expr(hir, *test, method_names, scan);
            scan_stmt(hir, *body, method_names, scan);
        }
        Stmt::For {
            init,
            test,
            update,
            body,
        } => {
            if let Some(i) = init {
                scan_stmt(hir, *i, method_names, scan);
            }
            if let Some(t) = test {
                scan_expr(hir, *t, method_names, scan);
            }
            if let Some(u) = update {
                scan_expr(hir, *u, method_names, scan);
            }
            scan_stmt(hir, *body, method_names, scan);
        }
        Stmt::ForOf { right, body, .. } | Stmt::ForIn { right, body, .. } => {
            scan_expr(hir, *right, method_names, scan);
            scan_stmt(hir, *body, method_names, scan);
        }
        Stmt::Switch {
            discriminant,
            cases,
        } => {
            scan_expr(hir, *discriminant, method_names, scan);
            for c in cases {
                if let Some(t) = c.test {
                    scan_expr(hir, t, method_names, scan);
                }
                for &s in &c.stmts {
                    scan_stmt(hir, s, method_names, scan);
                }
            }
        }
        Stmt::Try {
            block,
            catch_body,
            finally_body,
            ..
        } => {
            for &s in block {
                scan_stmt(hir, s, method_names, scan);
            }
            if let Some(cb) = catch_body {
                for &s in cb {
                    scan_stmt(hir, s, method_names, scan);
                }
            }
            if let Some(fb) = finally_body {
                for &s in fb {
                    scan_stmt(hir, s, method_names, scan);
                }
            }
        }
        Stmt::Labeled { body, .. } => scan_stmt(hir, *body, method_names, scan),
        _ => {}
    }
}

fn scan_expr(
    hir: &HirUnit,
    eid: ExprId,
    method_names: &FxHashSet<Box<str>>,
    scan: &mut MethodScan,
) {
    match &hir.exprs[eid.0 as usize] {
        Expr::Assign { target, value, .. } => {
            match target {
                AssignTarget::Member { object, prop } if is_this(hir, *object) => {
                    scan.writes.insert(prop.clone());
                }
                AssignTarget::Member { object, .. } => {
                    scan_expr(hir, *object, method_names, scan);
                }
                _ => {}
            }
            scan_expr(hir, *value, method_names, scan);
        }
        Expr::Update {
            member: Some((object, prop)),
            ..
        } => {
            if is_this(hir, *object) {
                scan.writes.insert(prop.clone());
            } else {
                scan_expr(hir, *object, method_names, scan);
            }
        }
        Expr::Call { callee, args, .. } => {
            if let Expr::Member { object, prop, .. } = &hir.exprs[callee.0 as usize]
                && is_this(hir, *object)
            {
                if method_names.contains(prop) {
                    scan.this_calls.insert(prop.clone());
                } else {
                    scan.unknown_this_escape = true;
                }
            } else {
                scan_expr(hir, *callee, method_names, scan);
            }
            for a in args {
                let ae = a.expr_id();
                if is_this(hir, ae) {
                    scan.unknown_this_escape = true;
                }
                scan_expr(hir, ae, method_names, scan);
            }
        }
        Expr::New { callee, args } => {
            scan_expr(hir, *callee, method_names, scan);
            for a in args {
                let ae = a.expr_id();
                if is_this(hir, ae) {
                    scan.unknown_this_escape = true;
                }
                scan_expr(hir, ae, method_names, scan);
            }
        }
        Expr::Member { object, .. } | Expr::Await(object) | Expr::Unary { arg: object, .. } => {
            scan_expr(hir, *object, method_names, scan);
        }
        Expr::Index { object, index, .. } => {
            scan_expr(hir, *object, method_names, scan);
            scan_expr(hir, *index, method_names, scan);
        }
        Expr::Binary { left, right, .. } | Expr::Logical { left, right, .. } => {
            scan_expr(hir, *left, method_names, scan);
            scan_expr(hir, *right, method_names, scan);
        }
        Expr::Conditional {
            test,
            consequent,
            alternate,
        } => {
            scan_expr(hir, *test, method_names, scan);
            scan_expr(hir, *consequent, method_names, scan);
            scan_expr(hir, *alternate, method_names, scan);
        }
        Expr::Template { exprs, .. } | Expr::Sequence(exprs) => {
            for &e in exprs {
                scan_expr(hir, e, method_names, scan);
            }
        }
        Expr::Array(items) => {
            for item in items {
                match item {
                    lyze_hir::ArrayItem::Expr(e) | lyze_hir::ArrayItem::Spread(e) => {
                        scan_expr(hir, *e, method_names, scan);
                    }
                }
            }
        }
        Expr::Object(props) => {
            for p in props {
                match p {
                    lyze_hir::ObjectProp::Prop { value, .. }
                    | lyze_hir::ObjectProp::Spread(value) => {
                        scan_expr(hir, *value, method_names, scan);
                    }
                    lyze_hir::ObjectProp::Computed { key, value } => {
                        scan_expr(hir, *key, method_names, scan);
                        scan_expr(hir, *value, method_names, scan);
                    }
                }
            }
        }
        Expr::Yield { arg: Some(e), .. } => scan_expr(hir, *e, method_names, scan),
        Expr::Function(f) => {
            if let Some(e) = f.expr_body {
                scan_expr(hir, e, method_names, scan);
            }
            for &s in &f.body {
                scan_stmt(hir, s, method_names, scan);
            }
        }
        _ => {}
    }
}
