use lyze_hir::{Expr, ExprId, Pattern, Stmt, StmtId};

use super::SummaryCompiler;

impl<'a> SummaryCompiler<'a> {
    pub(super) fn havoc_written_in_stmt(&mut self, sid: StmtId) {
        let stmt = self.hir.stmts[sid.0 as usize].clone();
        match stmt {
            Stmt::Block(ss) => {
                for s in ss {
                    self.havoc_written_in_stmt(s);
                }
            }
            Stmt::Expr(e) | Stmt::Throw(e) => self.havoc_written_in_expr(e),
            Stmt::Return(Some(e)) => self.havoc_written_in_expr(e),
            Stmt::VarDecl { declarators, .. } => {
                for d in declarators {
                    if let Pattern::Ident(b) = d.pattern {
                        self.local_syms.remove(&b);
                    }
                    if let Some(init) = d.init {
                        self.havoc_written_in_expr(init);
                    }
                }
            }
            Stmt::If {
                test,
                consequent,
                alternate,
            } => {
                self.havoc_written_in_expr(test);
                self.havoc_written_in_stmt(consequent);
                if let Some(a) = alternate {
                    self.havoc_written_in_stmt(a);
                }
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
                self.havoc_written_in_stmt(body);
            }
            Stmt::ForIn { right, body, .. } | Stmt::ForOf { right, body, .. } => {
                self.havoc_written_in_expr(right);
                self.havoc_written_in_stmt(body);
            }
            Stmt::Labeled { body, .. } => self.havoc_written_in_stmt(body),
            Stmt::While { test, body } | Stmt::DoWhile { test, body } => {
                self.havoc_written_in_expr(test);
                self.havoc_written_in_stmt(body);
            }
            Stmt::Switch {
                discriminant,
                cases,
            } => {
                self.havoc_written_in_expr(discriminant);
                for c in cases {
                    if let Some(t) = c.test {
                        self.havoc_written_in_expr(t);
                    }
                    for s in c.stmts {
                        self.havoc_written_in_stmt(s);
                    }
                }
            }
            Stmt::Try {
                block,
                catch_body,
                finally_body,
                ..
            } => {
                for s in block {
                    self.havoc_written_in_stmt(s);
                }
                if let Some(cb) = catch_body {
                    for s in cb {
                        self.havoc_written_in_stmt(s);
                    }
                }
                if let Some(fb) = finally_body {
                    for s in fb {
                        self.havoc_written_in_stmt(s);
                    }
                }
            }
            _ => {}
        }
    }

    pub(super) fn havoc_written_in_expr(&mut self, eid: ExprId) {
        match self.hir.exprs[eid.0 as usize].clone() {
            Expr::Assign { target, value, .. } => {
                match target {
                    lyze_hir::AssignTarget::Binding {
                        binding: Some(b), ..
                    } => {
                        self.local_syms.remove(&b);
                    }
                    lyze_hir::AssignTarget::Binding { binding: None, .. }
                    | lyze_hir::AssignTarget::Other => {}
                    lyze_hir::AssignTarget::Member { object, .. } => {
                        self.havoc_written_in_expr(object);
                    }
                    lyze_hir::AssignTarget::Index { object, index } => {
                        self.havoc_written_in_expr(object);
                        self.havoc_written_in_expr(index);
                    }
                    lyze_hir::AssignTarget::Pattern { bindings } => {
                        for b in bindings {
                            self.local_syms.remove(&b);
                        }
                    }
                }
                self.havoc_written_in_expr(value);
            }
            Expr::Unary { arg, .. }
            | Expr::Await(arg)
            | Expr::Yield { arg: Some(arg), .. }
            | Expr::Member { object: arg, .. } => {
                self.havoc_written_in_expr(arg);
            }
            Expr::Binary { left, right, .. }
            | Expr::Logical { left, right, .. }
            | Expr::Index {
                object: left,
                index: right,
                ..
            } => {
                self.havoc_written_in_expr(left);
                self.havoc_written_in_expr(right);
            }
            Expr::Conditional {
                test,
                consequent,
                alternate,
            } => {
                self.havoc_written_in_expr(test);
                self.havoc_written_in_expr(consequent);
                self.havoc_written_in_expr(alternate);
            }
            Expr::Call { callee, args, .. } | Expr::New { callee, args } => {
                self.havoc_written_in_expr(callee);
                for a in args {
                    self.havoc_written_in_expr(a.expr_id());
                }
            }
            Expr::Sequence(es) | Expr::Template { exprs: es, .. } => {
                for e in es {
                    self.havoc_written_in_expr(e);
                }
            }
            Expr::Array(items) => {
                for it in items {
                    match it {
                        lyze_hir::ArrayItem::Expr(e) | lyze_hir::ArrayItem::Spread(e) => {
                            self.havoc_written_in_expr(e);
                        }
                    }
                }
            }
            Expr::Object(props) => {
                for p in props {
                    match p {
                        lyze_hir::ObjectProp::Prop { value, .. }
                        | lyze_hir::ObjectProp::Spread(value) => {
                            self.havoc_written_in_expr(value);
                        }
                        lyze_hir::ObjectProp::Computed { key, value } => {
                            self.havoc_written_in_expr(key);
                            self.havoc_written_in_expr(value);
                        }
                    }
                }
            }
            _ => {}
        }
    }
}
