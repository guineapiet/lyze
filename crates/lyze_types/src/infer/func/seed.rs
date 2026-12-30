use lyze_hir::FunctionData;

use crate::ty::{TypeId, TypeStore};

use super::super::InferCtx;

impl<'a> InferCtx<'a> {
    pub(super) fn fn_calls_self(&self, func: &FunctionData, fn_b: lyze_hir::BindingId) -> bool {
        let d = super::super::lifecycle::deps::collect_fn_deps(self.hir, func);
        d.calls.contains(&fn_b)
    }

    pub(super) fn syntactic_recursive_return_ty(
        &mut self,
        stmts: &[lyze_hir::StmtId],
    ) -> Option<TypeId> {
        let mut shapes = Vec::new();
        self.collect_syntactic_return_shapes(stmts, &mut shapes);
        if shapes.is_empty() {
            None
        } else {
            Some(self.store.union(shapes))
        }
    }

    fn collect_syntactic_return_shapes(
        &mut self,
        stmts: &[lyze_hir::StmtId],
        out: &mut Vec<TypeId>,
    ) {
        for &sid in stmts {
            match self.hir.stmts[sid.0 as usize].clone() {
                lyze_hir::Stmt::Return(Some(eid)) => {
                    if let lyze_hir::Expr::Object(props) = self.hir.exprs[eid.0 as usize].clone() {
                        let mut out_props = Vec::new();
                        for p in props {
                            if let lyze_hir::ObjectProp::Prop { key, value } = p {
                                let pty = self.syntactic_expr_seed(value);
                                out_props.push(crate::ty::PropTy {
                                    name: key,
                                    ty: pty,
                                    optional: false,
                                    readonly: false,
                                    visibility: crate::ty::PropVisibility::Public,
                                });
                            }
                        }
                        if !out_props.is_empty() {
                            let shape = if self.options.strict {
                                self.store.object_full(out_props, None, None)
                            } else {
                                self.store.open_object(out_props, None, None)
                            };
                            out.push(shape);
                        }
                    }
                }
                lyze_hir::Stmt::Block(inner) => self.collect_syntactic_return_shapes(&inner, out),
                lyze_hir::Stmt::If {
                    consequent,
                    alternate,
                    ..
                } => {
                    self.collect_syntactic_return_shapes(&[consequent], out);
                    if let Some(alt) = alternate {
                        self.collect_syntactic_return_shapes(&[alt], out);
                    }
                }
                lyze_hir::Stmt::While { body, .. }
                | lyze_hir::Stmt::DoWhile { body, .. }
                | lyze_hir::Stmt::For { body, .. }
                | lyze_hir::Stmt::ForIn { body, .. }
                | lyze_hir::Stmt::ForOf { body, .. }
                | lyze_hir::Stmt::Labeled { body, .. } => {
                    self.collect_syntactic_return_shapes(&[body], out);
                }
                lyze_hir::Stmt::Switch { cases, .. } => {
                    for c in cases {
                        self.collect_syntactic_return_shapes(&c.stmts, out);
                    }
                }
                lyze_hir::Stmt::Try {
                    block,
                    catch_body,
                    finally_body,
                    ..
                } => {
                    self.collect_syntactic_return_shapes(&block, out);
                    if let Some(cb) = catch_body {
                        self.collect_syntactic_return_shapes(&cb, out);
                    }
                    if let Some(fb) = finally_body {
                        self.collect_syntactic_return_shapes(&fb, out);
                    }
                }
                _ => {}
            }
        }
    }

    fn syntactic_expr_seed(&mut self, eid: lyze_hir::ExprId) -> TypeId {
        match &self.hir.exprs[eid.0 as usize] {
            lyze_hir::Expr::Number(_) => TypeStore::NUMBER,
            lyze_hir::Expr::Str(_) | lyze_hir::Expr::Template { .. } => TypeStore::STRING,
            lyze_hir::Expr::Bool(_) => TypeStore::BOOLEAN,
            lyze_hir::Expr::Null => TypeStore::NULL,
            lyze_hir::Expr::Undefined => TypeStore::UNDEFINED,
            lyze_hir::Expr::Array(_) => self.store.array(TypeStore::DYNAMIC_UNRESOLVED),
            lyze_hir::Expr::Member { prop, .. } if prop.as_ref() == "length" => TypeStore::NUMBER,
            lyze_hir::Expr::Call { callee, .. } => match &self.hir.exprs[callee.0 as usize] {
                lyze_hir::Expr::Member { object, .. } => match &self.hir.exprs[object.0 as usize] {
                    lyze_hir::Expr::Ident { ref_id }
                        if self.hir.references[ref_id.0 as usize].name.as_ref() == "Math" =>
                    {
                        TypeStore::NUMBER
                    }
                    _ => TypeStore::DYNAMIC_UNRESOLVED,
                },
                _ => TypeStore::DYNAMIC_UNRESOLVED,
            },
            lyze_hir::Expr::Unary {
                op: lyze_hir::UnaryOp::Not,
                ..
            } => TypeStore::BOOLEAN,
            lyze_hir::Expr::Unary {
                op: lyze_hir::UnaryOp::Neg | lyze_hir::UnaryOp::Plus | lyze_hir::UnaryOp::BitNot,
                ..
            } => TypeStore::NUMBER,
            lyze_hir::Expr::Binary {
                op:
                    lyze_hir::BinaryOp::Sub
                    | lyze_hir::BinaryOp::Mul
                    | lyze_hir::BinaryOp::Div
                    | lyze_hir::BinaryOp::Mod
                    | lyze_hir::BinaryOp::Pow
                    | lyze_hir::BinaryOp::BitAnd
                    | lyze_hir::BinaryOp::BitOr
                    | lyze_hir::BinaryOp::BitXor
                    | lyze_hir::BinaryOp::Shl
                    | lyze_hir::BinaryOp::Shr
                    | lyze_hir::BinaryOp::Ushr,
                ..
            } => TypeStore::NUMBER,
            lyze_hir::Expr::Binary {
                op: lyze_hir::BinaryOp::Add,
                left,
                right,
            } => {
                let is_num = |e: lyze_hir::ExprId| {
                    matches!(self.hir.exprs[e.0 as usize], lyze_hir::Expr::Number(_))
                };
                if is_num(*left) || is_num(*right) {
                    TypeStore::NUMBER
                } else {
                    TypeStore::DYNAMIC_UNRESOLVED
                }
            }
            lyze_hir::Expr::Binary {
                op:
                    lyze_hir::BinaryOp::Eq
                    | lyze_hir::BinaryOp::Neq
                    | lyze_hir::BinaryOp::StrictEq
                    | lyze_hir::BinaryOp::StrictNeq
                    | lyze_hir::BinaryOp::Lt
                    | lyze_hir::BinaryOp::Lte
                    | lyze_hir::BinaryOp::Gt
                    | lyze_hir::BinaryOp::Gte
                    | lyze_hir::BinaryOp::In
                    | lyze_hir::BinaryOp::Instanceof,
                ..
            } => TypeStore::BOOLEAN,
            _ => TypeStore::DYNAMIC_UNRESOLVED,
        }
    }
}
