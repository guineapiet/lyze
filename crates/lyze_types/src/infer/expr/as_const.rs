use lyze_hir::{ArrayItem, Expr, ExprId, ObjectProp};

use crate::infer::{FlowEnv, InferCtx};
use crate::ty::{PropTy, PropVisibility, Ty, TypeId, TypeStore};

impl<'a> InferCtx<'a> {
    pub(super) fn infer_as_const(&mut self, expr_id: ExprId, env: &mut FlowEnv) -> TypeId {
        match self.hir.exprs[expr_id.0 as usize].clone() {
            Expr::Object(props) => {
                let mut out_props = Vec::with_capacity(props.len());
                for p in props {
                    match p {
                        ObjectProp::Prop { key, value } => {
                            let val_ty = self.infer_as_const(value, env);
                            out_props.push(PropTy {
                                name: key,
                                ty: val_ty,
                                optional: false,
                                readonly: true,
                                visibility: PropVisibility::Public,
                            });
                        }
                        ObjectProp::Computed { key, value } => {
                            let _ = self.infer_expr(key, env, None);
                            let _ = self.infer_as_const(value, env);
                        }
                        ObjectProp::Spread(spread_expr) => {
                            let spread_ty = self.infer_as_const(spread_expr, env);
                            if let Ty::Object(obj) = self.store.get(spread_ty).clone() {
                                for sp in obj.properties {
                                    out_props.push(PropTy {
                                        readonly: true,
                                        ..sp
                                    });
                                }
                            }
                        }
                    }
                }
                let ty = self.store.object_full(out_props, None, None);
                self.record_expr(expr_id, ty)
            }
            Expr::Array(items) => {
                let mut elems = Vec::with_capacity(items.len());
                for item in items {
                    match item {
                        ArrayItem::Expr(e) => elems.push(self.infer_as_const(e, env)),
                        ArrayItem::Spread(e) => {
                            let st = self.infer_as_const(e, env);
                            match self.store.get(st).clone() {
                                Ty::Tuple(ts) => elems.extend(ts),
                                Ty::Array(elem) => elems.push(elem),
                                _ => elems.push(TypeStore::UNKNOWN),
                            }
                        }
                    }
                }
                let ty = self.store.intern(Ty::Tuple(elems));
                self.record_expr(expr_id, ty)
            }
            _ => {
                let ty = self.infer_expr_inner(expr_id, env, None);
                self.record_expr(expr_id, ty)
            }
        }
    }
}
