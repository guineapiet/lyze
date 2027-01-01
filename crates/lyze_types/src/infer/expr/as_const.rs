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

    pub(super) fn try_infer_heterogeneous_tuple_table(
        &mut self,
        items: &[ArrayItem],
        env: &mut FlowEnv,
    ) -> Option<TypeId> {
        let mut row_exprs: Vec<(ExprId, Vec<ExprId>)> = Vec::with_capacity(items.len());
        let mut arity: Option<usize> = None;
        for item in items {
            let ArrayItem::Expr(row_eid) = *item else {
                return None;
            };
            let Expr::Array(row_items) = &self.hir.exprs[row_eid.0 as usize] else {
                return None;
            };
            let k = row_items.len();
            if !(2..=5).contains(&k) {
                return None;
            }
            if let Some(prev_k) = arity {
                if prev_k != k {
                    return None;
                }
            } else {
                arity = Some(k);
            }
            let mut row_eids = Vec::with_capacity(k);
            for ri in row_items {
                let ArrayItem::Expr(re) = *ri else {
                    return None;
                };
                if matches!(
                    &self.hir.exprs[re.0 as usize],
                    Expr::New { .. } | Expr::Call { .. }
                ) {
                    return None;
                }
                row_eids.push(re);
            }
            row_exprs.push((row_eid, row_eids));
        }
        let k = arity?;
        let mut col_sets: Vec<Vec<TypeId>> = vec![Vec::new(); k];
        let mut inferred_rows: Vec<(ExprId, Vec<TypeId>)> = Vec::with_capacity(row_exprs.len());
        for (row_eid, row_eids) in row_exprs {
            let mut row_tys = Vec::with_capacity(k);
            for (ci, re) in row_eids.into_iter().enumerate() {
                let raw = self.infer_expr(re, env, None);
                let widened = self.store.widen_union_literals(raw);
                row_tys.push(widened);
                col_sets[ci].push(widened);
            }
            inferred_rows.push((row_eid, row_tys));
        }
        let col_tys: Vec<TypeId> = col_sets
            .into_iter()
            .map(|cs| self.store.union(cs))
            .collect();
        let is_heterogeneous = !col_tys.windows(2).all(|w| w[0] == w[1])
            || col_tys
                .iter()
                .any(|&ct| matches!(self.store.get(ct), Ty::Callable(_)));
        if is_heterogeneous {
            for (row_eid, row_tys) in inferred_rows {
                let row_tuple = self.store.intern(Ty::Tuple(row_tys));
                self.record_expr(row_eid, row_tuple);
            }
            let tuple_ty = self.store.intern(Ty::Tuple(col_tys));
            Some(self.store.array(tuple_ty))
        } else {
            let col_elem = self.store.union(col_tys);
            let row_arr_ty = self.store.array(col_elem);
            for (row_eid, row_tys) in inferred_rows {
                let elem = self.store.union(row_tys);
                let arr_ty = self.store.array(elem);
                self.record_expr(row_eid, arr_ty);
            }
            Some(self.store.array(row_arr_ty))
        }
    }
}
