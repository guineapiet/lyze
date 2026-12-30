use lyze_hir::{Expr, ExprId};

use crate::heap::HeapFact;
use crate::ty::{FnSig, ParamTy, Ty, TypeId, TypeStore};

use crate::infer::{FlowEnv, InferCtx, TypeDiagCode};

impl<'a> InferCtx<'a> {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn infer_array_hof(
        &mut self,
        expr_id: ExprId,
        receiver: ExprId,
        arr_ty: TypeId,
        elem_ty: TypeId,
        prop: &str,
        cb_expr: ExprId,
        args: &[ExprId],
        env: &mut FlowEnv,
        contextual: Option<TypeId>,
    ) -> TypeId {
        if prop == "reduce" {
            self.check_reduce_no_init(expr_id, receiver, args, env);
            let init_ty = args
                .get(1)
                .map(|&e| {
                    let t = self.infer_expr(e, env, None);
                    self.store.widen_union_literals(t)
                })
                .unwrap_or(elem_ty);
            let ctx_sig = FnSig::simple(
                vec![
                    ParamTy {
                        name: "acc".into(),
                        ty: init_ty,
                        optional: false,
                    },
                    ParamTy {
                        name: "value".into(),
                        ty: elem_ty,
                        optional: false,
                    },
                    ParamTy {
                        name: "index".into(),
                        ty: TypeStore::NUMBER,
                        optional: true,
                    },
                    ParamTy {
                        name: "array".into(),
                        ty: arr_ty,
                        optional: true,
                    },
                ],
                None,
                TypeStore::ANY,
            );
            let cb_ty = if let Expr::Function(func) = self.hir.exprs[cb_expr.0 as usize].clone() {
                let ty = self.infer_sync_callback(&func, env, Some(&ctx_sig));
                self.record_expr(cb_expr, ty)
            } else {
                let ctx_cb = self.store.function(ctx_sig);
                self.infer_expr(cb_expr, env, Some(ctx_cb))
            };
            if let Ty::Callable(c) = self.store.get(cb_ty)
                && let Some(sig) = c.call_sigs.first()
                && sig.this_ty.is_some()
            {
                self.emit(
                    TypeDiagCode::UnboundMethod,
                    cb_expr,
                    "Passing method requiring `this` to `reduce` drops `this`".to_string(),
                    Some("Bind with `.bind(obj)` or wrap in an arrow function".to_string()),
                );
            }
            return match self.store.get(cb_ty) {
                Ty::Callable(c) => c.call_sigs.first().map(|s| s.ret).unwrap_or(init_ty),
                _ => init_ty,
            };
        }

        let ctx_ret = if prop == "map"
            && let Some(ctx_ty) = contextual
            && let Ty::Array(ctx_elem) = self.store.get(ctx_ty)
        {
            *ctx_elem
        } else {
            TypeStore::ANY
        };
        let ctx_sig = if matches!(prop, "sort" | "toSorted") {
            FnSig::simple(
                vec![
                    ParamTy {
                        name: "a".into(),
                        ty: elem_ty,
                        optional: false,
                    },
                    ParamTy {
                        name: "b".into(),
                        ty: elem_ty,
                        optional: false,
                    },
                ],
                None,
                TypeStore::NUMBER,
            )
        } else {
            FnSig::simple(
                vec![
                    ParamTy {
                        name: "value".into(),
                        ty: elem_ty,
                        optional: false,
                    },
                    ParamTy {
                        name: "index".into(),
                        ty: TypeStore::NUMBER,
                        optional: true,
                    },
                    ParamTy {
                        name: "array".into(),
                        ty: arr_ty,
                        optional: true,
                    },
                ],
                None,
                ctx_ret,
            )
        };
        let cb_ty = if let Expr::Function(func) = self.hir.exprs[cb_expr.0 as usize].clone() {
            let ty = self.infer_sync_callback(&func, env, Some(&ctx_sig));
            self.record_expr(cb_expr, ty)
        } else {
            let ctx_cb = self.store.function(ctx_sig);
            self.infer_expr(cb_expr, env, Some(ctx_cb))
        };
        if args.len() < 2
            && let Ty::Callable(c) = self.store.get(cb_ty)
            && let Some(sig) = c.call_sigs.first()
            && sig.this_ty.is_some()
        {
            self.emit(
                TypeDiagCode::UnboundMethod,
                cb_expr,
                format!(
                    "Passing method requiring `this` to `.{prop}()` without `thisArg` drops `this`"
                ),
                Some(
                    "Pass `thisArg`, bind with `.bind(obj)`, or wrap in an arrow function"
                        .to_string(),
                ),
            );
        }
        let cb_ret = match self.store.get(cb_ty) {
            Ty::Callable(c) => c
                .call_sigs
                .first()
                .map(|s| s.ret)
                .unwrap_or_else(|| self.placeholder_ty()),
            _ => self.placeholder_ty(),
        };
        match prop {
            "map" => {
                if let Some(alloc) = self.expr_alloc_id(receiver, env)
                    && let Some(HeapFact::Array(af)) = env.heap.get(alloc)
                {
                    self.pending_expr_fact = Some((expr_id, HeapFact::Array(af.mapped())));
                }
                self.store.array(cb_ret)
            }
            "flatMap" => match self.store.get(cb_ret).clone() {
                Ty::Array(inner) => self.store.array(inner),
                _ => self.store.array(cb_ret),
            },
            "filter" => {
                if let Some(alloc) = self.expr_alloc_id(receiver, env)
                    && let Some(HeapFact::Array(af)) = env.heap.get(alloc)
                {
                    self.pending_expr_fact = Some((expr_id, HeapFact::Array(af.filtered())));
                }
                self.store.array(elem_ty)
            }
            "forEach" => TypeStore::VOID,
            "find" | "findLast" => self.store.union([elem_ty, TypeStore::UNDEFINED]),
            "some" | "every" => TypeStore::BOOLEAN,
            "sort" | "toSorted" => arr_ty,
            _ => TypeStore::UNKNOWN,
        }
    }
}
