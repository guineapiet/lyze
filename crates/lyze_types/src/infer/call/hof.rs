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
            if let Expr::Ident { ref_id } = self.hir.exprs[cb_expr.0 as usize]
                && let Some(b) = self.hir.references[ref_id.0 as usize].resolved
                && self.can_eagerly_infer_frame_fn(b)
            {
                self.infer_frame_fn_decl(b, env, false);
            }
            let ctx_cb = self.store.function(ctx_sig.clone());
            let ty = self.infer_expr(cb_expr, env, Some(ctx_cb));
            self.check_hof_callback_params(cb_expr, ty, &ctx_sig);
            ty
        };
        if matches!(
            prop,
            "map" | "filter" | "forEach" | "some" | "every" | "find" | "findLast" | "flatMap"
        ) && self.is_unconditional_entry_flow()
            && let Ty::Callable(c) = self.store.get(cb_ty).clone()
            && let Some(sig) = c.call_sigs.first()
            && let Some(p0) = sig.params.first()
            && self.is_valid_demanded_param_ty(p0.ty)
        {
            let elem_d = self.normalize_demanded_param_ty(p0.ty, p0.optional);
            let arr_d = self.store.array(elem_d);
            self.record_chain_demand(receiver, arr_d, false, env);
        }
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
                let is_boolean_filter = match &self.hir.exprs[cb_expr.0 as usize] {
                    Expr::Ident { ref_id } => {
                        let r = &self.hir.references[ref_id.0 as usize];
                        r.resolved.is_none() && r.name.as_ref() == "Boolean"
                    }
                    Expr::Function(f) => {
                        let param_b = f.params.first().and_then(|p| p.binding);
                        let ret_expr = f.expr_body.or_else(|| match f.body.as_slice() {
                            [sid] => match self.hir.stmts[sid.0 as usize] {
                                lyze_hir::Stmt::Return(Some(e)) => Some(e),
                                _ => None,
                            },
                            _ => None,
                        });
                        param_b.zip(ret_expr).is_some_and(|(pb, re)| {
                            match &self.hir.exprs[re.0 as usize] {
                                Expr::Call { callee, args, .. } if args.len() == 1 => {
                                    matches!(
                                        &self.hir.exprs[callee.0 as usize],
                                        Expr::Ident { ref_id }
                                            if self.hir.references[ref_id.0 as usize].resolved.is_none()
                                                && self.hir.references[ref_id.0 as usize].name.as_ref() == "Boolean"
                                    ) && matches!(
                                        &self.hir.exprs[args[0].expr_id().0 as usize],
                                        Expr::Ident { ref_id }
                                            if self.hir.references[ref_id.0 as usize].resolved == Some(pb)
                                    )
                                }
                                Expr::Unary {
                                    op: lyze_hir::UnaryOp::Not,
                                    arg,
                                } => matches!(
                                    &self.hir.exprs[arg.0 as usize],
                                    Expr::Unary {
                                        op: lyze_hir::UnaryOp::Not,
                                        arg: inner,
                                    } if matches!(
                                        &self.hir.exprs[inner.0 as usize],
                                        Expr::Ident { ref_id }
                                            if self.hir.references[ref_id.0 as usize].resolved == Some(pb)
                                    )
                                ),
                                _ => false,
                            }
                        })
                    }
                    _ => false,
                };
                let filtered_elem = if is_boolean_filter {
                    let non_null = self.store.remove_nullish(elem_ty);
                    if non_null == TypeStore::NEVER {
                        elem_ty
                    } else {
                        non_null
                    }
                } else {
                    elem_ty
                };
                self.store.array(filtered_elem)
            }
            "forEach" => TypeStore::VOID,
            "find" | "findLast" => self.store.union([elem_ty, TypeStore::UNDEFINED]),
            "some" | "every" => TypeStore::BOOLEAN,
            "sort" | "toSorted" => arr_ty,
            _ => TypeStore::UNKNOWN,
        }
    }

    fn check_hof_callback_params(&mut self, cb_expr: ExprId, cb_ty: TypeId, ctx_sig: &FnSig) {
        let Ty::Callable(c) = self.store.get(cb_ty).clone() else {
            return;
        };
        if c.call_sigs.len() != 1 {
            return;
        }
        let sig = &c.call_sigs[0];
        if self.store.sig_has_type_param(sig) {
            return;
        }
        let check_len = sig.params.len().min(ctx_sig.params.len());
        for i in 0..check_len {
            let param = &sig.params[i];
            let arg_ty = ctx_sig.params[i].ty;
            if self.store.is_gradual(arg_ty)
                || self.store.is_gradual(param.ty)
                || matches!(self.store.get(arg_ty), Ty::Unknown)
                || matches!(self.store.get(param.ty), Ty::Unknown)
            {
                continue;
            }
            self.hydrate_structural_members(arg_ty, param.ty);
            let ok = if param.optional {
                self.store.is_assignable_to_optional(arg_ty, param.ty)
            } else {
                self.store.is_assignable(arg_ty, param.ty)
            };
            if !ok {
                self.emit(
                    TypeDiagCode::TypeMismatch,
                    cb_expr,
                    format!(
                        "Argument of type `{}` is not assignable to parameter `{}` of type `{}`",
                        self.store.display(arg_ty),
                        param.name,
                        self.store.display(param.ty)
                    ),
                    None,
                );
                return;
            }
        }
    }
}
