use lyze_hir::{CallArg, Expr, ExprId};

use crate::infer::{FlowEnv, InferCtx, TypeDiagCode};
use crate::ty::{Ty, TypeId, TypeStore};

impl<'a> InferCtx<'a> {
    pub(super) fn try_infer_fn_proto_call(
        &mut self,
        expr_id: ExprId,
        callee: ExprId,
        recv_ty: TypeId,
        prop: &str,
        args: &[CallArg],
        env: &mut FlowEnv,
    ) -> Option<TypeId> {
        if !matches!(prop, "call" | "apply") {
            return None;
        }
        let Ty::Callable(c) = self.store.get(recv_ty).clone() else {
            return None;
        };
        if c.call_sigs.is_empty() {
            return None;
        }
        let _ = callee;
        match prop {
            "call" => Some(self.infer_fn_proto_call_method(expr_id, &c.call_sigs, args, env)),
            "apply" => Some(self.infer_fn_proto_apply_method(expr_id, &c.call_sigs, args, env)),
            _ => None,
        }
    }

    fn infer_fn_proto_call_method(
        &mut self,
        expr_id: ExprId,
        sigs: &[crate::ty::FnSig],
        args: &[CallArg],
        env: &mut FlowEnv,
    ) -> TypeId {
        let this_arg_ty = args
            .first()
            .map(|a| self.infer_expr(a.expr_id(), env, None));
        let shifted_args: &[CallArg] = if args.len() > 1 { &args[1..] } else { &[] };
        let sig = if sigs.len() == 1 {
            &sigs[0]
        } else {
            let arg_tys: Vec<TypeId> = shifted_args
                .iter()
                .map(|a| self.infer_expr(a.expr_id(), env, None))
                .collect();
            let chosen = sigs
                .iter()
                .find(|s| self.sig_matches_args(s, &arg_tys))
                .unwrap_or(&sigs[0]);
            self.check_this_arg_if_needed(args.first(), this_arg_ty, chosen);
            self.check_call_sig(expr_id, chosen, shifted_args, &arg_tys, env);
            if !chosen.throws.is_empty() {
                self.record_declared_sync_throws(expr_id, &chosen.throws);
            }
            if !chosen.rejects.is_empty() {
                self.expr_rejects.insert(expr_id, chosen.rejects.clone());
            }
            return self.instantiate_sig_ret(chosen, &arg_tys);
        };
        self.check_this_arg_if_needed(args.first(), this_arg_ty, sig);
        let arg_tys: Vec<TypeId> = shifted_args
            .iter()
            .enumerate()
            .map(|(i, a)| {
                let ctx = if a.is_spread() {
                    None
                } else {
                    sig.params.get(i).map(|p| p.ty).or(sig.rest_param)
                };
                self.infer_expr(a.expr_id(), env, ctx)
            })
            .collect();
        self.check_call_sig(expr_id, sig, shifted_args, &arg_tys, env);
        if !sig.throws.is_empty() {
            self.record_declared_sync_throws(expr_id, &sig.throws);
        }
        if !sig.rejects.is_empty() {
            self.expr_rejects.insert(expr_id, sig.rejects.clone());
        }
        self.instantiate_sig_ret(sig, &arg_tys)
    }

    fn check_this_arg_if_needed(
        &mut self,
        this_arg: Option<&CallArg>,
        this_arg_ty: Option<TypeId>,
        sig: &crate::ty::FnSig,
    ) {
        let Some(expected_this) = sig.this_ty else {
            return;
        };
        let (Some(targ), Some(actual_this)) = (this_arg, this_arg_ty) else {
            return;
        };
        if matches!(self.store.get(actual_this), Ty::Null | Ty::Undefined)
            && !self.store.is_nullable(expected_this)
            && !self.options.strict
        {
            return;
        }
        if !self.store.is_assignable(actual_this, expected_this) {
            self.emit(
                TypeDiagCode::TypeMismatch,
                targ.expr_id(),
                format!(
                    "The `this` context of type `{}` is not assignable to `{}`",
                    self.store.display(actual_this),
                    self.store.display(expected_this)
                ),
                None,
            );
        }
    }

    fn infer_fn_proto_apply_method(
        &mut self,
        expr_id: ExprId,
        sigs: &[crate::ty::FnSig],
        args: &[CallArg],
        env: &mut FlowEnv,
    ) -> TypeId {
        let this_arg_ty = args
            .first()
            .map(|a| self.infer_expr(a.expr_id(), env, None));
        let sig = &sigs[0];
        self.check_this_arg_if_needed(args.first(), this_arg_ty, sig);
        let Some(args_arr_arg) = args.get(1) else {
            self.check_call_sig(expr_id, sig, &[], &[], env);
            if !sig.throws.is_empty() {
                self.record_declared_sync_throws(expr_id, &sig.throws);
            }
            if !sig.rejects.is_empty() {
                self.expr_rejects.insert(expr_id, sig.rejects.clone());
            }
            return self.instantiate_sig_ret(sig, &[]);
        };
        let arr_expr = args_arr_arg.expr_id();
        if let Expr::Array(items) = self.hir.exprs[arr_expr.0 as usize].clone() {
            let synth_args: Vec<CallArg> = items
                .iter()
                .map(|it| match it {
                    lyze_hir::ArrayItem::Expr(e) => CallArg::Expr(*e),
                    lyze_hir::ArrayItem::Spread(e) => CallArg::Spread(*e),
                })
                .collect();
            let elem_tys: Vec<TypeId> = synth_args
                .iter()
                .enumerate()
                .map(|(i, a)| {
                    let ctx = if a.is_spread() {
                        None
                    } else {
                        sig.params.get(i).map(|p| p.ty).or(sig.rest_param)
                    };
                    self.infer_expr(a.expr_id(), env, ctx)
                })
                .collect();
            let tuple_ty = self.store.intern(Ty::Tuple(elem_tys.clone()));
            self.record_expr(arr_expr, tuple_ty);
            let chosen = if sigs.len() > 1 {
                sigs.iter()
                    .find(|s| self.sig_matches_args(s, &elem_tys))
                    .unwrap_or(sig)
            } else {
                sig
            };
            self.check_call_sig(expr_id, chosen, &synth_args, &elem_tys, env);
            if !chosen.throws.is_empty() {
                self.record_declared_sync_throws(expr_id, &chosen.throws);
            }
            if !chosen.rejects.is_empty() {
                self.expr_rejects.insert(expr_id, chosen.rejects.clone());
            }
            return self.instantiate_sig_ret(chosen, &elem_tys);
        }
        let arr_ty = self.infer_expr(arr_expr, env, None);
        if matches!(self.store.get(arr_ty), Ty::Null | Ty::Undefined) {
            self.check_call_sig(expr_id, sig, &[], &[], env);
            if !sig.throws.is_empty() {
                self.record_declared_sync_throws(expr_id, &sig.throws);
            }
            if !sig.rejects.is_empty() {
                self.expr_rejects.insert(expr_id, sig.rejects.clone());
            }
            return self.instantiate_sig_ret(sig, &[]);
        }
        if self.store.is_gradual(arr_ty) || matches!(self.store.get(arr_ty), Ty::Unknown) {
            return self.instantiate_sig_ret(sig, &[]);
        }
        match self.store.get(arr_ty).clone() {
            Ty::Tuple(elems) => {
                let synth: Vec<CallArg> = elems.iter().map(|_| CallArg::Expr(arr_expr)).collect();
                let chosen = if sigs.len() > 1 {
                    sigs.iter()
                        .find(|s| self.sig_matches_args(s, &elems))
                        .unwrap_or(sig)
                } else {
                    sig
                };
                self.check_call_sig(expr_id, chosen, &synth, &elems, env);
                if !chosen.throws.is_empty() {
                    self.record_declared_sync_throws(expr_id, &chosen.throws);
                }
                if !chosen.rejects.is_empty() {
                    self.expr_rejects.insert(expr_id, chosen.rejects.clone());
                }
                self.instantiate_sig_ret(chosen, &elems)
            }
            Ty::Array(elem_ty) => {
                let param_tys: Vec<TypeId> = sig
                    .params
                    .iter()
                    .map(|p| p.ty)
                    .chain(sig.rest_param)
                    .collect();
                if !param_tys.is_empty()
                    && !self.store.is_gradual(elem_ty)
                    && !matches!(self.store.get(elem_ty), Ty::Unknown | Ty::Never)
                {
                    let all_disjoint = param_tys
                        .iter()
                        .all(|&pt| self.store.is_disjoint(elem_ty, pt));
                    if all_disjoint {
                        self.emit(
                            TypeDiagCode::TypeMismatch,
                            arr_expr,
                            format!(
                                "Argument of type `{}` is not assignable to parameters of `{}`",
                                self.store.display(elem_ty),
                                self.store.display(param_tys[0])
                            ),
                            None,
                        );
                    }
                }
                if !sig.throws.is_empty() {
                    self.record_declared_sync_throws(expr_id, &sig.throws);
                }
                if !sig.rejects.is_empty() {
                    self.expr_rejects.insert(expr_id, sig.rejects.clone());
                }
                self.instantiate_sig_ret(sig, &[])
            }
            _ => {
                if self.is_fn_proto_array_like(arr_ty) {
                    return self.instantiate_sig_ret(sig, &[]);
                }
                self.emit(
                    TypeDiagCode::TypeMismatch,
                    arr_expr,
                    format!(
                        "Argument of type `{}` is not assignable to array-like argument list",
                        self.store.display(arr_ty)
                    ),
                    None,
                );
                let _ = TypeStore::UNKNOWN;
                self.instantiate_sig_ret(sig, &[])
            }
        }
    }

    fn is_fn_proto_array_like(&self, ty: TypeId) -> bool {
        match self.store.get(ty) {
            Ty::Object(o) => {
                o.number_index.is_some()
                    || o.properties.iter().any(|p| p.name.as_ref() == "length")
                    || o.nominal.is_some_and(|nom| {
                        matches!(
                            self.store.nominal_name(nom),
                            "IArguments" | "ArrayLike" | "ReadonlyArray"
                        )
                    })
            }
            _ => false,
        }
    }
}
