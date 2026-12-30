use lyze_hir::{BindingId, FunctionData, JsDocInfo, TypeExpr};

use crate::ty::{FnSig, ParamTy, Ty, TypeId, TypeStore};

use super::super::{FlowEnv, InferCtx};

pub(super) struct BuiltFnParams<'j> {
    pub(super) params: Vec<ParamTy>,
    pub(super) rest_param: Option<TypeId>,
    pub(super) param_doc_exprs: Vec<(Option<BindingId>, Option<&'j TypeExpr>)>,
    pub(super) body_expected_ret: Option<TypeId>,
    pub(super) type_predicate: Option<(u8, Option<TypeId>, bool)>,
}

impl<'a> InferCtx<'a> {
    pub(super) fn build_fn_params_and_ret<'j>(
        &mut self,
        func: &FunctionData,
        fn_env: &mut FlowEnv,
        contextual_sig: Option<&FnSig>,
        jsdoc: Option<&'j JsDocInfo>,
    ) -> BuiltFnParams<'j> {
        let mut params = Vec::new();
        let mut rest_param = None;

        let param_count = func.params.len().max(jsdoc.map_or(0, |j| j.params.len()));
        let mut param_doc_exprs: Vec<(Option<BindingId>, Option<&'j TypeExpr>)> = Vec::new();
        for i in 0..param_count {
            let (param_name, doc_param, binding, pattern, ast_rest, ast_default) =
                if let Some(p) = func.params.get(i) {
                    let pname = p
                        .binding
                        .map(|b| self.hir.bindings[b.0 as usize].name.clone())
                        .unwrap_or_else(|| "_".into());
                    let dp = jsdoc.and_then(|j| {
                        j.params
                            .iter()
                            .find(|dp| dp.name == pname)
                            .or_else(|| j.params.get(i))
                    });
                    (
                        pname,
                        dp,
                        p.binding,
                        p.pattern.as_ref(),
                        p.is_rest,
                        p.default,
                    )
                } else {
                    let Some(dp) = jsdoc.and_then(|j| j.params.get(i)) else {
                        continue;
                    };
                    if dp.name.contains('.') {
                        continue;
                    }
                    (dp.name.clone(), Some(dp), None, None, false, None)
                };
            let doc_ty = doc_param
                .and_then(|dp| dp.ty.as_ref())
                .map(|expr| self.eval_type(expr));

            let ctx_ty = doc_ty
                .or_else(|| contextual_sig.and_then(|s| s.params.get(i).map(|cp| cp.ty)))
                .or_else(|| contextual_sig.and_then(|s| s.rest_param));
            let base_ty = ctx_ty.unwrap_or_else(|| self.unannotated_param_ty());
            let is_rest = ast_rest || doc_param.is_some_and(|dp| dp.is_rest);
            let is_optional = ast_default.is_some() || doc_param.is_some_and(|dp| dp.optional);
            let param_ty = if let Some(def_expr) = ast_default {
                let def_ty = self.infer_expr(def_expr, fn_env, None);
                let base_eff = if !self.store.is_nullable(def_ty) {
                    let stripped = self.store.remove_undefined(base_ty);
                    if matches!(self.store.get(stripped), Ty::Never) {
                        base_ty
                    } else {
                        stripped
                    }
                } else {
                    base_ty
                };
                if matches!(self.store.get(base_eff), Ty::Unknown | Ty::Dynamic(_)) {
                    if matches!(self.store.get(def_ty), Ty::Null | Ty::Undefined) {
                        base_eff
                    } else if matches!(self.store.get(def_ty), Ty::Array(e) if *e == TypeStore::NEVER)
                    {
                        self.store.array(TypeStore::DYNAMIC_UNRESOLVED)
                    } else {
                        self.store.widen_union_literals(def_ty)
                    }
                } else {
                    let widened = self.store.widen_union_literals(def_ty);
                    self.store.union([base_eff, widened])
                }
            } else if is_optional && !is_rest {
                self.store.union([base_ty, TypeStore::UNDEFINED])
            } else {
                base_ty
            };

            if let Some(b) = binding {
                let bound_ty = if is_rest {
                    self.store.array(param_ty)
                } else {
                    param_ty
                };
                self.define_binding_both(fn_env, b, bound_ty);
            } else if let Some(pat) = pattern {
                let bound_ty = if is_rest {
                    self.store.array(param_ty)
                } else {
                    param_ty
                };
                self.bind_pattern(pat, bound_ty, fn_env);
            }

            if is_rest {
                rest_param = Some(param_ty);
            } else {
                params.push(ParamTy {
                    name: param_name,
                    ty: param_ty,
                    optional: is_optional,
                });
                param_doc_exprs.push((binding, doc_param.and_then(|dp| dp.ty.as_ref())));
            }
        }
        if !func.is_arrow
            && rest_param.is_none()
            && super::super::func_summary::fn_uses_arguments(self.hir, func)
        {
            rest_param = Some(self.unannotated_param_ty());
        }
        for i in (0..params.len()).rev() {
            if params[i].optional {
                continue;
            }
            let (binding, doc_expr) = param_doc_exprs[i];
            let nullable_doc =
                doc_expr.is_some_and(super::super::func_params::is_optional_jsdoc_type);
            let unused = binding.is_some_and(|b| {
                super::super::func_params::param_is_unused_in_fn(self.hir, func, b)
            });
            let undef_guarded = binding.is_some_and(|b| {
                super::super::func_params::param_undef_guarded_in_fn(self.hir, func, b)
            });
            let cond_used = !self.options.strict
                && binding.is_some_and(|b| {
                    super::super::func_params::param_is_conditionally_used_in_body(
                        self.hir, &func.body, b,
                    )
                });
            let can_opt = if self.options.strict {
                nullable_doc || (doc_expr.is_none() && undef_guarded)
            } else if jsdoc.is_some() {
                nullable_doc || unused || undef_guarded || cond_used
            } else {
                undef_guarded
            };
            if can_opt {
                params[i].optional = true;
            } else {
                break;
            }
        }

        let (outer_expected_ret, type_predicate) =
            if let Some(ret_expr) = jsdoc.and_then(|j| j.returns.as_ref()) {
                if let TypeExpr::TypePredicate { param, ty, asserts } = ret_expr {
                    let pidx = params.iter().position(|p| p.name == *param).or_else(|| {
                        jsdoc.and_then(|j| j.params.iter().position(|p| p.name == *param))
                    });
                    let pred_ty = ty.as_deref().map(|t| self.eval_type(t));
                    let pred = pidx.map(|i| (i as u8, pred_ty, *asserts));
                    let ret_ty = if *asserts {
                        TypeStore::VOID
                    } else {
                        TypeStore::BOOLEAN
                    };
                    (Some(ret_ty), pred)
                } else {
                    (Some(self.eval_type(ret_expr)), None)
                }
            } else {
                (None, None)
            };
        let body_expected_ret = if func.is_async {
            outer_expected_ret.map(|exp| self.store.awaited(exp))
        } else {
            outer_expected_ret
        }
        .or_else(|| {
            if !func.is_arrow {
                return None;
            }
            let r = contextual_sig?.ret;
            let is_concrete = !matches!(
                self.store.get(r),
                Ty::Unknown | Ty::Any | Ty::Dynamic(_) | Ty::Error | Ty::Void
            ) && !self.store.contains_type_param(r);
            is_concrete.then_some(if func.is_async {
                self.store.awaited(r)
            } else {
                r
            })
        });

        BuiltFnParams {
            params,
            rest_param,
            param_doc_exprs,
            body_expected_ret,
            type_predicate,
        }
    }

    pub(super) fn build_generator_return_ty(
        &mut self,
        is_async: bool,
        yielded: Vec<TypeId>,
    ) -> TypeId {
        let yield_elem = if yielded.is_empty() {
            TypeStore::NEVER
        } else {
            let widened: Vec<TypeId> = yielded
                .into_iter()
                .map(|y| self.store.widen_union_literals(y))
                .collect();
            self.store.union(widened)
        };
        let iter_res = self.store.open_object(
            vec![
                crate::ty::PropTy {
                    name: "value".into(),
                    ty: yield_elem,
                    optional: false,
                    readonly: false,
                    visibility: crate::ty::PropVisibility::Public,
                },
                crate::ty::PropTy {
                    name: "done".into(),
                    ty: TypeStore::BOOLEAN,
                    optional: false,
                    readonly: false,
                    visibility: crate::ty::PropVisibility::Public,
                },
            ],
            None,
            None,
        );
        let next_ret = if is_async {
            self.store.promise(iter_res)
        } else {
            iter_res
        };
        let next_fn = self.store.function(FnSig::simple(vec![], None, next_ret));
        self.store.open_object(
            vec![crate::ty::PropTy {
                name: "next".into(),
                ty: next_fn,
                optional: false,
                readonly: false,
                visibility: crate::ty::PropVisibility::Public,
            }],
            None,
            None,
        )
    }
}
