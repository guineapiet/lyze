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
    pub(in crate::infer) fn eval_jsdoc_param_type(
        &mut self,
        doc_param: Option<&lyze_hir::JsDocParam>,
        jsdoc: Option<&JsDocInfo>,
    ) -> Option<TypeId> {
        let doc_ty = doc_param
            .and_then(|dp| dp.ty.as_ref())
            .map(|expr| self.eval_type(expr));
        if let (Some(dp), Some(j)) = (doc_param, jsdoc) {
            let prefix = format!("{}.", dp.name);
            let mut sub_props = Vec::new();
            for sub in &j.params {
                if let Some(prop_name) = sub.name.strip_prefix(&prefix)
                    && !prop_name.contains('.')
                {
                    let pty = sub
                        .ty
                        .as_ref()
                        .map(|e| self.eval_type(e))
                        .unwrap_or_else(|| self.unannotated_param_ty());
                    let pty = if sub.optional {
                        self.store.union([pty, TypeStore::UNDEFINED])
                    } else {
                        pty
                    };
                    sub_props.push(crate::ty::PropTy {
                        name: prop_name.into(),
                        ty: pty,
                        optional: sub.optional,
                        readonly: false,
                        visibility: crate::ty::PropVisibility::Public,
                    });
                }
            }
            if !sub_props.is_empty() {
                return Some(self.store.object(sub_props));
            }
        }
        doc_ty
    }

    pub(super) fn build_fn_params_and_ret<'j>(
        &mut self,
        func: &FunctionData,
        fn_env: &mut FlowEnv,
        contextual_sig: Option<&FnSig>,
        jsdoc: Option<&'j JsDocInfo>,
    ) -> BuiltFnParams<'j> {
        let mut params = Vec::new();
        let mut rest_param = None;

        let top_doc_params: Vec<_> = jsdoc
            .map(|j| {
                j.params
                    .iter()
                    .filter(|dp| !dp.name.contains('.'))
                    .collect()
            })
            .unwrap_or_default();
        let param_count = func.params.len().max(top_doc_params.len());
        let mut param_doc_exprs: Vec<(Option<BindingId>, Option<&'j TypeExpr>)> = Vec::new();
        let mut synthesized_pred: Option<(u8, Option<TypeId>, bool)> = None;
        for i in 0..param_count {
            let (param_name, doc_param, binding, pattern, ast_rest, ast_default) =
                if let Some(p) = func.params.get(i) {
                    let pname = p
                        .binding
                        .map(|b| self.hir.bindings[b.0 as usize].name.clone())
                        .unwrap_or_else(|| "_".into());
                    let dp = top_doc_params
                        .iter()
                        .copied()
                        .find(|dp| dp.name == pname)
                        .or_else(|| top_doc_params.get(i).copied());
                    let eff_name = if p.is_rest
                        && let Some(d) = dp
                        && !d.is_rest
                    {
                        d.name.clone()
                    } else {
                        pname
                    };
                    (
                        eff_name,
                        dp,
                        p.binding,
                        p.pattern.as_ref(),
                        p.is_rest,
                        p.default,
                    )
                } else {
                    let Some(dp) = top_doc_params.get(i).copied() else {
                        continue;
                    };
                    (dp.name.clone(), Some(dp), None, None, false, None)
                };
            let doc_ty = self.eval_jsdoc_param_type(doc_param, jsdoc);

            let ctx_ty = doc_ty
                .or_else(|| contextual_sig.and_then(|s| s.params.get(i).map(|cp| cp.ty)))
                .or_else(|| contextual_sig.and_then(|s| s.rest_param));
            if self.options.strict
                && ctx_ty.is_none()
                && synthesized_pred.is_none()
                && let Some(b) = binding
                && let Some(guarded_ty) = self.extract_entry_throw_guard_ty(&func.body, b)
            {
                synthesized_pred = Some((i as u8, Some(guarded_ty), true));
            }
            let base_ty = match (doc_ty, ctx_ty) {
                (None, Some(ct))
                    if matches!(
                        self.store.get(ct),
                        Ty::Any | Ty::Dynamic(crate::ty::DynamicReason::UnannotatedParam)
                    ) =>
                {
                    self.unannotated_param_ty()
                }
                (_, Some(ct)) => ct,
                (_, None) => self.unannotated_param_ty(),
            };
            let ast_rest_has_positional_jsdoc = ast_rest && doc_param.is_some_and(|dp| !dp.is_rest);
            let is_rest = (ast_rest && !ast_rest_has_positional_jsdoc)
                || doc_param.is_some_and(|dp| dp.is_rest);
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
                } else if matches!(
                    self.store.get(def_ty),
                    Ty::Object(o) if o.open && o.nominal.is_none() && o.properties.is_empty()
                ) && (doc_ty.is_some()
                    || ctx_ty.is_some_and(|ct| {
                        !self.store.is_gradual(ct) && !matches!(self.store.get(ct), Ty::Unknown)
                    }))
                {
                    base_eff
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
                let bound_ty = if ast_rest_has_positional_jsdoc {
                    let tail_has_rest = top_doc_params[i..].iter().any(|dp| dp.is_rest);
                    if tail_has_rest {
                        self.store.array(TypeStore::DYNAMIC_UNRESOLVED)
                    } else {
                        let tuple_elems: Vec<TypeId> = top_doc_params[i..]
                            .iter()
                            .map(|dp| {
                                let t = self
                                    .eval_jsdoc_param_type(Some(*dp), jsdoc)
                                    .unwrap_or(TypeStore::DYNAMIC_UNRESOLVED);
                                if dp.optional {
                                    self.store.union([t, TypeStore::UNDEFINED])
                                } else {
                                    t
                                }
                            })
                            .collect();
                        self.store.intern(Ty::Tuple(tuple_elems))
                    }
                } else if is_rest {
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
                param_doc_exprs.push((
                    if ast_rest_has_positional_jsdoc {
                        None
                    } else {
                        binding
                    },
                    doc_param.and_then(|dp| dp.ty.as_ref()),
                ));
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
            let can_opt = if doc_expr.is_some() {
                nullable_doc
                    || (!self.options.strict
                        && binding.is_some_and(|b| {
                            super::super::func_params::param_has_default_fallback_in_fn(
                                self.hir, func, b,
                            )
                        }))
            } else if self.options.strict {
                undef_guarded
            } else if jsdoc.is_some() {
                unused || undef_guarded || cond_used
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
                (None, synthesized_pred)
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
        if is_async {
            self.store.make_async_iterable_iterator(yield_elem)
        } else {
            self.store.make_iterable_iterator(yield_elem)
        }
    }

    fn extract_entry_throw_guard_ty(
        &mut self,
        body: &[lyze_hir::StmtId],
        binding: BindingId,
    ) -> Option<TypeId> {
        for &sid in body {
            let lyze_hir::Stmt::If {
                test,
                consequent,
                alternate: None,
            } = self.hir.stmts[sid.0 as usize]
            else {
                break;
            };
            let throws = match &self.hir.stmts[consequent.0 as usize] {
                lyze_hir::Stmt::Throw(_) => true,
                lyze_hir::Stmt::Block(ss) => ss.last().is_some_and(|&s| {
                    matches!(self.hir.stmts[s.0 as usize], lyze_hir::Stmt::Throw(_))
                }),
                _ => false,
            };
            if !throws {
                break;
            }
            if let Some(ty) = self.match_negated_param_guard(test, binding) {
                return Some(ty);
            }
        }
        None
    }

    fn match_negated_param_guard(
        &mut self,
        test: lyze_hir::ExprId,
        binding: BindingId,
    ) -> Option<TypeId> {
        let is_b = |eid: lyze_hir::ExprId| {
            matches!(
                &self.hir.exprs[eid.0 as usize],
                lyze_hir::Expr::Ident { ref_id }
                    if self.hir.references[ref_id.0 as usize].resolved == Some(binding)
            )
        };
        match &self.hir.exprs[test.0 as usize] {
            lyze_hir::Expr::Unary {
                op: lyze_hir::UnaryOp::Not,
                arg,
            } => match &self.hir.exprs[arg.0 as usize] {
                lyze_hir::Expr::Binary {
                    op: lyze_hir::BinaryOp::Instanceof,
                    left,
                    right,
                } if is_b(*left) => {
                    let right_id = *right;
                    let empty_env =
                        crate::infer::FlowEnv::new(self.hir.bindings.len(), TypeStore::UNKNOWN);
                    self.resolve_ctor_instance(right_id, &empty_env)
                }
                lyze_hir::Expr::Call { callee, args, .. } => {
                    let arg0 = args.first().map(|a| a.expr_id())?;
                    if !is_b(arg0) {
                        return None;
                    }
                    if let lyze_hir::Expr::Member { object, prop, .. } =
                        &self.hir.exprs[callee.0 as usize]
                        && let lyze_hir::Expr::Ident { ref_id } = &self.hir.exprs[object.0 as usize]
                    {
                        let r = &self.hir.references[ref_id.0 as usize];
                        if r.resolved.is_none() {
                            if &*r.name == "Array" && &**prop == "isArray" {
                                return Some(self.store.array(TypeStore::UNKNOWN));
                            }
                            if &*r.name == "Number" && matches!(&**prop, "isInteger" | "isFinite") {
                                return Some(TypeStore::NUMBER);
                            }
                        }
                    }
                    None
                }
                _ => None,
            },
            lyze_hir::Expr::Binary {
                op: lyze_hir::BinaryOp::StrictNeq | lyze_hir::BinaryOp::Neq,
                left,
                right,
            } => {
                let (unary, lit) = match (
                    &self.hir.exprs[left.0 as usize],
                    &self.hir.exprs[right.0 as usize],
                ) {
                    (
                        lyze_hir::Expr::Unary {
                            op: lyze_hir::UnaryOp::Typeof,
                            arg,
                        },
                        lyze_hir::Expr::Str(s),
                    ) => (*arg, s.as_ref()),
                    (
                        lyze_hir::Expr::Str(s),
                        lyze_hir::Expr::Unary {
                            op: lyze_hir::UnaryOp::Typeof,
                            arg,
                        },
                    ) => (*arg, s.as_ref()),
                    _ => return None,
                };
                if !is_b(unary) {
                    return None;
                }
                match lit {
                    "string" => Some(TypeStore::STRING),
                    "number" => Some(TypeStore::NUMBER),
                    "boolean" => Some(TypeStore::BOOLEAN),
                    "bigint" => Some(TypeStore::BIGINT),
                    "symbol" => Some(TypeStore::SYMBOL),
                    "undefined" => Some(TypeStore::UNDEFINED),
                    "function" => Some(crate::stdlib_bridge::ensure_stdlib_nominal(
                        &mut self.store,
                        "Function",
                    )),
                    _ => None,
                }
            }
            _ => None,
        }
    }
}
