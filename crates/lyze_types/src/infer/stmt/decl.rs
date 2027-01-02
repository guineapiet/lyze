use lyze_hir::{Expr, Pattern};

use crate::ty::{Ty, TypeStore};

use super::super::{FlowEnv, InferCtx, TypeDiagCode};

impl<'a> InferCtx<'a> {
    pub(super) fn infer_var_decl(
        &mut self,
        declarators: Vec<lyze_hir::VarDeclarator>,
        env: &mut FlowEnv,
    ) {
        for decl in declarators {
            let jsdoc = match &decl.pattern {
                Pattern::Ident(b) => self.jsdoc_map.get(b).copied(),
                _ => None,
            };
            let annotated_ty = jsdoc
                .and_then(|j| j.type_ann.as_ref())
                .map(|expr| self.eval_type(expr))
                .or_else(|| match &decl.pattern {
                    Pattern::Ident(b) => self.annotated_var_types.get(b).copied(),
                    _ => None,
                });

            let init_ty = if let Some(init_expr) = decl.init {
                if let Expr::Function(func) = self.hir.exprs[init_expr.0 as usize].clone() {
                    let has_sig_doc =
                        jsdoc.is_some_and(|j| !j.params.is_empty() || j.returns.is_some());
                    if !has_sig_doc
                        && !self.suppress_diagnostics
                        && let Pattern::Ident(b) = decl.pattern
                        && ((!self.options.strict && self.fn_captures_uninit_placeholder(&func))
                            || (self.options.strict
                                && self.fn_captures_unknown_lexical(&func, env)))
                    {
                        let (fn_ty, sig) = self.build_callback_header(&func, None, jsdoc);
                        self.queue_deferred_var_fn(b, init_expr, &func, env, &sig);
                        self.expr_types[init_expr.0 as usize] = fn_ty;
                        fn_ty
                    } else if let Some(j) = jsdoc
                        && has_sig_doc
                    {
                        let fn_ty = self.infer_function(&func, env, None, Some(j));
                        self.expr_types[init_expr.0 as usize] = fn_ty;
                        fn_ty
                    } else {
                        let fn_ty = self.infer_expr(init_expr, env, None);
                        if matches!(decl.pattern, Pattern::Ident(_)) {
                            fn_ty
                        } else {
                            self.store.widen_union_literals(fn_ty)
                        }
                    }
                } else if let Pattern::Ident(b) = decl.pattern
                    && let Expr::Object(props) = self.hir.exprs[init_expr.0 as usize].clone()
                    && (jsdoc.is_some_and(|j| j.enum_ty.is_some())
                        || props.iter().any(|p| {
                            matches!(
                                p,
                                lyze_hir::ObjectProp::Prop { value, .. }
                                    if matches!(self.hir.exprs[value.0 as usize], Expr::Function(_))
                            )
                        }))
                {
                    let preserve_lit = jsdoc.is_some_and(|j| j.enum_ty.is_some());
                    let obj_ty = self.infer_object_literal_with_opts(
                        &props,
                        Some(b),
                        env,
                        annotated_ty,
                        preserve_lit,
                    );
                    self.pending_expr_fact = Some((
                        init_expr,
                        crate::heap::HeapFact::Shape(crate::heap::ShapeFact::default()),
                    ));
                    self.record_expr(init_expr, obj_ty)
                } else {
                    if annotated_ty.is_some() {
                        self.eagerly_infer_fn_idents_in_literal(init_expr, env);
                    }
                    let raw = self.infer_expr(init_expr, env, annotated_ty);
                    if matches!(decl.pattern, Pattern::Ident(_)) {
                        raw
                    } else {
                        self.store.widen_union_literals(raw)
                    }
                }
            } else {
                TypeStore::UNDEFINED
            };

            let final_ty = if let Some(expected_ty) = annotated_ty {
                if let Pattern::Ident(b) = decl.pattern {
                    self.annotated_var_types.insert(b, expected_ty);
                }
                if let Some(init_expr) = decl.init {
                    self.record_chain_demand(init_expr, expected_ty, false, env);
                    let is_fresh = self.is_fresh_literal_expr(init_expr);
                    let certified_downcast = self.check_certified_downcast_in_env(
                        init_expr,
                        init_ty,
                        expected_ty,
                        "variable initialization",
                        env,
                    );
                    let certified_var = self.check_certified_container_invariance(
                        init_expr,
                        init_ty,
                        expected_ty,
                        is_fresh,
                    );
                    let sum_assign = if !certified_downcast && !certified_var {
                        self.is_assignable_with_summary(init_ty, expected_ty)
                    } else {
                        Ok(true)
                    };
                    let (is_ok, disp_src) = match sum_assign {
                        Ok(ok) => (ok, init_ty),
                        Err(refined) => (false, refined),
                    };
                    if !certified_downcast
                        && !certified_var
                        && !is_ok
                        && (self.options.strict || !matches!(self.store.get(init_ty), Ty::Unknown))
                    {
                        self.emit(
                            TypeDiagCode::TypeMismatch,
                            init_expr,
                            format!(
                                "Type `{}` is not assignable to `{}`",
                                self.store.display(disp_src),
                                self.store.display(expected_ty)
                            ),
                            None,
                        );
                    }
                }
                let is_broad_empty_object = matches!(
                    self.store.get(expected_ty),
                    Ty::Object(obj)
                        if obj.properties.is_empty()
                            && obj.string_index.is_none()
                            && obj.number_index.is_none()
                            && obj.nominal.is_none()
                );
                let init_is_more_specific = matches!(
                    self.store.get(init_ty),
                    Ty::Object(obj) if !obj.properties.is_empty()
                        || obj.string_index.is_some()
                        || obj.number_index.is_some()
                        || obj.nominal.is_some()
                ) || matches!(
                    self.store.get(init_ty),
                    Ty::Array(_) | Ty::Tuple(_) | Ty::Callable(_) | Ty::Map(_, _) | Ty::Set(_)
                );
                if is_broad_empty_object && init_is_more_specific {
                    init_ty
                } else {
                    expected_ty
                }
            } else {
                init_ty
            };
            let final_ty = if jsdoc.is_some_and(|j| j.enum_ty.is_some()) {
                self.mark_object_readonly(final_ty)
            } else {
                final_ty
            };

            if let (Pattern::Ident(b), Some(init_expr)) = (&decl.pattern, decl.init)
                && let Some(dom_matches) = self.expr_html_dom_scope(init_expr)
            {
                self.binding_html_dom_matches.insert(*b, dom_matches);
            }
            if annotated_ty.is_none()
                && let (Pattern::Ident(b), Some(init_expr)) = (&decl.pattern, decl.init)
            {
                self.register_chain_node_binding(*b, init_expr);
                if let Expr::Array(items) = &self.hir.exprs[init_expr.0 as usize] {
                    if !jsdoc.is_some_and(|j| j.type_ann.is_some()) {
                        self.unannotated_arr_lit_bindings.insert(*b);
                    }
                    if items.is_empty() {
                        self.empty_arr_bindings.insert(*b, Vec::new());
                    }
                }
            }
            if let Some(init_expr) = decl.init
                && let Expr::Ident { ref_id } = self.hir.exprs[init_expr.0 as usize]
                && let Some(aliased_b) = self.hir.references[ref_id.0 as usize].resolved
            {
                self.unannotated_arr_lit_bindings.remove(&aliased_b);
            }
            if let (Pattern::Ident(b), Some(init_expr)) = (&decl.pattern, decl.init)
                && let Expr::Object(props) = &self.hir.exprs[init_expr.0 as usize]
            {
                for p in props {
                    if let lyze_hir::ObjectProp::Prop { key, value } = p
                        && matches!(&self.hir.exprs[value.0 as usize], Expr::Array(items) if items.is_empty())
                    {
                        self.empty_arr_obj_props.insert((*b, key.clone()));
                    }
                }
            }

            if let Pattern::Ident(b) = decl.pattern {
                if let Some(init_expr) = decl.init
                    && self.is_oob_undef_expr(init_expr)
                {
                    self.oob_undef_bindings.insert(b);
                } else {
                    self.oob_undef_bindings.remove(&b);
                }
            }
            let final_ty = self.normalize_value_ty(final_ty);
            self.bind_pattern(&decl.pattern, final_ty, env);
            let is_external_init = decl.init.is_some_and(|e| self.is_external_summary_expr(e));
            self.record_pattern_callable_summaries(&decl.pattern, env, is_external_init);
            if self.options.trace_flow
                && let Pattern::Ident(b) = &decl.pattern
            {
                let kind = match self.hir.bindings[b.0 as usize].kind {
                    lyze_hir::BindingKind::Const => "const",
                    lyze_hir::BindingKind::Let => "let",
                    lyze_hir::BindingKind::Var => "var",
                    lyze_hir::BindingKind::Function => "function",
                    lyze_hir::BindingKind::Class => "class",
                    lyze_hir::BindingKind::Import => "import",
                    lyze_hir::BindingKind::Param => "param",
                    lyze_hir::BindingKind::CatchParam => "catch",
                };
                self.trace_event(
                    Some(*b),
                    decl.init,
                    crate::trace::FlowEventKind::Declare { kind },
                    final_ty,
                );
            }
            if let Pattern::Ident(b) = &decl.pattern
                && annotated_ty.is_none()
                && matches!(
                    self.hir.bindings[b.0 as usize].kind,
                    lyze_hir::BindingKind::Let | lyze_hir::BindingKind::Var
                )
                && matches!(self.store.get(init_ty), Ty::Undefined | Ty::Null)
            {
                self.mark_uninit_placeholder(*b, init_ty);
            }
            if let (Pattern::Ident(b), Some(init_expr)) = (&decl.pattern, decl.init) {
                if let Expr::Binary {
                    op: lyze_hir::BinaryOp::Sub,
                    left,
                    right,
                } = self.hir.exprs[init_expr.0 as usize]
                    && let Expr::Number(bits) = self.hir.exprs[right.0 as usize]
                    && f64::from_bits(bits) == 1.0
                    && let Expr::Member { object, prop, .. } = &self.hir.exprs[left.0 as usize]
                    && &**prop == "length"
                {
                    if let Some(arr_alloc) = self.expr_alloc_id(*object, env) {
                        let rev = env.get_rev(*b);
                        env.heap_mut().record_upper_bound(*b, rev, arr_alloc);
                    }
                    if let Some(arr_path) = self.extract_access_path(*object) {
                        env.record_path_upper_bound(*b, arr_path);
                    }
                }
                if let Some((pid, fact)) = self.pending_expr_fact.take()
                    && pid == init_expr
                {
                    let alloc = env.heap_mut().alloc(fact);
                    env.heap_mut().set_binding_alloc(*b, Some(alloc));
                } else if let Some(src_alloc) = self.expr_alloc_id(init_expr, env) {
                    env.heap_mut().set_binding_alloc(*b, Some(src_alloc));
                } else if matches!(self.store.get(final_ty), Ty::Array(_)) {
                    let alloc = env.heap_mut().alloc(crate::heap::HeapFact::Array(
                        crate::heap::ArrayFact::unknown(),
                    ));
                    env.heap_mut().set_binding_alloc(*b, Some(alloc));
                } else if matches!(self.store.get(final_ty), Ty::Map(_, _)) {
                    let alloc = env.heap_mut().alloc(crate::heap::HeapFact::Collection(
                        crate::heap::CollectionFact::new_map(),
                    ));
                    env.heap_mut().set_binding_alloc(*b, Some(alloc));
                } else if matches!(self.store.get(final_ty), Ty::Set(_)) {
                    let alloc = env.heap_mut().alloc(crate::heap::HeapFact::Collection(
                        crate::heap::CollectionFact::new_set(),
                    ));
                    env.heap_mut().set_binding_alloc(*b, Some(alloc));
                }
                self.record_callable_binding_summary(*b, final_ty);
                if is_external_init {
                    self.external_fn_summaries.insert(*b);
                }
                let rejects = self.lookup_expr_rejects(init_expr);
                if !rejects.is_empty() {
                    self.binding_rejects.insert(*b, rejects);
                }
                self.capture_predicate_alias(*b, init_expr, env);
                self.record_ternary_flag_implication(*b, init_expr, env);
                if let Expr::RegExp { pattern, flags } = &self.hir.exprs[init_expr.0 as usize] {
                    self.binding_regex
                        .insert(*b, (pattern.clone(), flags.clone()));
                }
                if let Some(target_path) = self.extract_access_path(init_expr)
                    && target_path.as_binding() != Some(*b)
                {
                    env.record_path_alias(*b, target_path);
                }
            } else if let (Pattern::Array { elements, rest }, Some(init_expr)) =
                (&decl.pattern, decl.init)
            {
                if rest.is_none()
                    && let Some((pid, crate::heap::HeapFact::Array(arr_fact))) =
                        self.pending_expr_fact.take()
                    && pid == init_expr
                    && arr_fact.dense
                    && let Some(min_l) = arr_fact.min_len()
                    && min_l >= elements.len() as f64
                    && let Ty::Array(elem_ty) = self.store.get(final_ty).clone()
                {
                    for (sub_pat_opt, _) in elements {
                        if let Some(sub_pat) = sub_pat_opt {
                            self.bind_pattern(sub_pat, elem_ty, env);
                        }
                    }
                } else {
                    self.capture_tuple_correlation(final_ty, elements, env);
                }
            }
        }
    }

    fn is_external_summary_expr(&self, expr_id: lyze_hir::ExprId) -> bool {
        match &self.hir.exprs[expr_id.0 as usize] {
            Expr::Call { callee, .. } => {
                if let Expr::Ident { ref_id } = &self.hir.exprs[callee.0 as usize] {
                    let r = &self.hir.references[ref_id.0 as usize];
                    r.resolved.is_none() && r.name.as_ref() == "require"
                } else {
                    false
                }
            }
            Expr::Ident { ref_id } => self.hir.references[ref_id.0 as usize]
                .resolved
                .is_some_and(|b| self.external_fn_summaries.contains(&b)),
            _ => false,
        }
    }

    fn record_pattern_callable_summaries(
        &mut self,
        pattern: &Pattern,
        env: &FlowEnv,
        is_external: bool,
    ) {
        match pattern {
            Pattern::Ident(b) => {
                let ty = env.get_binding(*b);
                self.record_callable_binding_summary(*b, ty);
                if is_external && self.fn_summaries.contains_key(b) {
                    self.external_fn_summaries.insert(*b);
                }
            }
            Pattern::Object { props, rest } => {
                for (_, sub_pat, _) in props {
                    self.record_pattern_callable_summaries(sub_pat, env, is_external);
                }
                if let Some(rest_pat) = rest {
                    self.record_pattern_callable_summaries(rest_pat, env, is_external);
                }
            }
            Pattern::Array { elements, rest } => {
                for (sub_pat_opt, _) in elements {
                    if let Some(sub_pat) = sub_pat_opt {
                        self.record_pattern_callable_summaries(sub_pat, env, is_external);
                    }
                }
                if let Some(rest_pat) = rest {
                    self.record_pattern_callable_summaries(rest_pat, env, is_external);
                }
            }
            _ => {}
        }
    }
}
