mod loops;
mod pat;

use lyze_hir::{Expr, ExprId, Pattern, Stmt, StmtId, UnaryOp};

use crate::ty::{Ty, TypeStore};

use super::{FlowEnv, InferCtx, TypeDiagCode};

impl<'a> InferCtx<'a> {
    pub(super) fn check_misused_promise(&mut self, test: ExprId, test_ty: crate::ty::TypeId) {
        if matches!(self.store.get(test_ty), Ty::Promise(_))
            && !matches!(self.hir.exprs[test.0 as usize], Expr::Await(_))
        {
            self.emit(
                TypeDiagCode::MisusedPromise,
                test,
                "Promise is always truthy in a boolean condition; did you forget `await`?"
                    .to_string(),
                Some("Await the promise before testing its resolved value".to_string()),
            );
        }
    }

    pub(super) fn infer_stmt_list(&mut self, stmts: &[StmtId], env: &mut FlowEnv) {
        for &stmt_id in stmts {
            match self.hir.stmts[stmt_id.0 as usize].clone() {
                Stmt::FunctionDecl(func) => {
                    if let Some(b) = func.name
                        && matches!(
                            self.store.get(env.get_binding(b)),
                            Ty::Unknown | Ty::Dynamic(_)
                        )
                    {
                        let jsdoc = self.jsdoc_map.get(&b).copied();
                        let sig = self.make_placeholder_fn_sig(&func, jsdoc);
                        let ty = self.store.function(sig);
                        self.define_binding_both(env, b, ty);
                    }
                    if self.branch_depth == 0
                        && let Some(b) = func.name
                        && let Some(frame) = self.lifecycle_frames.last_mut()
                        && !frame.fn_decls.contains_key(&b)
                    {
                        frame.fn_decls.insert(b, func);
                        frame.fn_order.push(b);
                    }
                }
                Stmt::ClassDecl(class) if self.branch_depth == 0 => {
                    if let Some(b) = class.name
                        && !self.class_instances.contains_key(&b)
                    {
                        self.predeclare_class_skeleton(&class, env);
                    }
                }
                _ => {}
            }
        }
        for &stmt_id in stmts {
            if env.terminated {
                break;
            }
            if self.branch_depth == 0
                && let Stmt::FunctionDecl(func) = &self.hir.stmts[stmt_id.0 as usize]
                && let Some(b) = func.name
                && self.is_fn_in_any_frame(b)
            {
                continue;
            }
            self.infer_stmt(stmt_id, env);
        }
    }

    pub(super) fn infer_stmt(&mut self, stmt_id: StmtId, env: &mut FlowEnv) {
        let stmt = self.hir.stmts[stmt_id.0 as usize].clone();
        match stmt {
            Stmt::Expr(expr_id) => {
                let ty = self.infer_expr(expr_id, env, None);
                if self.store.is_promise(ty) && !self.is_ignored_promise_expr(expr_id) {
                    self.emit(
                        TypeDiagCode::FloatingPromise,
                        expr_id,
                        format!(
                            "Promise of type `{}` is not awaited or handled",
                            self.store.display(ty)
                        ),
                        Some("Add `await` or attach `.catch(...)`".to_string()),
                    );
                }
                if let Expr::Call { callee, args, .. } = self.hir.exprs[expr_id.0 as usize].clone()
                    && let Some(arg0) = args.first()
                {
                    let is_assert_call = match &self.hir.exprs[callee.0 as usize] {
                        Expr::Ident { ref_id } => {
                            let r = &self.hir.references[ref_id.0 as usize];
                            &*r.name == "assert"
                        }
                        Expr::Member { object, prop, .. } => {
                            &**prop == "ok"
                                && matches!(
                                    &self.hir.exprs[object.0 as usize],
                                    Expr::Ident { ref_id } if &*self.hir.references[ref_id.0 as usize].name == "assert"
                                )
                        }
                        _ => false,
                    };
                    let is_assert_eq = match &self.hir.exprs[callee.0 as usize] {
                        Expr::Member { object, prop, .. } => {
                            matches!(
                                prop.as_ref(),
                                "equal" | "strictEqual" | "deepEqual" | "deepStrictEqual"
                            ) && matches!(
                                &self.hir.exprs[object.0 as usize],
                                Expr::Ident { ref_id } if &*self.hir.references[ref_id.0 as usize].name == "assert"
                            )
                        }
                        _ => false,
                    };
                    if is_assert_call {
                        self.apply_condition_narrowing(arg0.expr_id(), true, env);
                    } else if is_assert_eq && args.len() >= 2 {
                        let a_expr = args[0].expr_id();
                        let b_expr = args[1].expr_id();
                        let a_ty = self.expr_types[a_expr.0 as usize];
                        let b_ty = self.expr_types[b_expr.0 as usize];
                        if !self.store.is_nullable(b_ty)
                            && !self.store.is_gradual(b_ty)
                            && !matches!(self.store.get(b_ty), Ty::Unknown)
                            && let Some(target) = self.extract_binding_or_member(a_expr)
                        {
                            let cur = self.get_target_type(&target, env);
                            let non_null = self.store.remove_nullish(cur);
                            if !matches!(self.store.get(non_null), Ty::Never) {
                                self.set_target_type(&target, non_null, env);
                            }
                        } else if !self.store.is_nullable(a_ty)
                            && !self.store.is_gradual(a_ty)
                            && !matches!(self.store.get(a_ty), Ty::Unknown)
                            && let Some(target) = self.extract_binding_or_member(b_expr)
                        {
                            let cur = self.get_target_type(&target, env);
                            let non_null = self.store.remove_nullish(cur);
                            if !matches!(self.store.get(non_null), Ty::Never) {
                                self.set_target_type(&target, non_null, env);
                            }
                        }
                    } else {
                        let callee_ty = self.expr_types[callee.0 as usize];
                        if let Ty::Callable(c) = self.store.get(callee_ty).clone()
                            && let Some(sig) = c.call_sigs.first()
                            && let Some((pidx, pred_ty, true)) = sig.type_predicate
                            && let Some(&arg_expr) = args.get(pidx as usize)
                            && let Some(target) = self.extract_binding_or_member(arg_expr.expr_id())
                        {
                            let cur = self.get_target_type(&target, env);
                            let next = match pred_ty {
                                Some(pt) => pt,
                                None => self.store.keep_truthy(cur),
                            };
                            self.set_target_type(&target, next, env);
                        }
                    }
                }
            }
            Stmt::VarDecl { declarators, .. } => self.infer_var_decl(declarators, env),
            Stmt::Block(stmts) => self.infer_stmt_list(&stmts, env),
            Stmt::If {
                test,
                consequent,
                alternate,
            } => {
                let test_ty = self.infer_expr(test, env, None);
                self.check_misused_promise(test, test_ty);
                let pre_uninit: Vec<lyze_hir::BindingId> = self
                    .binding_states
                    .iter()
                    .filter_map(|(&b, state)| match state {
                        super::lifecycle::BindingState::UninitPlaceholder(_, decl_depth)
                            if *decl_depth == self.branch_depth
                                && matches!(
                                    self.store.get(env.get_binding(b)),
                                    Ty::Undefined | Ty::Null
                                ) =>
                        {
                            Some(b)
                        }
                        _ => None,
                    })
                    .collect();
                let mut then_env = env.clone();
                let mut else_env = env.clone();
                self.apply_condition_narrowing(test, true, &mut then_env);
                self.apply_condition_narrowing(test, false, &mut else_env);

                self.branch_depth += 1;
                self.infer_stmt(consequent, &mut then_env);
                if let Some(alt) = alternate {
                    self.infer_stmt(alt, &mut else_env);
                }
                self.branch_depth -= 1;
                *env = then_env.join(&else_env, &mut self.store);
                self.record_if_flag_implications(test, &then_env, &else_env, env);
                self.promote_after_if_join(&pre_uninit, env);
            }
            Stmt::Switch {
                discriminant,
                cases,
            } => self.infer_switch(discriminant, &cases, env),
            Stmt::While { test, body } => self.infer_while(test, body, env),
            Stmt::DoWhile { body, test } => self.infer_do_while(body, test, env),
            Stmt::For {
                init,
                test,
                update,
                body,
            } => self.infer_for(init, test, update, body, env),
            Stmt::ForIn {
                binding,
                is_decl,
                right,
                body,
            } => {
                let _ = self.infer_expr(right, env, None);
                if let Some(b) = binding {
                    if !is_decl
                        && matches!(
                            self.hir.bindings[b.0 as usize].kind,
                            lyze_hir::BindingKind::Const | lyze_hir::BindingKind::Import
                        )
                    {
                        let name = self.hir.bindings[b.0 as usize].name.clone();
                        self.emit(
                            TypeDiagCode::ConstReassign,
                            right,
                            format!("Cannot reassign constant `{name}`"),
                            None,
                        );
                    }
                    self.define_binding_both(env, b, TypeStore::STRING);
                }
                self.loop_break_envs.push(Vec::new());
                self.infer_stmt(body, env);
                let break_envs = self.loop_break_envs.pop().unwrap_or_default();
                let mut merged = env.clone();
                for b_env in break_envs {
                    merged = merged.join(&b_env, &mut self.store);
                }
                *env = merged;
            }
            Stmt::ForOf {
                binding,
                is_decl,
                right,
                is_await,
                body,
            } => {
                let r_ty = self.infer_expr(right, env, None);
                let elem_ty = if is_await {
                    self.store.async_iterable_elem_ty(r_ty)
                } else {
                    self.store.iterable_elem_ty(r_ty)
                }
                .unwrap_or(TypeStore::UNKNOWN);
                if let Some(b) = binding {
                    if !is_decl
                        && matches!(
                            self.hir.bindings[b.0 as usize].kind,
                            lyze_hir::BindingKind::Const | lyze_hir::BindingKind::Import
                        )
                    {
                        let name = self.hir.bindings[b.0 as usize].name.clone();
                        self.emit(
                            TypeDiagCode::ConstReassign,
                            right,
                            format!("Cannot reassign constant `{name}`"),
                            None,
                        );
                    }
                    self.define_binding_both(env, b, elem_ty);
                }
                self.loop_break_envs.push(Vec::new());
                self.infer_stmt(body, env);
                let break_envs = self.loop_break_envs.pop().unwrap_or_default();
                let mut merged = env.clone();
                for b_env in break_envs {
                    merged = merged.join(&b_env, &mut self.store);
                }
                *env = merged;
                if let Some(loop_b) = binding
                    && let Expr::Ident { ref_id } = self.hir.exprs[right.0 as usize]
                    && let Some(arr_b) = self.hir.references[ref_id.0 as usize].resolved
                    && matches!(self.store.get(r_ty), Ty::Array(e) if matches!(self.store.get(*e), Ty::Object(o) if o.nominal.is_none()))
                {
                    let new_elem_ty = env.get_binding(loop_b);
                    if new_elem_ty != elem_ty
                        && matches!(self.store.get(new_elem_ty), Ty::Object(o) if o.nominal.is_none())
                    {
                        let new_arr = self.store.array(new_elem_ty);
                        self.define_binding_both(env, arr_b, new_arr);
                    }
                }
            }
            Stmt::Return(expr_opt) => {
                let expected_opt = self.return_expected_stack.last().copied().flatten();
                let raw_ty = if let Some(expr_id) = expr_opt {
                    if expected_opt.is_none() {
                        self.infer_return_expr_with_tuple(expr_id, env, None)
                    } else {
                        self.infer_expr(expr_id, env, expected_opt)
                    }
                } else {
                    TypeStore::VOID
                };
                let ty = if self.in_async_fn {
                    self.store.awaited(raw_ty)
                } else {
                    raw_ty
                };
                if let Some(expected) = expected_opt
                    && !self.store.is_assignable(ty, expected)
                    && let Some(expr_id) = expr_opt
                {
                    self.emit(
                        TypeDiagCode::TypeMismatch,
                        expr_id,
                        format!(
                            "Type `{}` is not assignable to return type `{}`",
                            self.store.display(ty),
                            self.store.display(expected)
                        ),
                        None,
                    );
                }
                if let Some(frame) = self.return_stack.last_mut() {
                    frame.push(ty);
                }
                if self.in_async_fn
                    && let Some(expr_id) = expr_opt
                {
                    let rejects = self.lookup_expr_rejects(expr_id);
                    if !rejects.is_empty()
                        && let Some((frame, _)) = self.throws_stack.last_mut()
                    {
                        frame.extend(rejects);
                    }
                }
                env.terminated = true;
            }
            Stmt::Throw(expr_id) => {
                let err_ty = self.infer_expr(expr_id, env, None);
                if let Some((frame, opaque)) = self.throws_stack.last_mut() {
                    if matches!(
                        self.store.get(err_ty),
                        Ty::Unknown | Ty::Any | Ty::Dynamic(_)
                    ) {
                        *opaque = true;
                    } else {
                        frame.push(err_ty);
                    }
                }
                env.terminated = true;
            }
            Stmt::Labeled { label, body } => {
                let prev_breaks = self.labeled_break_envs.insert(label.clone(), Vec::new());
                let mut body_env = env.clone();
                self.infer_stmt(body, &mut body_env);
                let break_envs = self.labeled_break_envs.remove(&label).unwrap_or_default();
                if let Some(prev) = prev_breaks {
                    self.labeled_break_envs.insert(label, prev);
                }
                if break_envs.is_empty() {
                    *env = body_env;
                } else {
                    let mut merged = if !body_env.terminated {
                        Some(body_env)
                    } else {
                        None
                    };
                    for b_env in break_envs {
                        let mut b = b_env;
                        b.terminated = false;
                        merged = Some(match merged {
                            Some(cur) => cur.join(&b, &mut self.store),
                            None => b,
                        });
                    }
                    if let Some(m) = merged {
                        *env = m;
                    }
                }
            }
            Stmt::Break(label) => {
                if let Some(lbl) = label {
                    if let Some(breaks) = self.labeled_break_envs.get_mut(&lbl) {
                        breaks.push(env.clone());
                    }
                } else if let Some(breaks) = self.loop_break_envs.last_mut() {
                    breaks.push(env.clone());
                }
                env.terminated = true;
            }
            Stmt::Continue(_label) => {
                env.terminated = true;
            }
            Stmt::Try {
                block,
                catch_param,
                catch_body,
                finally_body,
            } => {
                let pre_try = env.clone();
                let mut try_env = env.clone();
                self.throws_stack.push((Vec::new(), false));
                if catch_body.is_some() {
                    self.in_try_catch_depth += 1;
                }
                self.infer_stmt_list(&block, &mut try_env);
                if catch_body.is_some() {
                    self.in_try_catch_depth -= 1;
                }
                let (caught_tys, has_opaque) = self.throws_stack.pop().unwrap_or_default();
                if let Some(cb) = catch_body {
                    let mut catch_env = pre_try.join_ignoring_terminated(&try_env, &mut self.store);
                    let catch_ty = if !has_opaque && !caught_tys.is_empty() {
                        self.store.union(caught_tys)
                    } else {
                        TypeStore::UNKNOWN
                    };
                    if let Some(cp) = catch_param {
                        self.define_binding_both(&mut catch_env, cp, catch_ty);
                    }
                    self.infer_stmt_list(&cb, &mut catch_env);
                    *env = try_env.join(&catch_env, &mut self.store);
                } else {
                    if let Some((outer, outer_opaque)) = self.throws_stack.last_mut() {
                        outer.extend(caught_tys);
                        *outer_opaque |= has_opaque;
                    }
                    *env = try_env;
                }
                if let Some(fb) = finally_body {
                    let pre_finally_terminated = env.terminated;
                    env.terminated = false;
                    self.infer_stmt_list(&fb, env);
                    env.terminated = pre_finally_terminated || env.terminated;
                }
            }
            Stmt::FunctionDecl(func) => {
                let jsdoc = func.name.and_then(|b| self.jsdoc_map.get(&b).copied());
                let harvested = self.harvest_fn_this_props(&func);
                if let Some(b) = func.name
                    && !harvested.is_empty()
                {
                    let nom = self.ensure_fn_prototype_nominal(b, env);
                    let mut inst_ty = self
                        .store
                        .nominal_instance_ty(nom)
                        .unwrap_or_else(|| self.store.open_object(Vec::new(), None, Some(nom)));
                    for prop in &harvested {
                        inst_ty = self.store.merge_object_prop(
                            inst_ty,
                            prop,
                            TypeStore::DYNAMIC_OPEN_PROP,
                        );
                    }
                    self.store.set_nominal_instance_ty(nom, inst_ty);
                    self.fn_ctor_bindings.insert(b);
                }
                let ty = self.infer_function(&func, env, None, jsdoc);
                if let Some(b) = func.name {
                    let final_ty = match (
                        self.store.get(env.get_binding(b)).clone(),
                        self.store.get(ty).clone(),
                    ) {
                        (Ty::Callable(old_c), Ty::Callable(mut new_c))
                            if old_c.prototype_ty.is_some() && new_c.prototype_ty.is_none() =>
                        {
                            new_c.prototype_ty = old_c.prototype_ty;
                            if new_c.nominal.is_none() {
                                new_c.nominal = old_c.nominal;
                            }
                            self.store.callable(new_c)
                        }
                        _ => ty,
                    };
                    self.define_binding_both(env, b, final_ty);
                    self.trace_event(
                        Some(b),
                        None,
                        crate::trace::FlowEventKind::Declare { kind: "function" },
                        final_ty,
                    );
                }
            }
            Stmt::ClassDecl(class) => {
                let ctor_ty = self.infer_class(&class, env);
                if let Some(b) = class.name {
                    self.define_binding_both(env, b, ctor_ty);
                    self.trace_event(
                        Some(b),
                        None,
                        crate::trace::FlowEventKind::Declare { kind: "class" },
                        ctor_ty,
                    );
                }
            }
            Stmt::ImportDecl { specifiers, .. } => {
                for spec in specifiers {
                    if !self.seeded_imports.contains(&spec.local) {
                        self.define_binding_both(env, spec.local, TypeStore::DYNAMIC_PARAM);
                    }
                    let ty = env.get_binding(spec.local);
                    self.trace_event(
                        Some(spec.local),
                        None,
                        crate::trace::FlowEventKind::Declare { kind: "import" },
                        ty,
                    );
                }
            }
            Stmt::ExportNamed { decl, .. } => {
                if let Some(d) = decl {
                    self.infer_stmt(d, env);
                }
            }
            Stmt::ExportDefault { expr, decl } => {
                if let Some(e) = expr {
                    let ty = if let Expr::Function(func) = self.hir.exprs[e.0 as usize].clone()
                        && !self.options.strict
                        && !self.suppress_diagnostics
                        && self.fn_captures_uninit_placeholder(&func)
                    {
                        let ft = self.infer_deferred_callback(e, &func, env, None, false);
                        self.record_expr(e, ft)
                    } else {
                        self.infer_expr(e, env, None)
                    };
                    self.default_export_ty = Some(ty);
                }
                if let Some(d) = decl {
                    let decl_stmt = self.hir.stmts[d.0 as usize].clone();
                    match decl_stmt {
                        Stmt::FunctionDecl(func) => {
                            let jsdoc = func.name.and_then(|b| self.jsdoc_map.get(&b).copied());
                            let ty = self.infer_function(&func, env, None, jsdoc);
                            if let Some(b) = func.name {
                                self.define_binding_both(env, b, ty);
                            }
                            self.default_export_ty = Some(ty);
                        }
                        Stmt::ClassDecl(class) => {
                            let ctor_ty = self.infer_class(&class, env);
                            if let Some(b) = class.name {
                                self.define_binding_both(env, b, ctor_ty);
                            }
                            self.default_export_ty = Some(ctor_ty);
                        }
                        _ => self.infer_stmt(d, env),
                    }
                }
            }
            Stmt::ExportAll { .. } | Stmt::Empty => {}
        }
    }

    fn infer_var_decl(&mut self, declarators: Vec<lyze_hir::VarDeclarator>, env: &mut FlowEnv) {
        for decl in declarators {
            let jsdoc = match &decl.pattern {
                Pattern::Ident(b) => self.jsdoc_map.get(b).copied(),
                _ => None,
            };
            let annotated_ty = jsdoc
                .and_then(|j| j.type_ann.as_ref())
                .map(|expr| self.eval_type(expr));

            let init_ty = if let Some(init_expr) = decl.init {
                if let Expr::Function(func) = self.hir.exprs[init_expr.0 as usize].clone() {
                    let has_sig_doc =
                        jsdoc.is_some_and(|j| !j.params.is_empty() || j.returns.is_some());
                    if !has_sig_doc
                        && !self.options.strict
                        && !self.suppress_diagnostics
                        && let Pattern::Ident(b) = decl.pattern
                        && self.fn_captures_uninit_placeholder(&func)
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
                if let Some(init_expr) = decl.init
                    && !self.store.is_assignable(init_ty, expected_ty)
                {
                    self.emit(
                        TypeDiagCode::TypeMismatch,
                        init_expr,
                        format!(
                            "Type `{}` is not assignable to `{}`",
                            self.store.display(init_ty),
                            self.store.display(expected_ty)
                        ),
                        None,
                    );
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

            if annotated_ty.is_none()
                && let (Pattern::Ident(b), Some(init_expr)) = (&decl.pattern, decl.init)
                && let Expr::Array(items) = &self.hir.exprs[init_expr.0 as usize]
                && items.is_empty()
            {
                self.empty_arr_bindings.insert(*b, Vec::new());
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

            let final_ty = self.normalize_value_ty(final_ty);
            self.bind_pattern(&decl.pattern, final_ty, env);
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
                if let Ty::Callable(c) = self.store.get(final_ty)
                    && let Some(sig) = c.call_sigs.first()
                    && sig.summary.is_some()
                {
                    self.fn_summaries.insert(*b, sig.summary.clone());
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

    fn is_ignored_promise_expr(&self, expr_id: ExprId) -> bool {
        match &self.hir.exprs[expr_id.0 as usize] {
            Expr::Unary {
                op: UnaryOp::Void, ..
            }
            | Expr::Assign { .. } => true,
            Expr::Call { callee, .. } => matches!(
                &self.hir.exprs[callee.0 as usize],
                Expr::Member { prop, .. } if &**prop == "catch"
            ),
            _ => false,
        }
    }
}
