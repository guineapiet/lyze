mod decl;
mod loops;
mod pat;

use lyze_hir::{Expr, ExprId, Stmt, StmtId, UnaryOp};

use crate::ty::{Ty, TypeStore};

use super::{FlowEnv, InferCtx, TypeDiagCode};

impl<'a> InferCtx<'a> {
    pub(super) fn check_misused_promise(&mut self, test: ExprId, test_ty: crate::ty::TypeId) {
        if matches!(self.store.get(test_ty), Ty::Promise(_))
            && !matches!(self.hir.exprs[test.0 as usize], Expr::Await(_))
            && !self.is_oob_undef_expr(test)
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
                        if let (
                            Expr::Member {
                                object: ao,
                                prop: ap,
                                ..
                            },
                            Expr::Member {
                                object: bo,
                                prop: bp,
                                ..
                            },
                        ) = (
                            self.hir.exprs[a_expr.0 as usize].clone(),
                            self.hir.exprs[b_expr.0 as usize].clone(),
                        ) && ap.as_ref() == "length"
                            && bp.as_ref() == "length"
                            && let (Some(ap_path), Some(bp_path)) =
                                (self.extract_access_path(ao), self.extract_access_path(bo))
                        {
                            env.record_len_equiv(ap_path, bp_path);
                        } else if !self.options.certified
                            && let Some((len_path, k)) = self
                                .extract_const_len_eq(a_expr, b_expr)
                                .or_else(|| self.extract_const_len_eq(b_expr, a_expr))
                        {
                            env.narrow_path(len_path, self.store.number_lit(k.to_bits()));
                        } else if let Some(target) = self.extract_binding_or_member(a_expr)
                            && self.is_unit_type(b_ty)
                            && !self.store.is_nullable(b_ty)
                        {
                            self.apply_equality_narrowing(&target, b_ty, true, env);
                        } else if let Some(target) = self.extract_binding_or_member(b_expr)
                            && self.is_unit_type(a_ty)
                            && !self.store.is_nullable(a_ty)
                        {
                            self.apply_equality_narrowing(&target, a_ty, true, env);
                        }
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
                                Some(pt) => {
                                    let pt = self.store.substitute_type_params(pt, &[]);
                                    let met = self.store.meet(cur, pt);
                                    if met == TypeStore::NEVER { pt } else { met }
                                }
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
                self.probe_eval_depth += 1;
                let test_ty = self.infer_expr(test, env, None);
                self.probe_eval_depth -= 1;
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

                let pre_ret_len = self.return_stack.last().map_or(0, Vec::len);
                let at_top = !self.suppress_diagnostics
                    && self.cond_eval_depth == 0
                    && self.in_try_catch_depth == 0;
                self.branch_depth += 1;
                self.cond_eval_depth += 1;
                self.infer_stmt(consequent, &mut then_env);
                if let Some(alt) = alternate {
                    self.infer_stmt(alt, &mut else_env);
                }
                self.cond_eval_depth -= 1;
                self.branch_depth -= 1;
                if alternate.is_none() && at_top && then_env.terminated {
                    self.note_if_nullish_early_return(test, pre_ret_len, env);
                }
                *env = then_env.join(&else_env, &mut self.store);
                self.record_if_flag_implications(test, &then_env, &else_env, env);
                self.promote_after_if_join(&pre_uninit, env);
            }
            Stmt::Switch {
                discriminant,
                cases,
            } => self.infer_switch(discriminant, &cases, env),
            Stmt::While { test, body } => self.infer_while(stmt_id, test, body, env),
            Stmt::DoWhile { body, test } => self.infer_do_while(stmt_id, body, test, env),
            Stmt::For {
                init,
                test,
                update,
                body,
            } => self.infer_for(stmt_id, init, test, update, body, env),
            Stmt::ForIn {
                binding,
                pattern,
                is_decl,
                right,
                body,
            } => {
                let _ = self.infer_expr(right, env, None);
                if let Some(pat) = pattern {
                    self.bind_pattern(&pat, TypeStore::STRING, env);
                } else if let Some(b) = binding {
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
                self.cond_eval_depth += 1;
                self.infer_stmt(body, env);
                self.cond_eval_depth -= 1;
                let break_envs = self.loop_break_envs.pop().unwrap_or_default();
                let mut merged = env.clone();
                for b_env in break_envs {
                    merged = merged.join(&b_env, &mut self.store);
                }
                *env = merged;
            }
            Stmt::ForOf {
                binding,
                pattern,
                is_decl,
                right,
                is_await,
                body,
            } => {
                let r_ty = self.infer_expr(right, env, None);
                if matches!(
                    self.store.get(r_ty),
                    Ty::Number
                        | Ty::NumberLiteral(_)
                        | Ty::RefinedNumber(_)
                        | Ty::Boolean
                        | Ty::BoolLiteral(_)
                        | Ty::BigInt
                        | Ty::RefinedBigInt(_)
                        | Ty::Symbol
                        | Ty::RefinedSymbol(_)
                        | Ty::Null
                        | Ty::Undefined
                        | Ty::Void
                ) {
                    let prefix = if is_await { "async " } else { "" };
                    self.emit(
                        TypeDiagCode::TypeMismatch,
                        right,
                        format!(
                            "Type `{}` is not {prefix}iterable",
                            self.store.display(r_ty)
                        ),
                        None,
                    );
                }
                let elem_ty = if is_await {
                    self.store.async_iterable_elem_ty(r_ty)
                } else {
                    self.store.iterable_elem_ty(r_ty)
                }
                .unwrap_or(TypeStore::UNKNOWN);
                if let Some(b) = binding
                    && let Some(dom_matches) = self.expr_html_dom_scope(right)
                {
                    self.binding_html_dom_matches.insert(b, dom_matches);
                }
                let chain_elem_opt = self.upgrade_chain_for_of_bindings(right, is_await, env);
                let eff_elem_ty = chain_elem_opt.unwrap_or(elem_ty);
                if let Some(ref pat) = pattern {
                    self.bind_pattern(pat, eff_elem_ty, env);
                } else if let Some(b) = binding {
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
                    self.define_binding_both(env, b, eff_elem_ty);
                }
                let loop_param_b = if chain_elem_opt.is_some() {
                    None
                } else {
                    self.begin_for_of_param_demand(right, binding, pattern.as_ref(), is_await, env)
                };
                self.loop_break_envs.push(Vec::new());
                if loop_param_b.is_some() {
                    self.infer_stmt(body, env);
                } else {
                    self.cond_eval_depth += 1;
                    self.infer_stmt(body, env);
                    self.cond_eval_depth -= 1;
                }
                if let Some(pb) = loop_param_b {
                    self.finish_for_of_param_demand(pb, is_await, env);
                }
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
                        self.eagerly_infer_fn_idents_in_literal(expr_id, env);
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
                    && let Some(expr_id) = expr_opt
                {
                    self.record_chain_demand(expr_id, expected, false, env);
                    self.check_certified_downcast_in_env(
                        expr_id,
                        ty,
                        expected,
                        "return statement",
                        env,
                    );
                    let (is_ok, disp_src) = match self.is_assignable_with_summary(ty, expected) {
                        Ok(ok) => (ok, ty),
                        Err(refined) => (false, refined),
                    };
                    if !is_ok {
                        self.emit(
                            TypeDiagCode::TypeMismatch,
                            expr_id,
                            format!(
                                "Type `{}` is not assignable to return type `{}`",
                                self.store.display(disp_src),
                                self.store.display(expected)
                            ),
                            None,
                        );
                    }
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
                let mut may_throw_env = pre_try.clone();
                self.throws_stack.push((Vec::new(), false));
                if catch_body.is_some() {
                    self.in_try_catch_depth += 1;
                }
                for &s in &block {
                    if try_env.terminated {
                        break;
                    }
                    self.infer_stmt(s, &mut try_env);
                    may_throw_env =
                        may_throw_env.join_ignoring_terminated(&try_env, &mut self.store);
                }
                if catch_body.is_some() {
                    self.in_try_catch_depth -= 1;
                }
                let (caught_tys, has_opaque) = self.throws_stack.pop().unwrap_or_default();
                if let Some(cb) = catch_body {
                    let mut catch_env =
                        pre_try.join_ignoring_terminated(&may_throw_env, &mut self.store);
                    self.record_try_catch_certificate(
                        stmt_id,
                        &pre_try,
                        &may_throw_env,
                        &catch_env,
                    );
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
                let mut pushed_ctor = false;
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
                    self.this_stack.push(inst_ty);
                    self.current_class_nominal.push(nom);
                    pushed_ctor = true;
                }
                let ty = self.infer_function(&func, env, None, jsdoc);
                if pushed_ctor {
                    self.current_class_nominal.pop();
                    self.this_stack.pop();
                }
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

    fn is_ignored_promise_expr(&self, expr_id: ExprId) -> bool {
        match &self.hir.exprs[expr_id.0 as usize] {
            Expr::Unary {
                op: UnaryOp::Void, ..
            }
            | Expr::Assign { .. } => true,
            Expr::Call { callee, args, .. } => match &self.hir.exprs[callee.0 as usize] {
                Expr::Member { prop, .. } if &**prop == "catch" => true,
                Expr::Member { prop, .. } if &**prop == "then" && args.len() >= 2 => {
                    let on_rej = &self.hir.exprs[args[1].expr_id().0 as usize];
                    !matches!(on_rej, Expr::Null)
                        && !matches!(
                            on_rej,
                            Expr::Ident { ref_id }
                                if self.hir.references[ref_id.0 as usize].name.as_ref()
                                    == "undefined"
                        )
                }
                _ => false,
            },
            _ => false,
        }
    }
}
