use std::collections::HashSet;

use lyze_hir::{Expr, ExprId, Pattern, Stmt, StmtId, UnaryOp};

use crate::builtins::lookup_member_on_type;
use crate::ty::{Ty, TypeId, TypeStore};

use super::{FlowEnv, InferCtx, TypeDiagCode};

impl<'a> InferCtx<'a> {
    pub(super) fn infer_stmt_list(&mut self, stmts: &[StmtId], env: &mut FlowEnv) {
        for &stmt_id in stmts {
            if let Stmt::FunctionDecl(func) = &self.hir.stmts[stmt_id.0 as usize]
                && let Some(b) = func.name
                && matches!(
                    self.store.get(env.get_binding(b)),
                    Ty::Unknown | Ty::Dynamic(_)
                )
            {
                let jsdoc = self.jsdoc_map.get(&b).copied();
                let sig = self.make_placeholder_fn_sig(func, jsdoc);
                let ty = self.store.intern(Ty::Function(sig));
                self.define_binding_both(env, b, ty);
            }
        }
        for &stmt_id in stmts {
            if env.terminated {
                break;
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
            }
            Stmt::VarDecl { declarators, .. } => self.infer_var_decl(declarators, env),
            Stmt::Block(stmts) => self.infer_stmt_list(&stmts, env),
            Stmt::If {
                test,
                consequent,
                alternate,
            } => {
                let _ = self.infer_expr(test, env, None);
                let mut then_env = env.clone();
                let mut else_env = env.clone();
                self.apply_condition_narrowing(test, true, &mut then_env);
                self.apply_condition_narrowing(test, false, &mut else_env);

                self.infer_stmt(consequent, &mut then_env);
                if let Some(alt) = alternate {
                    self.infer_stmt(alt, &mut else_env);
                }
                *env = then_env.join(&else_env, &mut self.store);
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
                body,
                ..
            } => {
                let r_ty = self.infer_expr(right, env, None);
                let elem_ty = match self.store.get(r_ty).clone() {
                    Ty::Array(e) => e,
                    Ty::Tuple(items) => self.store.union(items),
                    Ty::String | Ty::StringLiteral(_) => TypeStore::STRING,
                    Ty::Set(v) => v,
                    Ty::Any | Ty::Dynamic(_) | Ty::Error => r_ty,
                    _ => TypeStore::UNKNOWN,
                };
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
            }
            Stmt::Return(expr_opt) => {
                let expected_opt = self.return_expected_stack.last().copied().flatten();
                let ty = if let Some(expr_id) = expr_opt {
                    self.infer_expr(expr_id, env, expected_opt)
                } else {
                    TypeStore::VOID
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
            Stmt::Break => {
                if let Some(breaks) = self.loop_break_envs.last_mut() {
                    breaks.push(env.clone());
                }
                env.terminated = true;
            }
            Stmt::Continue => {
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
                    let nom = self.ensure_fn_prototype_nominal(b);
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
                    self.define_binding_both(env, b, ty);
                    self.trace_event(
                        Some(b),
                        None,
                        crate::trace::FlowEventKind::Declare { kind: "function" },
                        ty,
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
                    let ty = self.infer_expr(e, env, None);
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
                if let Some(j) = jsdoc
                    && (!j.params.is_empty() || j.returns.is_some())
                    && let Expr::Function(func) = self.hir.exprs[init_expr.0 as usize].clone()
                {
                    let fn_ty = self.infer_function(&func, env, None, Some(j));
                    self.expr_types[init_expr.0 as usize] = fn_ty;
                    fn_ty
                } else {
                    let raw = self.infer_expr(init_expr, env, None);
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
                            && obj.index_signature.is_none()
                            && obj.nominal.is_none()
                            && obj.call_sig.is_none()
                            && obj.ctor_sig.is_none()
                );
                let init_is_more_specific = matches!(
                    self.store.get(init_ty),
                    Ty::Object(obj) if !obj.properties.is_empty()
                        || obj.index_signature.is_some()
                        || obj.nominal.is_some()
                        || obj.call_sig.is_some()
                        || obj.ctor_sig.is_some()
                ) || matches!(
                    self.store.get(init_ty),
                    Ty::Array(_) | Ty::Tuple(_) | Ty::Function(_) | Ty::Map(_, _) | Ty::Set(_)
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
                && let Expr::Array(items) = &self.hir.exprs[init_expr.0 as usize]
                && items.is_empty()
            {
                self.empty_arr_bindings.insert(*b, Vec::new());
            }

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
                && self.hir.bindings[b.0 as usize].scope == lyze_hir::ScopeId(0)
                && annotated_ty.is_none()
                && matches!(self.store.get(init_ty), Ty::Undefined | Ty::Null)
            {
                self.uninit_or_placeholder_bindings.insert(*b);
            }
            if let (Pattern::Ident(b), Some(init_expr)) = (&decl.pattern, decl.init) {
                if let Some((pid, fact)) = self.pending_expr_fact.take()
                    && pid == init_expr
                {
                    let alloc = env.heap.alloc(fact);
                    env.heap.set_binding_alloc(*b, Some(alloc));
                } else if let Some(src_alloc) = self.expr_alloc_id(init_expr, env) {
                    env.heap.set_binding_alloc(*b, Some(src_alloc));
                } else if matches!(self.store.get(final_ty), Ty::Array(_)) {
                    let alloc = env.heap.alloc(crate::heap::HeapFact::Array(
                        crate::heap::ArrayFact::unknown(),
                    ));
                    env.heap.set_binding_alloc(*b, Some(alloc));
                } else if matches!(self.store.get(final_ty), Ty::Map(_, _)) {
                    let alloc = env.heap.alloc(crate::heap::HeapFact::Collection(
                        crate::heap::CollectionFact::new_map(),
                    ));
                    env.heap.set_binding_alloc(*b, Some(alloc));
                } else if matches!(self.store.get(final_ty), Ty::Set(_)) {
                    let alloc = env.heap.alloc(crate::heap::HeapFact::Collection(
                        crate::heap::CollectionFact::new_set(),
                    ));
                    env.heap.set_binding_alloc(*b, Some(alloc));
                }
                if let Ty::Function(sig) = self.store.get(final_ty)
                    && sig.summary.is_some()
                {
                    self.fn_summaries.insert(*b, sig.summary.clone());
                }
                let rejects = self.lookup_expr_rejects(init_expr);
                if !rejects.is_empty() {
                    self.binding_rejects.insert(*b, rejects);
                }
                self.capture_predicate_alias(*b, init_expr, env);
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

    fn infer_switch(
        &mut self,
        discriminant: ExprId,
        cases: &[lyze_hir::SwitchCase],
        env: &mut FlowEnv,
    ) {
        let disc_ty = self.infer_expr(discriminant, env, None);
        let disc_target = self.extract_binding_or_member(discriminant);
        let mut covered_lits = Vec::new();
        let mut has_default = false;
        let mut fallthrough_env: Option<FlowEnv> = None;

        self.loop_break_envs.push(Vec::new());

        for case in cases {
            let mut case_env = env.clone();
            if let Some(test_expr) = case.test {
                let test_ty = self.infer_expr(test_expr, &mut case_env, None);
                if self.store.is_disjoint(disc_ty, test_ty) {
                    self.emit(
                        TypeDiagCode::ImpossibleComparison,
                        test_expr,
                        format!(
                            "Switch case of type `{}` can never match `{}`",
                            self.store.display(test_ty),
                            self.store.display(disc_ty)
                        ),
                        None,
                    );
                }
                if let Some(target) = &disc_target {
                    self.apply_equality_narrowing(target, test_ty, true, &mut case_env);
                }
                covered_lits.push(test_ty);
            } else {
                has_default = true;
                if let Some(target) = &disc_target {
                    for &cov in &covered_lits {
                        self.apply_equality_narrowing(target, cov, false, &mut case_env);
                    }
                }
            }
            if let Some(ft) = fallthrough_env.take() {
                case_env = ft.join(&case_env, &mut self.store);
            }
            self.infer_stmt_list(&case.stmts, &mut case_env);
            if !case_env.terminated {
                fallthrough_env = Some(case_env);
            }
        }

        let break_envs = self.loop_break_envs.pop().unwrap_or_default();
        let mut exit_envs = break_envs;
        if let Some(ft) = fallthrough_env {
            exit_envs.push(ft);
        }
        if !has_default {
            exit_envs.push(env.clone());
        }
        if let Some(first) = exit_envs.first().cloned() {
            let mut merged = first;
            for b_env in exit_envs.into_iter().skip(1) {
                merged = merged.join(&b_env, &mut self.store);
            }
            *env = merged;
        }
    }

    fn infer_while(&mut self, test: ExprId, body: StmtId, env: &mut FlowEnv) {
        let mut loop_env = env.clone();
        let saved_suppress = self.suppress_diagnostics;

        self.suppress_diagnostics = true;
        for _ in 0..3 {
            self.loop_break_envs.push(Vec::new());
            let _ = self.infer_expr(test, &mut loop_env, None);
            let mut body_env = loop_env.clone();
            self.apply_condition_narrowing(test, true, &mut body_env);
            self.infer_stmt(body, &mut body_env);
            let _ = self.loop_break_envs.pop();
            let next_env = self.join_loop_backedge(&loop_env, &body_env);
            if next_env.bindings == loop_env.bindings {
                break;
            }
            loop_env = next_env;
        }

        self.suppress_diagnostics = saved_suppress;
        self.loop_break_envs.push(Vec::new());
        let _ = self.infer_expr(test, &mut loop_env, None);
        let mut body_env = loop_env.clone();
        self.apply_condition_narrowing(test, true, &mut body_env);
        self.infer_stmt(body, &mut body_env);
        let break_envs = self.loop_break_envs.pop().unwrap_or_default();
        loop_env = self.join_loop_backedge(&loop_env, &body_env);

        let is_infinite = matches!(self.hir.exprs[test.0 as usize], Expr::Bool(true));
        if is_infinite {
            loop_env.terminated = true;
        } else {
            self.apply_condition_narrowing(test, false, &mut loop_env);
        }
        for b_env in break_envs {
            loop_env = loop_env.join(&b_env, &mut self.store);
        }
        *env = loop_env;
    }

    fn infer_do_while(&mut self, body: StmtId, test: ExprId, env: &mut FlowEnv) {
        let mut loop_env = env.clone();
        let saved_suppress = self.suppress_diagnostics;

        self.suppress_diagnostics = true;
        self.loop_break_envs.push(Vec::new());
        self.infer_stmt(body, &mut loop_env);
        let _ = self.infer_expr(test, &mut loop_env, None);
        let _ = self.loop_break_envs.pop();
        loop_env = self.join_loop_backedge(env, &loop_env);

        self.suppress_diagnostics = saved_suppress;
        self.loop_break_envs.push(Vec::new());
        self.infer_stmt(body, &mut loop_env);
        let _ = self.infer_expr(test, &mut loop_env, None);
        let break_envs = self.loop_break_envs.pop().unwrap_or_default();

        let is_infinite = matches!(self.hir.exprs[test.0 as usize], Expr::Bool(true));
        if is_infinite {
            loop_env.terminated = true;
        } else {
            self.apply_condition_narrowing(test, false, &mut loop_env);
        }
        for b_env in break_envs {
            loop_env = loop_env.join(&b_env, &mut self.store);
        }
        *env = loop_env;
    }

    fn infer_for(
        &mut self,
        init: Option<StmtId>,
        test: Option<ExprId>,
        update: Option<ExprId>,
        body: StmtId,
        env: &mut FlowEnv,
    ) {
        if let Some(init_stmt) = init {
            self.infer_stmt(init_stmt, env);
        }
        let mut loop_env = env.clone();
        let saved_suppress = self.suppress_diagnostics;

        let for_let_bindings = self.collect_for_let_bindings(init);
        let for_var_bindings = self.collect_for_var_bindings(init);
        let prev_loop_vars_len = self.active_loop_vars.len();
        for &b in &for_let_bindings {
            self.active_loop_vars.push((b, true));
        }
        for &b in &for_var_bindings {
            self.active_loop_vars.push((b, false));
        }

        self.suppress_diagnostics = true;
        for _ in 0..3 {
            self.loop_break_envs.push(Vec::new());
            if let Some(t) = test {
                let _ = self.infer_expr(t, &mut loop_env, None);
            }
            let mut body_env = loop_env.clone();
            if let Some(t) = test {
                self.apply_condition_narrowing(t, true, &mut body_env);
            }
            self.infer_stmt(body, &mut body_env);
            if let Some(u) = update {
                let prev_flag = self.in_for_let_update;
                self.in_for_let_update = !for_let_bindings.is_empty();
                let _ = self.infer_expr(u, &mut body_env, None);
                self.in_for_let_update = prev_flag;
            }
            let _ = self.loop_break_envs.pop();
            let next_env = self.join_loop_backedge(&loop_env, &body_env);
            if next_env.bindings == loop_env.bindings {
                break;
            }
            loop_env = next_env;
        }

        self.suppress_diagnostics = saved_suppress;
        self.loop_break_envs.push(Vec::new());
        if let Some(t) = test {
            let _ = self.infer_expr(t, &mut loop_env, None);
        }
        let mut body_env = loop_env.clone();
        if let Some(t) = test {
            self.apply_condition_narrowing(t, true, &mut body_env);
        }
        self.infer_stmt(body, &mut body_env);
        if let Some(u) = update {
            let prev_flag = self.in_for_let_update;
            self.in_for_let_update = !for_let_bindings.is_empty();
            let _ = self.infer_expr(u, &mut body_env, None);
            self.in_for_let_update = prev_flag;
        }
        let break_envs = self.loop_break_envs.pop().unwrap_or_default();
        self.active_loop_vars.truncate(prev_loop_vars_len);
        loop_env = self.join_loop_backedge(&loop_env, &body_env);

        let is_infinite =
            test.is_none_or(|t| matches!(self.hir.exprs[t.0 as usize], Expr::Bool(true)));
        if is_infinite {
            loop_env.terminated = true;
        } else if let Some(t) = test {
            self.apply_condition_narrowing(t, false, &mut loop_env);
        }
        for b_env in break_envs {
            loop_env = loop_env.join(&b_env, &mut self.store);
        }
        *env = loop_env;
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

    pub(super) fn bind_pattern(&mut self, pattern: &Pattern, ty: TypeId, env: &mut FlowEnv) {
        match pattern {
            Pattern::Ident(b) => {
                self.define_binding_both(env, *b, ty);
            }
            Pattern::Object { props, rest } => {
                let mut excluded: HashSet<&str> = HashSet::new();
                for (key, sub_pat, default_expr) in props {
                    excluded.insert(key.as_ref());
                    let mut prop_ty = lookup_member_on_type(&mut self.store, ty, key)
                        .unwrap_or(TypeStore::UNKNOWN);
                    if let Some(def) = default_expr {
                        let def_ty = self.infer_expr(*def, env, None);
                        let stripped = self.store.remove_undefined(prop_ty);
                        let widened_def = self.store.widen_union_literals(def_ty);
                        prop_ty = self.store.union([stripped, widened_def]);
                    }
                    self.bind_pattern(sub_pat, prop_ty, env);
                }
                if let Some(rest_pat) = rest {
                    let rest_ty = match self.store.get(ty).clone() {
                        Ty::Object(obj) => {
                            let rem = obj
                                .properties
                                .into_iter()
                                .filter(|p| !excluded.contains(p.name.as_ref()))
                                .collect();
                            self.store.object_full(rem, obj.index_signature, None)
                        }
                        Ty::Any | Ty::Dynamic(_) | Ty::Error => ty,
                        _ => self
                            .store
                            .object_full(vec![], Some(TypeStore::UNKNOWN), None),
                    };
                    self.bind_pattern(rest_pat, rest_ty, env);
                }
            }
            Pattern::Array { elements, rest } => {
                for (i, (sub_pat_opt, default_expr)) in elements.iter().enumerate() {
                    let mut elem_ty = match self.store.get(ty).clone() {
                        Ty::Tuple(elems) => elems.get(i).copied().unwrap_or(TypeStore::UNDEFINED),
                        Ty::Array(e) => e,
                        Ty::Any | Ty::Dynamic(_) | Ty::Error => ty,
                        _ => TypeStore::UNKNOWN,
                    };
                    if let Some(def) = default_expr {
                        let def_ty = self.infer_expr(*def, env, None);
                        let stripped = self.store.remove_undefined(elem_ty);
                        let widened_def = self.store.widen_union_literals(def_ty);
                        elem_ty = self.store.union([stripped, widened_def]);
                    }
                    if let Some(sub_pat) = sub_pat_opt {
                        self.bind_pattern(sub_pat, elem_ty, env);
                    }
                }
                if let Some(rest_pat) = rest {
                    let rest_elem = match self.store.get(ty).clone() {
                        Ty::Tuple(elems) => {
                            let tail: Vec<TypeId> =
                                elems.into_iter().skip(elements.len()).collect();
                            if tail.is_empty() {
                                TypeStore::NEVER
                            } else {
                                self.store.union(tail)
                            }
                        }
                        Ty::Array(e) => e,
                        Ty::String | Ty::StringLiteral(_) => TypeStore::STRING,
                        Ty::Any | Ty::Dynamic(_) | Ty::Error => ty,
                        _ => TypeStore::UNKNOWN,
                    };
                    let rest_arr = self.store.array(rest_elem);
                    self.bind_pattern(rest_pat, rest_arr, env);
                }
            }
            Pattern::Other => {}
        }
    }
}
