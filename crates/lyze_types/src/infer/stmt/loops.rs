use lyze_hir::{Expr, ExprId, StmtId};

use crate::infer::{FlowEnv, InferCtx, TypeDiagCode};

impl<'a> InferCtx<'a> {
    pub(super) fn infer_switch(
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

    pub(super) fn infer_while(&mut self, test: ExprId, body: StmtId, env: &mut FlowEnv) {
        let mut loop_env = env.clone();
        let saved_suppress = self.suppress_diagnostics;

        self.suppress_diagnostics = true;
        let mut converged = false;
        let mut last_body_env = loop_env.clone();
        for _ in 0..4 {
            self.loop_break_envs.push(Vec::new());
            let _ = self.infer_expr(test, &mut loop_env, None);
            let mut body_env = loop_env.clone();
            self.apply_condition_narrowing(test, true, &mut body_env);
            self.infer_stmt(body, &mut body_env);
            let _ = self.loop_break_envs.pop();
            let next_env = self.join_loop_backedge(&loop_env, &body_env);
            last_body_env = body_env;
            if next_env.bindings == loop_env.bindings {
                converged = true;
                break;
            }
            loop_env = next_env;
        }
        if !converged {
            loop_env = self.join_loop_backedge_mode(&loop_env, &last_body_env, false);
            self.loop_break_envs.push(Vec::new());
            let _ = self.infer_expr(test, &mut loop_env, None);
            let mut body_env = loop_env.clone();
            self.apply_condition_narrowing(test, true, &mut body_env);
            self.infer_stmt(body, &mut body_env);
            let _ = self.loop_break_envs.pop();
            loop_env = self.join_loop_backedge_mode(&loop_env, &body_env, false);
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

    pub(super) fn infer_do_while(&mut self, body: StmtId, test: ExprId, env: &mut FlowEnv) {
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

    pub(super) fn infer_for(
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
        let mut converged = false;
        let mut last_body_env = loop_env.clone();
        for _ in 0..4 {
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
            last_body_env = body_env;
            if next_env.bindings == loop_env.bindings {
                converged = true;
                break;
            }
            loop_env = next_env;
        }
        if !converged {
            loop_env = self.join_loop_backedge_mode(&loop_env, &last_body_env, false);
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
            loop_env = self.join_loop_backedge_mode(&loop_env, &body_env, false);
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
}
