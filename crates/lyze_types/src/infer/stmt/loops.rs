use lyze_hir::{BindingId, Expr, ExprId, StmtId};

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
        self.cond_eval_depth += 1;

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

        self.cond_eval_depth -= 1;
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
        } else {
            env.terminated = true;
        }
    }

    fn collect_binding_assign_edges(
        &self,
        sid: StmtId,
        edges: &mut Vec<(BindingId, BindingId)>,
        written: &mut Vec<BindingId>,
    ) {
        match &self.hir.stmts[sid.0 as usize] {
            lyze_hir::Stmt::Block(ss) => {
                for &s in ss {
                    self.collect_binding_assign_edges(s, edges, written);
                }
            }
            lyze_hir::Stmt::If {
                consequent,
                alternate,
                ..
            } => {
                self.collect_binding_assign_edges(*consequent, edges, written);
                if let Some(a) = alternate {
                    self.collect_binding_assign_edges(*a, edges, written);
                }
            }
            lyze_hir::Stmt::While { body, .. }
            | lyze_hir::Stmt::DoWhile { body, .. }
            | lyze_hir::Stmt::For { body, .. }
            | lyze_hir::Stmt::ForIn { body, .. }
            | lyze_hir::Stmt::ForOf { body, .. }
            | lyze_hir::Stmt::Labeled { body, .. } => {
                self.collect_binding_assign_edges(*body, edges, written);
            }
            lyze_hir::Stmt::Expr(eid) => {
                if let Expr::Assign {
                    target:
                        lyze_hir::AssignTarget::Binding {
                            binding: Some(dst), ..
                        },
                    value,
                    ..
                } = &self.hir.exprs[eid.0 as usize]
                {
                    written.push(*dst);
                    if let Expr::Ident { ref_id } = &self.hir.exprs[value.0 as usize]
                        && let Some(src) = self.hir.references[ref_id.0 as usize].resolved
                    {
                        edges.push((*dst, src));
                    }
                }
            }
            _ => {}
        }
    }

    fn widen_unconverged_loop_env(&mut self, body: StmtId, prev: &FlowEnv, loop_env: &mut FlowEnv) {
        let mut edges = Vec::new();
        let mut written = Vec::new();
        self.collect_binding_assign_edges(body, &mut edges, &mut written);
        let len = loop_env.bindings.len().min(prev.bindings.len());
        for i in 0..len {
            let cur = loop_env.bindings[i];
            if prev.bindings[i] != cur {
                let is_non_neg_int = |store: &crate::ty::TypeStore, ty: crate::ty::TypeId| {
                    store.as_num_domain(ty).is_some_and(|nd| {
                        nd.is_int
                            && nd.nan == crate::domain::NanState::Absent
                            && nd.min_bound().is_some_and(|b| match b.val {
                                crate::domain::BoundVal::Finite(bits) => {
                                    f64::from_bits(bits) >= 0.0
                                }
                                _ => false,
                            })
                    })
                };
                let widened = match self.store.get(cur) {
                    crate::ty::Ty::NumberLiteral(_) | crate::ty::Ty::RefinedNumber(_) => {
                        if !self.options.certified
                            && is_non_neg_int(&self.store, prev.bindings[i])
                            && is_non_neg_int(&self.store, cur)
                        {
                            self.store
                                .refined_number(crate::domain::NumDomain::non_negative_int())
                        } else {
                            crate::ty::TypeStore::NUMBER
                        }
                    }
                    crate::ty::Ty::StringLiteral(_) | crate::ty::Ty::RefinedString(_) => {
                        crate::ty::TypeStore::STRING
                    }
                    crate::ty::Ty::RefinedBigInt(_) => crate::ty::TypeStore::BIGINT,
                    crate::ty::Ty::BoolLiteral(_) => crate::ty::TypeStore::BOOLEAN,
                    _ => cur,
                };
                if let Some(&upper) = self.base_binding_types.get(i) {
                    if !self.options.certified
                        && upper == crate::ty::TypeStore::NUMBER
                        && is_non_neg_int(&self.store, widened)
                    {
                        loop_env.bindings[i] = widened;
                    } else {
                        loop_env.bindings[i] = self.store.union([widened, upper]);
                    }
                } else {
                    loop_env.bindings[i] = widened;
                }
            }
        }
        if !edges.is_empty() {
            for _ in 0..edges.len() {
                let mut changed = false;
                for &(dst, src) in &edges {
                    let di = dst.0 as usize;
                    let si = src.0 as usize;
                    if di < loop_env.bindings.len() && si < loop_env.bindings.len() {
                        let d_ty = loop_env.bindings[di];
                        let s_ty = loop_env.bindings[si];
                        let u = self.store.union([d_ty, s_ty]);
                        if u != d_ty {
                            loop_env.bindings[di] = u;
                            changed = true;
                        }
                    }
                }
                if !changed {
                    break;
                }
            }
        }
        loop_env
            .path_narrowings
            .retain(|k, v| prev.path_narrowings.get(k) == Some(v));
        loop_env
            .map_has_facts
            .retain(|fact| prev.map_has_facts.contains(fact));
        loop_env
            .regex_last_index_set
            .retain(|b| prev.regex_last_index_set.contains(b));
        if !std::sync::Arc::ptr_eq(&prev.heap, &loop_env.heap) && prev.heap != loop_env.heap {
            let heap = loop_env.heap_mut();
            let flen = heap.facts.len().min(prev.heap.facts.len());
            for i in 0..flen {
                if prev.heap.facts[i] != heap.facts[i] {
                    heap.facts[i] = None;
                }
            }
            for slot in heap.facts.iter_mut().skip(flen) {
                *slot = None;
            }
        }
    }

    fn drop_non_inductive_facts(
        &self,
        header_env: &FlowEnv,
        body_env: &FlowEnv,
        loop_env: &mut FlowEnv,
    ) -> bool {
        let mut changed = false;
        let orig_paths = loop_env.path_narrowings.len();
        loop_env.path_narrowings.retain(|k, _| {
            !matches!(
                (
                    header_env.path_narrowings.get(k),
                    body_env.path_narrowings.get(k)
                ),
                (Some(_), None)
            )
        });
        if loop_env.path_narrowings.len() != orig_paths {
            changed = true;
        }
        let flen = header_env.heap.facts.len().min(loop_env.heap.facts.len());
        let mut drop_allocs = Vec::new();
        for i in 0..flen {
            let hdr_nonempty = matches!(
                header_env.heap.facts.get(i),
                Some(Some(crate::heap::HeapFact::Array(a)))
                    if a.dense && a.min_len().is_some_and(|l| l >= 1.0)
            );
            let back_nonempty = matches!(
                body_env.heap.facts.get(i),
                Some(Some(crate::heap::HeapFact::Array(a)))
                    if a.dense && a.min_len().is_some_and(|l| l >= 1.0)
            );
            if hdr_nonempty && !back_nonempty {
                drop_allocs.push(i);
            }
        }
        if !drop_allocs.is_empty() {
            let heap = loop_env.heap_mut();
            for i in drop_allocs {
                if let Some(Some(crate::heap::HeapFact::Array(a))) = heap.facts.get_mut(i) {
                    a.len = crate::domain::NumDomain::non_negative_int();
                    changed = true;
                }
            }
        }
        changed
    }

    fn widen_non_inductive_bindings(
        &mut self,
        header_env: &FlowEnv,
        body_env: &FlowEnv,
        loop_env: &mut FlowEnv,
    ) -> bool {
        let len = header_env
            .bindings
            .len()
            .min(body_env.bindings.len())
            .min(loop_env.bindings.len());
        let mut changed = false;
        for i in 0..len {
            let hdr_ty = header_env.bindings[i];
            let back_ty = body_env.bindings[i];
            if hdr_ty == crate::ty::TypeStore::UNKNOWN || back_ty == hdr_ty {
                continue;
            }
            if matches!(
                self.store.get(back_ty),
                crate::ty::Ty::Never
                    | crate::ty::Ty::Any
                    | crate::ty::Ty::Dynamic(_)
                    | crate::ty::Ty::Error
            ) || matches!(
                self.store.get(hdr_ty),
                crate::ty::Ty::Unknown
                    | crate::ty::Ty::Any
                    | crate::ty::Ty::Dynamic(_)
                    | crate::ty::Ty::Error
            ) {
                continue;
            }
            if !self.store.is_assignable(back_ty, hdr_ty) {
                let widened = self.store.union([hdr_ty, back_ty]);
                if widened != hdr_ty && self.store.is_assignable(back_ty, widened) {
                    loop_env.bindings[i] = widened;
                } else {
                    loop_env.bindings[i] = crate::ty::TypeStore::UNKNOWN;
                }
                changed = true;
            }
        }
        changed
    }

    pub(super) fn infer_while(
        &mut self,
        stmt_id: StmtId,
        test: ExprId,
        body: StmtId,
        env: &mut FlowEnv,
    ) {
        let entry_env = self.wants_proof_cert().then(|| env.clone());
        let mut loop_env = env.clone();
        let mut prev_loop_env = loop_env.clone();
        let mut converged = false;
        let saved_suppress = self.suppress_diagnostics;
        let saved_write_len = self.write_log.len();
        let saved_heap_mut_len = self.heap_mut_log.len();

        self.suppress_diagnostics = true;
        let max_iters = match self.loop_break_envs.len() {
            0 => 6,
            1 => 3,
            _ => 2,
        };
        for iter in 0..max_iters {
            self.loop_break_envs.push(Vec::new());
            let mut test_env = loop_env.clone();
            let _ = self.infer_expr(test, &mut test_env, None);
            let mut body_env = test_env;
            self.apply_condition_narrowing(test, true, &mut body_env);
            self.infer_stmt(body, &mut body_env);
            let _ = self.loop_break_envs.pop();
            let next_env = self.join_loop_backedge_mode(&loop_env, &body_env, iter < 2);
            converged = next_env.same_flow_state(&loop_env);
            prev_loop_env = loop_env;
            loop_env = next_env;
            if converged {
                break;
            }
        }
        if !converged {
            self.widen_unconverged_loop_env(body, &prev_loop_env, &mut loop_env);
        }
        self.write_log.truncate(saved_write_len);
        self.heap_mut_log.truncate(saved_heap_mut_len);

        self.suppress_diagnostics = saved_suppress;
        let mut header_env = self.wants_proof_cert().then(|| loop_env.clone());
        let saved_diag_len = self.diagnostics.len();
        let saved_hatches_len = self.escape_hatches_len();
        let mut body_env = loop_env.clone();
        let mut break_envs = Vec::new();
        let is_always_false = matches!(self.hir.exprs[test.0 as usize], Expr::Bool(false));
        for retry in 0..4 {
            if retry > 0 {
                self.diagnostics.truncate(saved_diag_len);
                self.truncate_escape_hatches(saved_hatches_len);
                loop_env = header_env.clone().unwrap_or_else(|| loop_env.clone());
            }
            self.loop_break_envs.push(Vec::new());
            self.probe_eval_depth += 1;
            let test_ty = self.infer_expr(test, &mut loop_env, None);
            self.probe_eval_depth -= 1;
            self.check_misused_promise(test, test_ty);
            body_env = loop_env.clone();
            self.apply_condition_narrowing(test, true, &mut body_env);
            self.cond_eval_depth += 1;
            self.infer_stmt(body, &mut body_env);
            self.cond_eval_depth -= 1;
            let popped = self.loop_break_envs.pop().unwrap_or_default();
            if retry < 3
                && !body_env.terminated
                && !is_always_false
                && let Some(hdr) = header_env.as_ref()
            {
                let mut next_hdr = hdr.clone();
                let mut changed = self.drop_non_inductive_facts(hdr, &body_env, &mut next_hdr);
                if self.wants_proof_cert()
                    && self.widen_non_inductive_bindings(hdr, &body_env, &mut next_hdr)
                {
                    changed = true;
                }
                if changed {
                    header_env = Some(next_hdr);
                    continue;
                }
            }
            break_envs = popped;
            break;
        }
        if let (Some(entry), Some(mut header)) = (entry_env.as_ref(), header_env) {
            if !body_env.terminated && !is_always_false {
                let mut next_hdr = header.clone();
                if self.widen_non_inductive_bindings(&header, &body_env, &mut next_hdr) {
                    header = next_hdr;
                }
            }
            self.record_loop_certificate(
                stmt_id,
                entry,
                &header,
                &body_env,
                !body_env.terminated && !is_always_false,
            );
        }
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

    pub(super) fn infer_do_while(
        &mut self,
        stmt_id: StmtId,
        body: StmtId,
        test: ExprId,
        env: &mut FlowEnv,
    ) {
        let entry_env = self.wants_proof_cert().then(|| env.clone());
        let mut loop_env = env.clone();
        let mut prev_loop_env = loop_env.clone();
        let mut converged = false;
        let saved_suppress = self.suppress_diagnostics;
        let saved_write_len = self.write_log.len();
        let saved_heap_mut_len = self.heap_mut_log.len();
        let is_always_false = matches!(self.hir.exprs[test.0 as usize], Expr::Bool(false));

        self.suppress_diagnostics = true;
        let max_iters = match self.loop_break_envs.len() {
            0 => 6,
            1 => 3,
            _ => 2,
        };
        for iter in 0..max_iters {
            self.loop_break_envs.push(Vec::new());
            let mut body_env = loop_env.clone();
            self.infer_stmt(body, &mut body_env);
            let _ = self.infer_expr(test, &mut body_env, None);
            let _ = self.loop_break_envs.pop();
            if is_always_false || body_env.terminated {
                converged = true;
                break;
            }
            self.apply_condition_narrowing(test, true, &mut body_env);
            let next_env = self.join_loop_backedge_mode(&loop_env, &body_env, iter < 2);
            converged = next_env.same_flow_state(&loop_env);
            prev_loop_env = loop_env;
            loop_env = next_env;
            if converged {
                break;
            }
        }
        if !converged {
            self.widen_unconverged_loop_env(body, &prev_loop_env, &mut loop_env);
        }
        self.write_log.truncate(saved_write_len);
        self.heap_mut_log.truncate(saved_heap_mut_len);

        self.suppress_diagnostics = saved_suppress;
        let mut header_env = self.wants_proof_cert().then(|| loop_env.clone());
        let saved_diag_len = self.diagnostics.len();
        let saved_hatches_len = self.escape_hatches_len();
        let mut break_envs = Vec::new();
        let mut back_env = loop_env.clone();
        for retry in 0..4 {
            if retry > 0 {
                self.diagnostics.truncate(saved_diag_len);
                self.truncate_escape_hatches(saved_hatches_len);
                loop_env = header_env.clone().unwrap_or_else(|| loop_env.clone());
            }
            self.loop_break_envs.push(Vec::new());
            self.cond_eval_depth += 1;
            self.infer_stmt(body, &mut loop_env);
            self.cond_eval_depth -= 1;
            self.probe_eval_depth += 1;
            let test_ty = self.infer_expr(test, &mut loop_env, None);
            self.probe_eval_depth -= 1;
            self.check_misused_promise(test, test_ty);
            let popped = self.loop_break_envs.pop().unwrap_or_default();
            back_env = loop_env.clone();
            self.apply_condition_narrowing(test, true, &mut back_env);
            if retry < 3
                && !back_env.terminated
                && !is_always_false
                && let Some(hdr) = header_env.as_ref()
            {
                let mut next_hdr = hdr.clone();
                let mut changed = self.drop_non_inductive_facts(hdr, &back_env, &mut next_hdr);
                if self.wants_proof_cert()
                    && self.widen_non_inductive_bindings(hdr, &back_env, &mut next_hdr)
                {
                    changed = true;
                }
                if changed {
                    header_env = Some(next_hdr);
                    continue;
                }
            }
            break_envs = popped;
            break;
        }
        if let (Some(entry), Some(mut header)) = (entry_env.as_ref(), header_env) {
            if !back_env.terminated && !is_always_false {
                let mut next_hdr = header.clone();
                if self.widen_non_inductive_bindings(&header, &back_env, &mut next_hdr) {
                    header = next_hdr;
                }
            }
            self.record_loop_certificate(
                stmt_id,
                entry,
                &header,
                &back_env,
                !back_env.terminated && !is_always_false,
            );
        }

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
        stmt_id: StmtId,
        init: Option<StmtId>,
        test: Option<ExprId>,
        update: Option<ExprId>,
        body: StmtId,
        env: &mut FlowEnv,
    ) {
        if let Some(init_stmt) = init {
            self.infer_stmt(init_stmt, env);
        }
        let entry_env = self.wants_proof_cert().then(|| env.clone());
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

        let saved_write_len = self.write_log.len();
        let saved_heap_mut_len = self.heap_mut_log.len();
        let mut prev_loop_env = loop_env.clone();
        let mut converged = false;
        self.suppress_diagnostics = true;
        let max_iters = match self.loop_break_envs.len() {
            0 => 6,
            1 => 3,
            _ => 2,
        };
        for iter in 0..max_iters {
            self.loop_break_envs.push(Vec::new());
            let mut body_env = loop_env.clone();
            if let Some(t) = test {
                let _ = self.infer_expr(t, &mut body_env, None);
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
            let next_env = self.join_loop_backedge_mode(&loop_env, &body_env, iter < 2);
            converged = next_env.same_flow_state(&loop_env);
            prev_loop_env = loop_env;
            loop_env = next_env;
            if converged {
                break;
            }
        }
        if !converged {
            self.widen_unconverged_loop_env(body, &prev_loop_env, &mut loop_env);
        }
        self.write_log.truncate(saved_write_len);
        self.heap_mut_log.truncate(saved_heap_mut_len);

        self.suppress_diagnostics = saved_suppress;
        let mut header_env = self.wants_proof_cert().then(|| loop_env.clone());
        let saved_diag_len = self.diagnostics.len();
        let saved_hatches_len = self.escape_hatches_len();
        let mut body_env = loop_env.clone();
        let mut break_envs = Vec::new();
        let is_always_false =
            test.is_some_and(|t| matches!(self.hir.exprs[t.0 as usize], Expr::Bool(false)));
        for retry in 0..4 {
            if retry > 0 {
                self.diagnostics.truncate(saved_diag_len);
                self.truncate_escape_hatches(saved_hatches_len);
                loop_env = header_env.clone().unwrap_or_else(|| loop_env.clone());
            }
            self.loop_break_envs.push(Vec::new());
            if let Some(t) = test {
                self.probe_eval_depth += 1;
                let test_ty = self.infer_expr(t, &mut loop_env, None);
                self.probe_eval_depth -= 1;
                self.check_misused_promise(t, test_ty);
            }
            body_env = loop_env.clone();
            if let Some(t) = test {
                self.apply_condition_narrowing(t, true, &mut body_env);
            }
            self.cond_eval_depth += 1;
            self.infer_stmt(body, &mut body_env);
            if let Some(u) = update {
                let prev_flag = self.in_for_let_update;
                self.in_for_let_update = !for_let_bindings.is_empty();
                let _ = self.infer_expr(u, &mut body_env, None);
                self.in_for_let_update = prev_flag;
            }
            self.cond_eval_depth -= 1;
            let popped = self.loop_break_envs.pop().unwrap_or_default();
            if retry < 3
                && !body_env.terminated
                && !is_always_false
                && let Some(hdr) = header_env.as_ref()
            {
                let mut next_hdr = hdr.clone();
                let mut changed = self.drop_non_inductive_facts(hdr, &body_env, &mut next_hdr);
                if self.wants_proof_cert()
                    && self.widen_non_inductive_bindings(hdr, &body_env, &mut next_hdr)
                {
                    changed = true;
                }
                if changed {
                    header_env = Some(next_hdr);
                    continue;
                }
            }
            break_envs = popped;
            break;
        }
        self.active_loop_vars.truncate(prev_loop_vars_len);
        if let (Some(entry), Some(mut header)) = (entry_env.as_ref(), header_env) {
            if !body_env.terminated && !is_always_false {
                let mut next_hdr = header.clone();
                if self.widen_non_inductive_bindings(&header, &body_env, &mut next_hdr) {
                    header = next_hdr;
                }
            }
            self.record_loop_certificate(
                stmt_id,
                entry,
                &header,
                &body_env,
                !body_env.terminated && !is_always_false,
            );
        }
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
