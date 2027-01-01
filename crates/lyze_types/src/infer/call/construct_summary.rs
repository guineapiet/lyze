use lyze_hir::{Expr, ExprId};

use crate::infer::narrow::NarrowTarget;
use crate::infer::{FlowEnv, InferCtx, TypeDiagCode};
use crate::summary::{
    CallThrowInfo, ErrShape, ThrowState, eval_fn_summary, eval_fn_summary_with_this,
};
use crate::ty::{FnSig, Ty, TypeId, TypeStore, import_ty};

pub(super) struct SummaryCallOutcome {
    pub(super) ret: Option<TypeId>,
    pub(super) always_throws: bool,
    pub(super) may_throw_names: Vec<Box<str>>,
}

impl<'a> InferCtx<'a> {
    pub(in crate::infer) fn record_range_check(
        &mut self,
        expr_id: ExprId,
        check: crate::builtins::exceptions::RangeCheckResult,
    ) {
        use crate::builtins::exceptions::RangeCheckResult;
        match check {
            RangeCheckResult::NeverThrows => {
                self.call_throws.insert(expr_id, CallThrowInfo::Never);
            }
            RangeCheckResult::MayThrow(err_name) => {
                let err_inst = self
                    .store
                    .stdlib_nominal_by_name(err_name)
                    .and_then(|nom| self.store.nominal_instance_ty(nom));
                if let Some((frame, _)) = self.throws_stack.last_mut()
                    && let Some(inst) = err_inst
                {
                    frame.push(inst);
                }
                self.call_throws
                    .insert(expr_id, CallThrowInfo::May(vec![Box::from(err_name)]));
                let suppressed = err_inst.is_some_and(|inst| self.is_declared_thrown(inst));
                if !suppressed && self.should_emit_may_throw() {
                    self.emit(
                        TypeDiagCode::MayThrow,
                        expr_id,
                        format!("Call may throw `{err_name}`"),
                        Some(
                            "Guard the arguments before calling or wrap in `try { ... } catch`"
                                .to_string(),
                        ),
                    );
                }
            }
            RangeCheckResult::AlwaysThrows { err_name, msg } => {
                self.record_thrown_error_names(&[err_name]);
                self.call_throws
                    .insert(expr_id, CallThrowInfo::Always(vec![Box::from(err_name)]));
                if self.in_try_catch_depth == 0 && !self.in_expected_throw {
                    self.emit(
                        TypeDiagCode::AlwaysThrows,
                        expr_id,
                        format!("Call always throws {err_name} (\"{msg}\")"),
                        None,
                    );
                }
            }
        }
    }

    pub(in crate::infer) fn should_emit_may_throw(&self) -> bool {
        self.in_try_catch_depth == 0
            && !self.in_expected_throw
            && (self.return_stack.is_empty() || self.in_entrypoint_callback)
    }

    pub(in crate::infer) fn emit_may_throw(&mut self, expr_id: ExprId, errs: &[ErrShape]) {
        let names: Vec<Box<str>> = errs.iter().map(|e| Box::from(e.display_name())).collect();
        self.emit_may_throw_names(expr_id, &names);
    }

    pub(super) fn emit_may_throw_names(&mut self, expr_id: ExprId, err_names: &[Box<str>]) {
        if !self.should_emit_may_throw() || err_names.is_empty() {
            return;
        }
        let mut names: Vec<&str> = err_names
            .iter()
            .map(|s| s.as_ref())
            .filter(|&name| {
                let inst = self
                    .store
                    .stdlib_nominal_by_name(name)
                    .and_then(|nom| self.store.nominal_instance_ty(nom));
                !inst.is_some_and(|i| self.is_declared_thrown(i))
            })
            .collect();
        names.sort();
        names.dedup();
        if names.is_empty() {
            return;
        }
        let target_expr = self.pinpoint_may_throw_span(expr_id);
        self.emit(
            TypeDiagCode::MayThrow,
            target_expr,
            format!("Call may throw `{}`", names.join(" | ")),
            Some("Guard the arguments before calling or wrap in `try { ... } catch`".to_string()),
        );
    }

    fn pinpoint_may_throw_span(&self, expr_id: ExprId) -> ExprId {
        let Expr::Call { callee, args, .. } = &self.hir.exprs[expr_id.0 as usize] else {
            return expr_id;
        };
        let is_test_wrapper = matches!(
            &self.hir.exprs[callee.0 as usize],
            Expr::Ident { ref_id }
                if matches!(
                    self.hir.references[ref_id.0 as usize].name.as_ref(),
                    "test" | "it" | "describe" | "before" | "after" | "beforeEach" | "afterEach"
                )
        );
        if !is_test_wrapper {
            return expr_id;
        }
        for arg in args {
            let aid = arg.expr_id();
            if let Expr::Function(func) = &self.hir.exprs[aid.0 as usize]
                && let Some(inner) = self.find_first_throwing_expr_in_stmts(&func.body)
            {
                return inner;
            }
        }
        *callee
    }

    fn find_first_throwing_expr_in_stmts(&self, stmts: &[lyze_hir::StmtId]) -> Option<ExprId> {
        for &sid in stmts {
            match &self.hir.stmts[sid.0 as usize] {
                lyze_hir::Stmt::Expr(e) | lyze_hir::Stmt::Return(Some(e)) => {
                    if let Some(found) = self.find_first_throwing_expr(*e) {
                        return Some(found);
                    }
                }
                lyze_hir::Stmt::VarDecl { declarators, .. } => {
                    for d in declarators {
                        if let Some(e) = d.init
                            && let Some(found) = self.find_first_throwing_expr(e)
                        {
                            return Some(found);
                        }
                    }
                }
                lyze_hir::Stmt::Block(ss) => {
                    if let Some(found) = self.find_first_throwing_expr_in_stmts(ss) {
                        return Some(found);
                    }
                }
                lyze_hir::Stmt::If {
                    test,
                    consequent,
                    alternate,
                } => {
                    if let Some(found) = self.find_first_throwing_expr(*test) {
                        return Some(found);
                    }
                    if let Some(found) = self.find_first_throwing_expr_in_stmts(&[*consequent]) {
                        return Some(found);
                    }
                    if let Some(eb) = alternate
                        && let Some(found) = self.find_first_throwing_expr_in_stmts(&[*eb])
                    {
                        return Some(found);
                    }
                }
                _ => {}
            }
        }
        None
    }

    fn find_first_throwing_expr(&self, eid: ExprId) -> Option<ExprId> {
        if matches!(
            self.call_throws.get(&eid),
            Some(CallThrowInfo::May(_) | CallThrowInfo::Always(_))
        ) {
            return Some(eid);
        }
        match &self.hir.exprs[eid.0 as usize] {
            Expr::Call { callee, args, .. } | Expr::New { callee, args } => {
                if let Some(f) = self.find_first_throwing_expr(*callee) {
                    return Some(f);
                }
                for a in args {
                    if let Some(f) = self.find_first_throwing_expr(a.expr_id()) {
                        return Some(f);
                    }
                }
            }
            Expr::Await(inner) | Expr::Unary { arg: inner, .. } => {
                return self.find_first_throwing_expr(*inner);
            }
            Expr::Assign { value, .. } => return self.find_first_throwing_expr(*value),
            _ => {}
        }
        None
    }

    pub(super) fn apply_param_field_deltas(
        &mut self,
        sig: &FnSig,
        args: &[ExprId],
        env: &mut FlowEnv,
    ) {
        let Some(summary) = sig.summary.as_deref() else {
            return;
        };
        if summary.param_field_deltas.is_empty() {
            return;
        }
        for (pidx, prop, exp_ty) in &summary.param_field_deltas {
            let Some(&arg_expr) = args.get(*pidx as usize) else {
                continue;
            };
            let delta_ty = import_ty(&mut self.store, exp_ty);
            let is_unknown_delta = matches!(self.store.get(delta_ty), Ty::Unknown);
            if let Some(target_path) = self.extract_access_path(arg_expr) {
                if let Some(b) = target_path.as_binding() {
                    let cur_obj = env.get_binding(b);
                    if is_unknown_delta
                        && let Some(existing) =
                            crate::builtins::lookup_member_on_type(&mut self.store, cur_obj, prop)
                        && !matches!(self.store.get(existing), Ty::Unknown)
                    {
                        continue;
                    }
                    let field_path = crate::infer::flow::AccessPath::member(
                        crate::infer::flow::AccessRoot::Binding(b),
                        prop.clone(),
                    );
                    env.invalidate_path_prefix(&field_path);
                    let updated = self.store.merge_object_prop(cur_obj, prop, delta_ty);
                    env.set_binding(b, updated);
                } else if !target_path.props.is_empty()
                    && let Some(outer_ty) = env.get_path(&target_path)
                {
                    if is_unknown_delta
                        && let Some(existing) =
                            crate::builtins::lookup_member_on_type(&mut self.store, outer_ty, prop)
                        && !matches!(self.store.get(existing), Ty::Unknown)
                    {
                        continue;
                    }
                    let updated = self.store.merge_object_prop(outer_ty, prop, delta_ty);
                    env.narrow_path(target_path, updated);
                }
            } else if !is_unknown_delta
                && let lyze_hir::Expr::Index { object, .. } = &self.hir.exprs[arg_expr.0 as usize]
                && let Some((arr_b, cur_elem)) =
                    self.widening_eligible_unannotated_array(*object, env)
                && !matches!(self.store.get(cur_elem), Ty::Never | Ty::Unknown)
            {
                let updated_elem = self.store.merge_object_prop(cur_elem, prop, delta_ty);
                let updated_arr = self.store.array(updated_elem);
                self.define_binding_both(env, arr_b, updated_arr);
            }
        }
    }

    pub(super) fn apply_this_field_deltas(
        &mut self,
        sig: &FnSig,
        recv_expr: ExprId,
        env: &mut FlowEnv,
    ) {
        let Some(summary) = sig.summary.as_deref() else {
            return;
        };
        if summary.this_field_deltas.is_empty() {
            return;
        }
        let Some(recv_path) = self.extract_access_path(recv_expr) else {
            return;
        };
        for (prop, exp_ty) in &summary.this_field_deltas {
            let delta_ty = import_ty(&mut self.store, exp_ty);
            if let Some(field_path) = recv_path.extend(prop.clone()) {
                env.invalidate_path_children(&field_path);
                env.narrow_path(field_path, delta_ty);
            }
        }
    }

    pub(super) fn eval_fn_summary_call(
        &mut self,
        expr_id: ExprId,
        sig: &FnSig,
        inst_ret: TypeId,
        args: &[ExprId],
        arg_tys: &[TypeId],
        env: &mut FlowEnv,
    ) -> SummaryCallOutcome {
        let Some(summary) = sig.summary.as_ref() else {
            return SummaryCallOutcome {
                ret: None,
                always_throws: false,
                may_throw_names: Vec::new(),
            };
        };
        let this_ty = match &self.hir.exprs[expr_id.0 as usize] {
            lyze_hir::Expr::Call { callee, .. } => match &self.hir.exprs[callee.0 as usize] {
                lyze_hir::Expr::Member { object: recv, .. } => {
                    self.expr_types.get(recv.0 as usize).copied()
                }
                _ => None,
            },
            _ => None,
        };
        let eval_res = eval_fn_summary_with_this(&mut self.store, summary, arg_tys, this_ty, 0);
        for v in eval_res.violations {
            match v {
                crate::summary::SummaryContractViolation::ArgMismatch {
                    actual,
                    expected,
                    param_name,
                } => {
                    self.emit(
                        TypeDiagCode::TypeMismatch,
                        expr_id,
                        format!(
                            "Argument of type `{}` is not assignable to parameter `{}` of type `{}`",
                            self.store.display(actual),
                            param_name,
                            self.store.display(expected)
                        ),
                        None,
                    );
                }
                crate::summary::SummaryContractViolation::NanArith { op_str, lhs, rhs } => {
                    self.emit(
                        TypeDiagCode::NanArithmetic,
                        expr_id,
                        format!(
                            "Arithmetic `{}` on `{}` and `{}` always produces `NaN`",
                            op_str,
                            self.store.display(lhs),
                            self.store.display(rhs)
                        ),
                        None,
                    );
                }
            }
        }
        if self.options.certified {
            for node in &summary.nodes {
                if let crate::summary::SymNode::Binary { op, lhs, rhs } = node
                    && matches!(
                        op,
                        crate::summary::SymBinOp::JsAdd
                            | crate::summary::SymBinOp::Sub
                            | crate::summary::SymBinOp::Mul
                            | crate::summary::SymBinOp::Div
                            | crate::summary::SymBinOp::Mod
                            | crate::summary::SymBinOp::Pow
                            | crate::summary::SymBinOp::Lt
                            | crate::summary::SymBinOp::Lte
                            | crate::summary::SymBinOp::Gt
                            | crate::summary::SymBinOp::Gte
                    )
                {
                    for s in [lhs, rhs] {
                        if let Some(crate::summary::SymNode::Param(pidx)) =
                            summary.nodes.get(s.0 as usize)
                            && let (Some(&ae), Some(&at)) =
                                (args.get(*pidx as usize), arg_tys.get(*pidx as usize))
                            && matches!(self.store.get(at), Ty::Object(_) | Ty::Unknown)
                        {
                            self.check_certified_impure_coercion(ae, at, "summary binary operator");
                        }
                    }
                }
            }
        }
        let info = CallThrowInfo::from_state(&eval_res.throw_state);
        self.call_throws.insert(expr_id, info);
        let mut may_throw_names: Vec<Box<str>> = Vec::new();
        match &eval_res.throw_state {
            ThrowState::Always(errs) => {
                let mut err_names: Vec<&str> = errs.iter().map(|e| e.display_name()).collect();
                err_names.sort();
                err_names.dedup();
                self.record_thrown_error_names(&err_names);
                let is_unconditional_helper = if summary.can_return
                    == crate::summary::GuardId::FALSE
                {
                    true
                } else {
                    let abstract_args = vec![TypeStore::DYNAMIC_PARAM; arg_tys.len()];
                    let abstract_res = eval_fn_summary(&mut self.store, summary, &abstract_args, 0);
                    matches!(abstract_res.throw_state, ThrowState::Always(_))
                };
                let msg_hint = self.lookup_throw_message(expr_id, err_names.first().copied());
                if self.in_try_catch_depth == 0
                    && !self.in_expected_throw
                    && !is_unconditional_helper
                {
                    let label = if let Some(m) = msg_hint {
                        format!("Call always throws {} (\"{}\")", err_names.join(" | "), m)
                    } else {
                        format!("Call always throws {}", err_names.join(" | "))
                    };
                    self.emit(TypeDiagCode::AlwaysThrows, expr_id, label, None);
                }
                return SummaryCallOutcome {
                    ret: Some(TypeStore::NEVER),
                    always_throws: true,
                    may_throw_names: Vec::new(),
                };
            }
            ThrowState::May(errs) => {
                if let Some((frame, _)) = self.throws_stack.last_mut() {
                    for e in errs {
                        if let Some(nom) = self.store.stdlib_nominal_by_name(e.display_name())
                            && let Some(inst) = self.store.nominal_instance_ty(nom)
                        {
                            frame.push(inst);
                        }
                    }
                }
                may_throw_names.extend(
                    eval_res
                        .domain_throws
                        .iter()
                        .map(|e| Box::from(e.display_name())),
                );
            }
            ThrowState::Never => {}
        }
        for (pidx, atom) in eval_res.post_narrowings {
            if let Some(&arg_expr) = args.get(pidx)
                && let Some(target) = self.extract_binding_or_member(arg_expr)
            {
                let target: NarrowTarget = target;
                self.apply_guard_atom_narrowing(&target, &atom, env);
            }
        }
        let ret = self.clamp_summary_return(summary, inst_ret, eval_res.ret);
        SummaryCallOutcome {
            ret,
            always_throws: false,
            may_throw_names,
        }
    }

    pub(in crate::infer) fn clamp_summary_return(
        &mut self,
        summary: &crate::summary::ExportedFnSummary,
        inst_ret: TypeId,
        summary_ret: TypeId,
    ) -> Option<TypeId> {
        let eval_has_void = match self.store.get(summary_ret) {
            Ty::Void => true,
            Ty::Union(ms) => ms.iter().any(|&m| matches!(self.store.get(m), Ty::Void)),
            _ => false,
        };
        let sig_has_void_or_undef = match self.store.get(inst_ret) {
            Ty::Void | Ty::Undefined => true,
            Ty::Union(ms) => ms
                .iter()
                .any(|&m| matches!(self.store.get(m), Ty::Void | Ty::Undefined)),
            _ => false,
        };
        let eval_is_unknown_promise = matches!(
            (self.store.get(summary_ret), self.store.get(inst_ret)),
            (Ty::Promise(ei), Ty::Promise(si))
                if (matches!(self.store.get(*ei), Ty::Unknown)
                    || matches!(self.store.get(*ei), Ty::Union(ms) if ms.iter().any(|&m| matches!(self.store.get(m), Ty::Unknown)))
                    || self.store.is_gradual(*ei))
                    && !matches!(self.store.get(*si), Ty::Unknown)
        );
        let eval_is_empty_never_array = matches!(
            (self.store.get(summary_ret), self.store.get(inst_ret)),
            (Ty::Array(elem), Ty::Array(_)) if matches!(self.store.get(*elem), Ty::Never)
        );
        if eval_is_empty_never_array {
            return Some(inst_ret);
        }
        if eval_is_unknown_promise
            || matches!(self.store.get(summary_ret), Ty::Unknown)
            || (eval_has_void && !sig_has_void_or_undef)
        {
            return None;
        }
        if summary.has_opaque_return && matches!(self.store.get(inst_ret), Ty::Union(_)) {
            return Some(inst_ret);
        }
        if let (Ty::Promise(ei), Ty::Promise(si)) = (
            self.store.get(summary_ret).clone(),
            self.store.get(inst_ret).clone(),
        ) {
            let inner_has_unknown = matches!(self.store.get(ei), Ty::Unknown)
                || matches!(self.store.get(ei), Ty::Union(ms) if ms.iter().any(|&m| matches!(self.store.get(m), Ty::Unknown)));
            if inner_has_unknown && !matches!(self.store.get(si), Ty::Unknown) {
                return Some(inst_ret);
            }
        }
        if let (Ty::Object(mut eval_obj), Ty::Object(sig_obj)) = (
            self.store.get(summary_ret).clone(),
            self.store.get(inst_ret).clone(),
        ) {
            let mut changed = false;
            for prop in &mut eval_obj.properties {
                if matches!(self.store.get(prop.ty), Ty::Unknown)
                    && let Some(sig_prop) =
                        sig_obj.properties.iter().find(|sp| sp.name == prop.name)
                    && !matches!(self.store.get(sig_prop.ty), Ty::Unknown)
                    && !self.store.has_free_type_param(sig_prop.ty)
                {
                    prop.ty = sig_prop.ty;
                    changed = true;
                }
            }
            if changed {
                return Some(self.store.intern(Ty::Object(eval_obj)));
            }
        }
        if !matches!(
            self.store.get(inst_ret),
            Ty::Unknown | Ty::Any | Ty::Dynamic(_)
        ) {
            let clamped = self.store.meet(inst_ret, summary_ret);
            if matches!(self.store.get(clamped), Ty::Never) {
                return Some(inst_ret);
            }
            return Some(clamped);
        }
        Some(summary_ret)
    }
}
