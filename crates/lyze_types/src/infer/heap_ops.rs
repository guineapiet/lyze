use lyze_hir::{BinaryOp, BindingId, Expr, ExprId};

use crate::heap::{
    AllocId, ArrayFact, CollectionFact, HeapFact, KeyLit, KeyWitness, ReduceThrow, ShapeFact,
    TupleCorrelation,
};
use crate::summary::{CallThrowInfo, ThrowState, eval_fn_summary_with_this};
use crate::ty::{Ty, TypeId, TypeStore};

use super::{FlowEnv, InferCtx, TypeDiagCode};

impl<'a> InferCtx<'a> {
    pub(super) fn expr_alloc_id(&self, expr_id: ExprId, env: &FlowEnv) -> Option<AllocId> {
        if let Expr::Ident { ref_id } = self.hir.exprs[expr_id.0 as usize]
            && let Some(b) = self.hir.references[ref_id.0 as usize].resolved
        {
            return env.heap.binding_alloc(b);
        }
        None
    }

    pub(super) fn key_witness_from_expr(
        &self,
        expr_id: ExprId,
        env: &FlowEnv,
    ) -> Option<KeyWitness> {
        match &self.hir.exprs[expr_id.0 as usize] {
            Expr::Str(s) => Some(KeyWitness::Lit(KeyLit::Str(s.clone()))),
            Expr::Number(bits) => Some(KeyWitness::Lit(KeyLit::Num(*bits))),
            Expr::Bool(b) => Some(KeyWitness::Lit(KeyLit::Bool(*b))),
            Expr::Ident { ref_id } => {
                let b = self.hir.references[ref_id.0 as usize].resolved?;
                Some(KeyWitness::Var(b, env.get_rev(b)))
            }
            _ => None,
        }
    }

    pub(super) fn check_frozen_mutation(
        &mut self,
        expr_id: ExprId,
        target_expr: ExprId,
        action: &str,
        env: &FlowEnv,
    ) -> bool {
        let Some(alloc) = self.expr_alloc_id(target_expr, env) else {
            return false;
        };
        if env.heap.is_frozen(alloc) {
            self.record_thrown_error_names(&["TypeError"]);
            if self.in_try_catch_depth == 0 && !self.in_expected_throw {
                self.emit(
                    TypeDiagCode::AlwaysThrows,
                    expr_id,
                    format!("Cannot {action} on frozen object (always throws TypeError)"),
                    Some(
                        "Remove `Object.freeze(...)` or clone the object before mutating"
                            .to_string(),
                    ),
                );
            }
            return true;
        }
        false
    }

    pub(super) fn is_array_index_proven_in_bounds(
        &self,
        obj_expr: ExprId,
        idx_expr: ExprId,
        idx_ty: TypeId,
        env: &FlowEnv,
    ) -> bool {
        let Some(alloc) = self.expr_alloc_id(obj_expr, env) else {
            return false;
        };
        let Some(HeapFact::Array(arr_fact)) = env.heap.get(alloc) else {
            return false;
        };
        if let Some(nd) = self.store.as_num_domain(idx_ty)
            && arr_fact.is_index_in_bounds(&nd)
        {
            return true;
        }
        if arr_fact.dense
            && let Expr::Ident { ref_id } = self.hir.exprs[idx_expr.0 as usize]
            && let Some(idx_b) = self.hir.references[ref_id.0 as usize].resolved
            && let Some(nd) = self.store.as_num_domain(idx_ty)
            && nd.is_int
            && nd.nan == crate::domain::NanState::Absent
            && nd.min_bound().is_some_and(|b| match b.val {
                crate::domain::BoundVal::Finite(bits) => f64::from_bits(bits) >= 0.0,
                _ => false,
            })
            && env
                .heap
                .has_valid_upper_bound(idx_b, env.get_rev(idx_b), alloc)
        {
            return true;
        }
        false
    }

    pub(super) fn record_upper_bound_from_condition(
        &self,
        expr_id: ExprId,
        truthy: bool,
        env: &mut FlowEnv,
    ) {
        if !truthy {
            return;
        }
        let Expr::Binary {
            op: BinaryOp::Lt,
            left,
            right,
        } = self.hir.exprs[expr_id.0 as usize]
        else {
            return;
        };
        let Expr::Ident { ref_id: idx_ref } = self.hir.exprs[left.0 as usize] else {
            return;
        };
        let Some(idx_b) = self.hir.references[idx_ref.0 as usize].resolved else {
            return;
        };
        let Expr::Member { object, prop, .. } = &self.hir.exprs[right.0 as usize] else {
            return;
        };
        if &**prop != "length" {
            return;
        }
        let Some(arr_alloc) = self.expr_alloc_id(*object, env) else {
            return;
        };
        env.heap
            .record_upper_bound(idx_b, env.get_rev(idx_b), arr_alloc);
    }

    pub(super) fn apply_tuple_correlation_narrowing(
        &mut self,
        narrowed_b: BindingId,
        narrowed_ty: TypeId,
        env: &mut FlowEnv,
    ) {
        let bind_rev_snap = env.bind_rev.clone();
        let mut updates: Vec<(BindingId, TypeId)> = Vec::new();
        for corr in &mut env.heap.tuple_corrs {
            let Some(col) = corr.bindings.iter().position(|&b| b == narrowed_b) else {
                continue;
            };
            let stamps_fresh = corr
                .bindings
                .iter()
                .zip(corr.rev_stamps.iter())
                .all(|(&b, &rev)| bind_rev_snap.get(b.0 as usize).copied().unwrap_or(0) == rev);
            if !stamps_fresh {
                continue;
            }
            corr.rows.retain(|row| {
                row.get(col)
                    .is_some_and(|&cell| !self.store.is_disjoint(cell, narrowed_ty))
            });
            if corr.rows.is_empty() {
                continue;
            }
            for (i, &b) in corr.bindings.iter().enumerate() {
                if b == narrowed_b {
                    continue;
                }
                let col_tys: Vec<TypeId> =
                    corr.rows.iter().filter_map(|r| r.get(i).copied()).collect();
                if !col_tys.is_empty() {
                    updates.push((b, self.store.union(col_tys)));
                }
            }
        }
        for (b, ty) in updates {
            env.narrow_binding(b, ty);
        }
    }

    pub(super) fn capture_tuple_correlation(
        &mut self,
        rhs_ty: TypeId,
        elements: &[(Option<lyze_hir::Pattern>, Option<ExprId>)],
        env: &mut FlowEnv,
    ) {
        if elements.len() > 3 || elements.is_empty() {
            return;
        }
        let Ty::Union(members) = self.store.get(rhs_ty).clone() else {
            return;
        };
        if members.len() > 4 || members.len() < 2 {
            return;
        }
        let mut rows: Vec<Vec<TypeId>> = Vec::new();
        for m in members {
            let Ty::Tuple(items) = self.store.get(m).clone() else {
                return;
            };
            rows.push(items);
        }
        let mut bindings = Vec::new();
        let mut rev_stamps = Vec::new();
        for (pat_opt, def_opt) in elements {
            if def_opt.is_some() {
                return;
            }
            let Some(lyze_hir::Pattern::Ident(b)) = pat_opt else {
                return;
            };
            bindings.push(*b);
            rev_stamps.push(env.get_rev(*b));
        }
        env.heap.tuple_corrs.push(TupleCorrelation {
            bindings,
            rev_stamps,
            rows,
        });
    }

    pub(super) fn try_infer_heap_special_call(
        &mut self,
        expr_id: ExprId,
        callee: ExprId,
        receiver: ExprId,
        prop: &str,
        args: &[ExprId],
        env: &mut FlowEnv,
    ) -> Option<TypeId> {
        if let Expr::Ident { ref_id } = self.hir.exprs[receiver.0 as usize]
            && self.hir.references[ref_id.0 as usize].resolved.is_none()
            && &*self.hir.references[ref_id.0 as usize].name == "Object"
        {
            if prop == "freeze"
                && let Some(&arg0) = args.first()
            {
                let ty = self.infer_expr(arg0, env, None);
                if let Some(alloc) = self.expr_alloc_id(arg0, env) {
                    env.heap.mark_frozen(alloc);
                    self.bump_heap_rev(env, alloc);
                } else if let Some((pid, mut fact)) = self.pending_expr_fact.take()
                    && pid == arg0
                {
                    if let HeapFact::Shape(sf) = &mut fact {
                        sf.freeze();
                    } else {
                        let mut sf = ShapeFact::default();
                        sf.freeze();
                        fact = HeapFact::Shape(sf);
                    }
                    self.pending_expr_fact = Some((expr_id, fact));
                } else if let Expr::Ident { ref_id: r } = self.hir.exprs[arg0.0 as usize]
                    && let Some(b) = self.hir.references[r.0 as usize].resolved
                {
                    let mut sf = ShapeFact::default();
                    sf.freeze();
                    let alloc = env.heap.alloc(HeapFact::Shape(sf));
                    env.heap.set_binding_alloc(b, Some(alloc));
                } else if matches!(self.store.get(ty), Ty::Object(_) | Ty::Array(_)) {
                    let mut sf = ShapeFact::default();
                    sf.freeze();
                    self.pending_expr_fact = Some((expr_id, HeapFact::Shape(sf)));
                }
                let _ = callee;
                return Some(self.store.set_object_open(ty, false));
            }
            if prop == "create" && !args.is_empty() {
                for &a in args {
                    let _ = self.infer_expr(a, env, None);
                }
                let _ = callee;
                return Some(self.store.open_object(Vec::new(), None, None));
            }
            if prop == "hasOwn" && args.len() >= 2 {
                let _ = self.infer_expr(args[0], env, None);
                let _ = self.infer_expr(args[1], env, None);
                return Some(TypeStore::BOOLEAN);
            }
        }

        let recv_ty = self.expr_types[receiver.0 as usize];

        if matches!(
            prop,
            "push" | "unshift" | "pop" | "shift" | "splice" | "sort" | "reverse"
        ) && matches!(self.store.get(recv_ty), Ty::Array(_))
        {
            if self.check_frozen_mutation(expr_id, receiver, prop, env) {
                return Some(TypeStore::NEVER);
            }
            if let Some(alloc) = self.expr_alloc_id(receiver, env) {
                if matches!(prop, "pop" | "shift") {
                    let Ty::Array(elem) = self.store.get(recv_ty).clone() else {
                        return None;
                    };
                    let mut guaranteed = false;
                    if let Some(HeapFact::Array(af)) = env.heap.get_mut(alloc) {
                        guaranteed = af.pop_or_shift();
                    }
                    self.bump_heap_rev(env, alloc);
                    return Some(if guaranteed || !self.options.strict {
                        elem
                    } else {
                        self.store.union([elem, TypeStore::UNDEFINED])
                    });
                }
                if matches!(prop, "push" | "unshift") {
                    for &a in args {
                        let _ = self.infer_expr(a, env, None);
                    }
                    if let Some(HeapFact::Array(af)) = env.heap.get_mut(alloc) {
                        af.push(args.len());
                    }
                    self.bump_heap_rev(env, alloc);
                    return Some(TypeStore::NUMBER);
                }
                if let Some(HeapFact::Array(af)) = env.heap.get_mut(alloc) {
                    af.invalidate_len();
                }
                self.bump_heap_rev(env, alloc);
            }
        }

        if matches!(self.store.get(recv_ty), Ty::Map(_, _)) {
            let Ty::Map(_, val_ty) = self.store.get(recv_ty).clone() else {
                unreachable!();
            };
            let alloc = self.expr_alloc_id(receiver, env);
            match prop {
                "set" if args.len() >= 2 => {
                    let _ = self.infer_expr(args[0], env, None);
                    let set_val_ty = self.infer_expr(args[1], env, None);
                    let widened_val = self.store.widen_union_literals(set_val_ty);
                    if let Some(a) = alloc {
                        let kw = self.key_witness_from_expr(args[0], env);
                        if let Some(HeapFact::Collection(cf)) = env.heap.get_mut(a) {
                            if let Some(kw) = kw {
                                cf.add_key(kw);
                            }
                            cf.record_val_ty(widened_val, &mut self.store);
                        }
                        env.heap.bump_rev(a);
                        self.heap_mut_log
                            .push(super::temporal::HeapMutLogEntry { alloc: a });
                    }
                    return Some(recv_ty);
                }
                "get" if !args.is_empty() => {
                    let _ = self.infer_expr(args[0], env, None);
                    if matches!(self.hir.exprs[args[0].0 as usize], Expr::Object(_)) {
                        return Some(TypeStore::UNDEFINED);
                    }
                    let mut eff_val_ty = val_ty;
                    if let Some(a) = alloc
                        && let Some(HeapFact::Collection(cf)) = env.heap.get(a)
                    {
                        if self.store.is_gradual(eff_val_ty)
                            && let Some(iv) = cf.inferred_val
                        {
                            eff_val_ty = iv;
                        }
                        if let Some(kw) = self.key_witness_from_expr(args[0], env)
                            && cf.has_key(&kw)
                        {
                            return Some(eff_val_ty);
                        }
                    }
                    return Some(self.store.union([eff_val_ty, TypeStore::UNDEFINED]));
                }
                "delete" if !args.is_empty() => {
                    let key_ty = self.infer_expr(args[0], env, None);
                    if let Some(a) = alloc {
                        let kw = self.key_witness_from_expr(args[0], env);
                        if let Some(HeapFact::Collection(cf)) = env.heap.get_mut(a) {
                            cf.remove_key_overlapping(
                                kw.as_ref(),
                                key_ty,
                                &self.store,
                                &env.bindings,
                            );
                        }
                        self.bump_heap_rev(env, a);
                    }
                    return Some(TypeStore::BOOLEAN);
                }
                "clear" => {
                    if let Some(a) = alloc {
                        if let Some(HeapFact::Collection(cf)) = env.heap.get_mut(a) {
                            cf.clear();
                        }
                        self.bump_heap_rev(env, a);
                    }
                    return Some(TypeStore::VOID);
                }
                _ => {}
            }
        }

        if matches!(self.store.get(recv_ty), Ty::Set(_)) {
            let alloc = self.expr_alloc_id(receiver, env);
            match prop {
                "add" if !args.is_empty() => {
                    let _ = self.infer_expr(args[0], env, None);
                    if let Some(a) = alloc {
                        if let Some(kw) = self.key_witness_from_expr(args[0], env)
                            && let Some(HeapFact::Collection(cf)) = env.heap.get_mut(a)
                        {
                            cf.add_key(kw);
                        }
                        self.bump_heap_rev(env, a);
                    }
                    return Some(recv_ty);
                }
                "delete" if !args.is_empty() => {
                    let key_ty = self.infer_expr(args[0], env, None);
                    if let Some(a) = alloc {
                        let kw = self.key_witness_from_expr(args[0], env);
                        if let Some(HeapFact::Collection(cf)) = env.heap.get_mut(a) {
                            cf.remove_key_overlapping(
                                kw.as_ref(),
                                key_ty,
                                &self.store,
                                &env.bindings,
                            );
                        }
                        self.bump_heap_rev(env, a);
                    }
                    return Some(TypeStore::BOOLEAN);
                }
                "clear" => {
                    if let Some(a) = alloc {
                        if let Some(HeapFact::Collection(cf)) = env.heap.get_mut(a) {
                            cf.clear();
                        }
                        self.bump_heap_rev(env, a);
                    }
                    return Some(TypeStore::VOID);
                }
                _ => {}
            }
        }

        if prop == "split"
            && let Some(sd) = self.store.as_str_domain(recv_ty)
            && let Some(&delim_expr) = args.first()
        {
            let delim_ty = self.infer_expr(delim_expr, env, None);
            if let Ty::StringLiteral(delim) = self.store.get(delim_ty).clone() {
                let fact = ArrayFact::from_split(&sd, &delim);
                self.pending_expr_fact = Some((expr_id, HeapFact::Array(fact)));
            }
            return Some(self.store.array(TypeStore::STRING));
        }

        None
    }

    pub(super) fn check_reduce_no_init(
        &mut self,
        expr_id: ExprId,
        receiver: ExprId,
        args: &[ExprId],
        env: &FlowEnv,
    ) {
        if args.len() >= 2 {
            return;
        }
        let inline_fact = if let Some((pid, HeapFact::Array(af))) = &self.pending_expr_fact
            && *pid == receiver
        {
            Some(af.clone())
        } else if let Expr::Array(items) = &self.hir.exprs[receiver.0 as usize] {
            if items
                .iter()
                .all(|i| matches!(i, lyze_hir::ArrayItem::Expr(_)))
            {
                Some(ArrayFact::literal(items.len()))
            } else {
                None
            }
        } else {
            None
        };
        let arr_fact = if let Some(alloc) = self.expr_alloc_id(receiver, env) {
            match env.heap.get(alloc) {
                Some(HeapFact::Array(af)) => af,
                _ => return,
            }
        } else if let Some(af) = &inline_fact {
            af
        } else {
            return;
        };
        match arr_fact.reduce_no_init_throw() {
            ReduceThrow::Always(err) => {
                self.record_thrown_error_names(&[&*err]);
                self.call_throws
                    .insert(expr_id, CallThrowInfo::Always(vec![err.clone()]));
                if self.in_try_catch_depth == 0 && !self.in_expected_throw {
                    self.emit(
                        TypeDiagCode::AlwaysThrows,
                        expr_id,
                        format!("Calling `.reduce()` without an initial value on an empty array always throws {err}"),
                        Some("Provide an initial value or guard with `arr.length > 0`".to_string()),
                    );
                }
            }
            ReduceThrow::Never => {
                self.call_throws.insert(expr_id, CallThrowInfo::Never);
            }
            ReduceThrow::FnOnly => {
                self.call_throws.insert(expr_id, CallThrowInfo::Never);
            }
            ReduceThrow::May(err) => {
                self.call_throws
                    .insert(expr_id, CallThrowInfo::May(vec![err.clone()]));
                if self.should_emit_may_throw() {
                    self.emit(
                        TypeDiagCode::MayThrow,
                        expr_id,
                        format!("Call may throw `{err}`"),
                        Some(
                            "Guard the arguments before calling or wrap in `try { ... } catch`"
                                .to_string(),
                        ),
                    );
                }
            }
        }
    }

    pub(super) fn apply_method_call_with_typestate(
        &mut self,
        expr_id: ExprId,
        receiver: ExprId,
        method_sig: &crate::ty::FnSig,
        arg_tys: &[TypeId],
        env: &mut FlowEnv,
    ) -> Option<TypeId> {
        let summary = method_sig.summary.as_ref()?;
        let recv_alloc = self.expr_alloc_id(receiver, env);
        let base_recv_ty = self.expr_types[receiver.0 as usize];
        let this_ty = if let Some(alloc) = recv_alloc
            && let Some(HeapFact::Instance(inst)) = env.heap.get(alloc)
        {
            inst.apply_to_type(&mut self.store, base_recv_ty)
        } else {
            base_recv_ty
        };

        let eval_res =
            eval_fn_summary_with_this(&mut self.store, summary, arg_tys, Some(this_ty), 0);
        self.call_throws
            .insert(expr_id, CallThrowInfo::from_state(&eval_res.throw_state));

        match &eval_res.throw_state {
            ThrowState::Always(errs) => {
                let names: Vec<&str> = errs.iter().map(|e| e.display_name()).collect();
                self.record_thrown_error_names(&names);
                let is_unconditional_helper = summary.can_return == crate::summary::GuardId::FALSE;
                if self.in_try_catch_depth == 0
                    && !self.in_expected_throw
                    && !is_unconditional_helper
                {
                    self.emit(
                        TypeDiagCode::AlwaysThrows,
                        expr_id,
                        format!("Call always throws {}", names.join(" | ")),
                        None,
                    );
                }
                return Some(TypeStore::NEVER);
            }
            ThrowState::May(errs) => {
                if let Some((frame, _)) = self.throws_stack.last_mut() {
                    for e in errs {
                        if let Some(nom) = self.store.nominal_by_name(e.display_name())
                            && let Some(inst) = self.store.nominal_instance_ty(nom)
                        {
                            frame.push(inst);
                        }
                    }
                }
                self.emit_may_throw(expr_id, &eval_res.domain_throws);
            }
            ThrowState::Never => {}
        }

        if let Some(alloc) = recv_alloc {
            if !eval_res.return_arm_deltas.is_empty() {
                self.pending_arm_deltas
                    .insert(expr_id, (alloc, eval_res.return_arm_deltas));
            }
            if !eval_res.heap_delta.is_empty()
                && let Some(HeapFact::Instance(inst)) = env.heap.get_mut(alloc)
                && inst.apply_delta(&mut self.store, &eval_res.heap_delta)
            {
                self.bump_heap_rev(env, alloc);
                if self.options.trace_flow {
                    let b = match &self.hir.exprs[receiver.0 as usize] {
                        Expr::Ident { ref_id } => self.hir.references[ref_id.0 as usize].resolved,
                        _ => None,
                    };
                    let summary = format!("applied {} heap delta(s)", eval_res.heap_delta.len())
                        .into_boxed_str();
                    self.trace_event(
                        b,
                        Some(expr_id),
                        crate::trace::FlowEventKind::CallSummary { summary },
                        eval_res.ret,
                    );
                }
            }
        }

        if !matches!(self.store.get(eval_res.ret), Ty::Unknown)
            && (!matches!(self.store.get(eval_res.ret), Ty::Void)
                || matches!(self.store.get(method_sig.ret), Ty::Void | Ty::Unknown))
        {
            return Some(eval_res.ret);
        }
        Some(method_sig.ret)
    }

    pub(super) fn apply_return_arm_delta_narrowing(
        &mut self,
        expr_id: ExprId,
        truthy: bool,
        env: &mut FlowEnv,
    ) {
        let Some((alloc, arms)) = self.pending_arm_deltas.get(&expr_id).cloned() else {
            return;
        };
        for (arm_ty, delta) in arms {
            let matches_branch = match self.store.get(arm_ty) {
                Ty::BoolLiteral(b) => *b == truthy,
                _ => false,
            };
            if matches_branch
                && let Some(HeapFact::Instance(inst)) = env.heap.get_mut(alloc)
                && inst.apply_delta(&mut self.store, &delta)
            {
                self.bump_heap_rev(env, alloc);
            }
        }
    }

    pub(super) fn apply_reentrancy_widening_on_call(
        &mut self,
        callee: ExprId,
        args: &[ExprId],
        callee_sig: Option<&crate::ty::FnSig>,
        env: &mut FlowEnv,
    ) {
        let is_read_only_builtin = if let Expr::Member { object, prop, .. } =
            &self.hir.exprs[callee.0 as usize]
            && let Expr::Ident { ref_id } = &self.hir.exprs[object.0 as usize]
            && &*self.hir.references[ref_id.0 as usize].name == "console"
            && matches!(&**prop, "log" | "info" | "warn" | "error" | "debug")
        {
            true
        } else {
            false
        };
        if is_read_only_builtin {
            return;
        }

        let is_known_pure_call = callee_sig
            .and_then(|s| s.summary.as_ref())
            .is_some_and(|sum| {
                sum.param_field_deltas.is_empty()
                    && sum.params.iter().all(|c| {
                        matches!(c.mutation, crate::summary::ParamMutation::ReadOnly)
                            && !c.calls_methods
                    })
            });
        if !is_known_pure_call {
            env.member_narrowings.clear();
        }

        for (i, &arg) in args.iter().enumerate() {
            let Some(alloc) = self.expr_alloc_id(arg, env) else {
                continue;
            };
            let is_safe_readonly = callee_sig
                .and_then(|s| s.summary.as_ref())
                .and_then(|sum| sum.params.get(i))
                .is_some_and(|c| {
                    matches!(c.mutation, crate::summary::ParamMutation::ReadOnly)
                        && !c.calls_methods
                });
            if !is_safe_readonly {
                env.heap.invalidate_alloc(alloc, &self.store);
                self.heap_mut_log
                    .push(super::temporal::HeapMutLogEntry { alloc });
                if self.options.trace_flow {
                    let b = match &self.hir.exprs[arg.0 as usize] {
                        Expr::Ident { ref_id } => self.hir.references[ref_id.0 as usize].resolved,
                        _ => None,
                    };
                    let ty = self
                        .expr_types
                        .get(arg.0 as usize)
                        .copied()
                        .unwrap_or(TypeStore::UNKNOWN);
                    self.trace_event(
                        b,
                        Some(callee),
                        crate::trace::FlowEventKind::Invalidate {
                            reason: Box::from("mutable call argument"),
                        },
                        ty,
                    );
                }
            }
        }
    }

    pub(super) fn alloc_new_collection(
        &self,
        ctor_name: &str,
        args: &[ExprId],
        env: &mut FlowEnv,
    ) -> Option<HeapFact> {
        match ctor_name {
            "Map" => Some(HeapFact::Collection(CollectionFact::new_map())),
            "Set" => Some(HeapFact::Collection(CollectionFact::new_set())),
            "Array" => {
                if let Some(&arg0) = args.first()
                    && args.len() == 1
                    && let Some(nd) = self.store.as_num_domain(self.expr_types[arg0.0 as usize])
                {
                    return Some(HeapFact::Array(ArrayFact::sparse(nd)));
                }
                let _ = env;
                Some(HeapFact::Array(ArrayFact::literal(args.len())))
            }
            _ => None,
        }
    }
}
