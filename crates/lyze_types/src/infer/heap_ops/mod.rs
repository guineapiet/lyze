mod array;
mod collections;

use lyze_hir::{Expr, ExprId};

use crate::heap::{AllocId, ArrayFact, HeapFact, KeyLit, KeyWitness, ShapeFact};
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
                let ty = if let Expr::Object(props) = self.hir.exprs[arg0.0 as usize].clone() {
                    let obj_ty = self.infer_object_literal_with_opts(&props, None, env, None, true);
                    self.record_expr(arg0, obj_ty);
                    let mut sf = ShapeFact::default();
                    sf.freeze();
                    self.pending_expr_fact = Some((expr_id, HeapFact::Shape(sf)));
                    self.mark_object_readonly(obj_ty)
                } else {
                    self.infer_expr(arg0, env, None)
                };
                if let Some(alloc) = self.expr_alloc_id(arg0, env) {
                    env.heap_mut().mark_frozen(alloc);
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
                    let alloc = env.heap_mut().alloc(HeapFact::Shape(sf));
                    env.heap_mut().set_binding_alloc(b, Some(alloc));
                } else if matches!(self.store.get(ty), Ty::Object(_) | Ty::Array(_)) {
                    let mut sf = ShapeFact::default();
                    sf.freeze();
                    self.pending_expr_fact = Some((expr_id, HeapFact::Shape(sf)));
                }
                let _ = callee;
                let closed = self.store.set_object_open(ty, false);
                return Some(self.store.set_object_frozen(closed, true));
            }
            if prop == "create" && !args.is_empty() {
                let mut first_ty = None;
                for (i, &a) in args.iter().enumerate() {
                    let t = self.infer_expr(a, env, None);
                    if i == 0 {
                        first_ty = Some(t);
                    }
                }
                let _ = callee;
                let obj = self.store.open_object(Vec::new(), None, None);
                if matches!(first_ty.map(|t| self.store.get(t)), Some(Ty::Null)) {
                    return Some(self.store.set_object_null_proto(obj, true));
                }
                return Some(obj);
            }
            if prop == "hasOwn" && args.len() >= 2 {
                let _ = self.infer_expr(args[0], env, None);
                let _ = self.infer_expr(args[1], env, None);
                return Some(TypeStore::BOOLEAN);
            }
        }

        let recv_ty = self.expr_types[receiver.0 as usize];

        let is_array_or_array_union = match self.store.get(recv_ty) {
            Ty::Array(_) => true,
            Ty::Union(members) => members
                .iter()
                .any(|&m| matches!(self.store.get(m), Ty::Array(_))),
            _ => false,
        };
        if matches!(
            prop,
            "push"
                | "unshift"
                | "pop"
                | "shift"
                | "splice"
                | "sort"
                | "reverse"
                | "fill"
                | "copyWithin"
        ) && is_array_or_array_union
        {
            if self.check_frozen_mutation(expr_id, receiver, prop, env) {
                return Some(TypeStore::NEVER);
            }
            if let Some(recv_path) = self.extract_access_path(receiver) {
                env.invalidate_path_children(&recv_path);
            }
            if let Some(alloc) = self.expr_alloc_id(receiver, env) {
                if matches!(prop, "pop" | "shift") {
                    let elem = match self.store.get(recv_ty) {
                        Ty::Array(e) => Some(*e),
                        _ => None,
                    };
                    let mut guaranteed = false;
                    if let Some(HeapFact::Array(af)) = env.heap_mut().get_mut(alloc) {
                        guaranteed = af.pop_or_shift();
                    }
                    self.bump_heap_rev(env, alloc);
                    if let Some(elem) = elem {
                        if elem == TypeStore::NEVER {
                            return Some(TypeStore::UNDEFINED);
                        }
                        return Some(if guaranteed || !self.options.strict {
                            elem
                        } else {
                            self.store.union([elem, TypeStore::UNDEFINED])
                        });
                    }
                } else if matches!(prop, "push" | "unshift") {
                    for &a in args {
                        let _ = self.infer_expr(a, env, None);
                    }
                    if let Some(HeapFact::Array(af)) = env.heap_mut().get_mut(alloc) {
                        let has_spread = matches!(
                            &self.hir.exprs[expr_id.0 as usize],
                            Expr::Call { args: call_args, .. }
                                if call_args.iter().any(|a| a.is_spread())
                        );
                        if has_spread {
                            af.invalidate_len();
                        } else {
                            af.push(args.len());
                        }
                    }
                    self.bump_heap_rev(env, alloc);
                    return Some(TypeStore::NUMBER);
                }
                if let Some(HeapFact::Array(af)) = env.heap_mut().get_mut(alloc) {
                    af.invalidate_len();
                }
                self.bump_heap_rev(env, alloc);
            } else if matches!(prop, "pop" | "shift")
                && args.is_empty()
                && let Some((pid, HeapFact::Array(mut af))) = self.pending_expr_fact.take()
                && pid == receiver
                && af.pop_or_shift()
                && let Ty::Array(elem) = self.store.get(recv_ty).clone()
                && elem != TypeStore::NEVER
            {
                if let Some(mty) =
                    crate::builtins::lookup_member_on_type(&mut self.store, recv_ty, prop)
                {
                    self.record_expr(callee, mty);
                }
                return Some(elem);
            }
        }

        if let Ty::Map(key_ty, val_ty) = self.store.get(recv_ty).clone() {
            let alloc = self.expr_alloc_id(receiver, env);
            match prop {
                "set" if args.len() >= 2 => {
                    let call_args: Vec<lyze_hir::CallArg> =
                        args.iter().map(|&a| lyze_hir::CallArg::Expr(a)).collect();
                    return Some(self.try_infer_map_set(
                        callee, receiver, alloc, key_ty, val_ty, &call_args, env,
                    ));
                }
                "getOrInsert" if args.len() >= 2 => {
                    let call_args: Vec<lyze_hir::CallArg> =
                        args.iter().map(|&a| lyze_hir::CallArg::Expr(a)).collect();
                    let evolved = self.try_infer_map_set(
                        callee, receiver, alloc, key_ty, val_ty, &call_args, env,
                    );
                    let ret_v = match self.store.get(evolved) {
                        Ty::Map(_, v) => *v,
                        _ => val_ty,
                    };
                    if let Some(mty) = crate::builtins::lookup_member_on_type(
                        &mut self.store,
                        evolved,
                        "getOrInsert",
                    ) {
                        self.record_expr(callee, mty);
                    }
                    return Some(ret_v);
                }
                "getOrInsertComputed" if args.len() >= 2 => {
                    return Some(self.try_infer_map_get_or_insert_computed(
                        callee, receiver, alloc, key_ty, val_ty, args, env,
                    ));
                }
                "get" if !args.is_empty() => {
                    let _ = self.infer_expr(args[0], env, None);
                    if let Some(a) = alloc
                        && self.unpopulated_map_probe_allocs.contains(&a)
                    {
                        return Some(TypeStore::UNDEFINED);
                    }
                    if !self.store.is_gradual(val_ty)
                        && !matches!(self.store.get(val_ty), Ty::Unknown)
                        && let Some(get_fn) =
                            crate::builtins::lookup_member_on_type(&mut self.store, recv_ty, "get")
                    {
                        self.record_expr(callee, get_fn);
                    }
                    if matches!(self.hir.exprs[args[0].0 as usize], Expr::Object(_)) {
                        return Some(TypeStore::UNDEFINED);
                    }
                    let mut eff_val_ty = val_ty;
                    if let Some(a) = alloc
                        && let Some(HeapFact::Collection(cf)) = env.heap.get(a)
                    {
                        if (self.store.is_gradual(eff_val_ty)
                            || matches!(self.store.get(eff_val_ty), Ty::Unknown))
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
                    if self.has_map_has_fact(receiver, args[0], env) {
                        let stripped = self.store.remove_undefined(eff_val_ty);
                        return Some(if matches!(self.store.get(stripped), Ty::Never) {
                            eff_val_ty
                        } else {
                            stripped
                        });
                    }
                    if self.options.strict_null() {
                        return Some(self.store.union([eff_val_ty, TypeStore::UNDEFINED]));
                    }
                    return Some(eff_val_ty);
                }
                "delete" if !args.is_empty() => {
                    let key_ty = self.infer_expr(args[0], env, None);
                    if let Some(recv_path) = self.extract_access_path(receiver) {
                        let kf = self.map_key_fact_from_expr(args[0]);
                        env.clear_map_has_for_key(&recv_path, kf.as_ref());
                    }
                    if let Some(a) = alloc {
                        let kw = self.key_witness_from_expr(args[0], env);
                        if let Some(HeapFact::Collection(cf)) =
                            std::sync::Arc::make_mut(&mut env.heap).get_mut(a)
                        {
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
                    if let Some(recv_path) = self.extract_access_path(receiver) {
                        env.clear_map_has_for_recv(&recv_path);
                    }
                    if let Some(a) = alloc {
                        if let Some(HeapFact::Collection(cf)) = env.heap_mut().get_mut(a) {
                            cf.clear();
                        }
                        self.bump_heap_rev(env, a);
                    }
                    return Some(TypeStore::VOID);
                }
                _ => {}
            }
        }

        if let Ty::Set(elem_ty) = self.store.get(recv_ty).clone() {
            let alloc = self.expr_alloc_id(receiver, env);
            match prop {
                "add" if !args.is_empty() => {
                    let set_binding = match self.hir.exprs[receiver.0 as usize] {
                        Expr::Ident { ref_id } => self.hir.references[ref_id.0 as usize]
                            .resolved
                            .filter(|&b| {
                                !self.annotated_var_types.contains_key(&b)
                                    && !matches!(
                                        self.hir.bindings[b.0 as usize].kind,
                                        lyze_hir::BindingKind::Param
                                    )
                                    && !self.jsdoc_map.get(&b).is_some_and(|j| j.type_ann.is_some())
                            }),
                        _ => None,
                    };
                    let elem_is_ph = self.store.is_gradual(elem_ty)
                        || matches!(self.store.get(elem_ty), Ty::Never | Ty::Unknown);
                    let add_ctx = (set_binding.is_none() && !elem_is_ph).then_some(elem_ty);
                    let add_ty = self.infer_expr(args[0], env, add_ctx);
                    let widened_add = self.store.widen_union_literals(add_ty);
                    if let Some(a) = alloc {
                        if let Some(kw) = self.key_witness_from_expr(args[0], env)
                            && let Some(HeapFact::Collection(cf)) = env.heap_mut().get_mut(a)
                        {
                            cf.add_key(kw);
                        }
                        self.bump_heap_rev(env, a);
                    }
                    if let Some(b) = set_binding {
                        if elem_is_ph
                            && !self.store.is_gradual(widened_add)
                            && !matches!(self.store.get(widened_add), Ty::Unknown | Ty::Never)
                        {
                            let evolved = self.store.intern(Ty::Set(widened_add));
                            self.define_binding_both(env, b, evolved);
                            return Some(evolved);
                        }
                        if !elem_is_ph
                            && !self.store.is_gradual(widened_add)
                            && !matches!(self.store.get(widened_add), Ty::Unknown | Ty::Never)
                            && !self.store.is_assignable(widened_add, elem_ty)
                        {
                            let widened_elem = self.store.union([elem_ty, widened_add]);
                            let evolved = self.store.intern(Ty::Set(widened_elem));
                            self.define_binding_both(env, b, evolved);
                            return Some(evolved);
                        }
                    } else if !elem_is_ph && !self.store.is_assignable(add_ty, elem_ty) {
                        let actual_fmt = self.store.display_concise(add_ty);
                        let expected_fmt = self.store.display_concise(elem_ty);
                        self.emit(
                            TypeDiagCode::TypeMismatch,
                            args[0],
                            format!(
                                "Argument of type `{actual_fmt}` is not assignable to parameter `value` of type `{expected_fmt}`"
                            ),
                            None,
                        );
                    }
                    return Some(recv_ty);
                }
                "delete" if !args.is_empty() => {
                    let key_ty = self.infer_expr(args[0], env, None);
                    if let Some(a) = alloc {
                        let kw = self.key_witness_from_expr(args[0], env);
                        if let Some(HeapFact::Collection(cf)) =
                            std::sync::Arc::make_mut(&mut env.heap).get_mut(a)
                        {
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
                    if let Some(recv_path) = self.extract_access_path(receiver) {
                        env.clear_map_has_for_recv(&recv_path);
                    }
                    if let Some(a) = alloc {
                        if let Some(HeapFact::Collection(cf)) = env.heap_mut().get_mut(a) {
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
            && !matches!(
                &self.hir.exprs[expr_id.0 as usize],
                Expr::Call { args: call_args, .. }
                    if call_args.iter().any(|a| a.is_spread())
            )
        {
            if args.is_empty() {
                self.pending_expr_fact = Some((expr_id, HeapFact::Array(ArrayFact::literal(1))));
                if let Some(mty) =
                    crate::builtins::lookup_member_on_type(&mut self.store, recv_ty, prop)
                {
                    self.record_expr(callee, mty);
                }
                return Some(self.store.array(TypeStore::STRING));
            }
            if args.len() == 1 {
                let delim_ty = self.infer_expr(args[0], env, None);
                match self.store.get(delim_ty).clone() {
                    Ty::StringLiteral(delim) => {
                        let fact = ArrayFact::from_split(&sd, &delim);
                        self.pending_expr_fact = Some((expr_id, HeapFact::Array(fact)));
                    }
                    Ty::RefinedString(d)
                        if d.len.min_bound().is_some_and(|b| {
                            matches!(b.val, crate::domain::BoundVal::Finite(bits) if f64::from_bits(bits) >= 1.0)
                        }) => {
                        let fact = ArrayFact {
                            dense: true,
                            len: crate::domain::NumDomain::range(
                                crate::domain::Bound::finite(1.0, true),
                                crate::domain::Bound::pos_inf(false),
                                true,
                                crate::domain::NanState::Absent,
                            ),
                        };
                        self.pending_expr_fact = Some((expr_id, HeapFact::Array(fact)));
                    }
                    _ => {}
                }
                if let Some(mty) =
                    crate::builtins::lookup_member_on_type(&mut self.store, recv_ty, prop)
                {
                    self.record_expr(callee, mty);
                }
                return Some(self.store.array(TypeStore::STRING));
            }
        }

        None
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
        let base_recv_ty = if matches!(self.hir.exprs[receiver.0 as usize], Expr::Super) {
            self.this_stack
                .last()
                .copied()
                .unwrap_or(self.expr_types[receiver.0 as usize])
        } else {
            self.expr_types[receiver.0 as usize]
        };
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
                let mut names: Vec<&str> = errs.iter().map(|e| e.display_name()).collect();
                names.sort();
                names.dedup();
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
                        if let Some(nom) = self.store.stdlib_nominal_by_name(e.display_name())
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
                && let Some(HeapFact::Instance(inst)) = env.heap_mut().get_mut(alloc)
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

        if let Some(clamped) = self.clamp_summary_return(summary, method_sig.ret, eval_res.ret) {
            return Some(clamped);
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
                && let Some(HeapFact::Instance(inst)) = env.heap_mut().get_mut(alloc)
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

        if let Expr::Member {
            object: recv, prop, ..
        } = &self.hir.exprs[callee.0 as usize]
            && matches!(self.hir.exprs[recv.0 as usize], Expr::This)
            && let Some(method_map) = self.method_mutated_this_fields_stack.last()
            && let Some(Some(mutated_fields)) = method_map.get(prop)
        {
            let this_path = crate::infer::flow::AccessPath {
                root: crate::infer::flow::AccessRoot::This,
                props: Vec::new(),
            };
            for f in mutated_fields {
                if let Some(fp) = this_path.extend(f.clone()) {
                    env.invalidate_path_prefix(&fp);
                }
            }
            return;
        }

        let preserve_this_private = !matches!(
            &self.hir.exprs[callee.0 as usize],
            Expr::Member { object, .. } if matches!(self.hir.exprs[object.0 as usize], Expr::This)
        );
        let saved_this_private: Vec<_> = if preserve_this_private {
            env.path_narrowings
                .iter()
                .filter(|(p, _)| {
                    matches!(p.root, crate::infer::flow::AccessRoot::This)
                        && p.props.first().is_some_and(|f| f.starts_with('#'))
                })
                .map(|(p, &t)| (p.clone(), t))
                .collect()
        } else {
            Vec::new()
        };

        if let Some(sum) = callee_sig.and_then(|s| s.summary.as_ref()) {
            let calls_any_method = sum.params.iter().any(|c| c.calls_methods);
            if calls_any_method {
                let passes_closure = args.iter().any(|&a| {
                    matches!(self.hir.exprs[a.0 as usize], Expr::Function(_))
                        || matches!(
                            self.store.get(self.expr_types[a.0 as usize]),
                            Ty::Callable(_)
                        )
                });
                if passes_closure {
                    env.path_narrowings.clear();
                } else {
                    if let Expr::Member { object: recv, .. } = self.hir.exprs[callee.0 as usize]
                        && let Some(recv_path) = self.extract_access_path(recv)
                    {
                        env.invalidate_path_children(&recv_path);
                    }
                    for &arg in args {
                        if let Some(arg_path) = self.extract_access_path(arg) {
                            env.invalidate_path_children(&arg_path);
                        }
                    }
                }
            } else {
                for (i, &arg) in args.iter().enumerate() {
                    let is_mutated_param = sum.params.get(i).is_some_and(|c| {
                        !matches!(c.mutation, crate::summary::ParamMutation::ReadOnly)
                    }) || sum
                        .param_field_deltas
                        .iter()
                        .any(|(pidx, _, _)| *pidx as usize == i);
                    if is_mutated_param && let Some(path) = self.extract_access_path(arg) {
                        env.invalidate_path_children(&path);
                    }
                }
                if !sum.this_field_deltas.is_empty()
                    && let Expr::Member { object: recv, .. } = self.hir.exprs[callee.0 as usize]
                    && let Some(recv_path) = self.extract_access_path(recv)
                {
                    for (prop, _) in &sum.this_field_deltas {
                        if let Some(fp) = recv_path.extend(prop.clone()) {
                            env.invalidate_path_prefix(&fp);
                        }
                    }
                }
            }
        } else if let Expr::Member { object: recv, .. } = self.hir.exprs[callee.0 as usize]
            && !args
                .iter()
                .any(|&a| matches!(self.hir.exprs[a.0 as usize], Expr::Function(_)))
        {
            if let Some(recv_path) = self.extract_access_path(recv) {
                env.invalidate_path_children(&recv_path);
            }
            for &arg in args {
                if let Some(arg_path) = self.extract_access_path(arg) {
                    env.invalidate_path_children(&arg_path);
                }
            }
        } else {
            env.path_narrowings.clear();
        }
        for (p, t) in saved_this_private {
            env.path_narrowings.entry(p).or_insert(t);
        }

        let is_readonly_builtin = self.is_readonly_builtin_call(callee);
        for (i, &arg) in args.iter().enumerate() {
            let Some(alloc) = self.expr_alloc_id(arg, env) else {
                continue;
            };
            if env.heap.is_frozen(alloc) {
                continue;
            }
            let is_safe_readonly = is_readonly_builtin
                || callee_sig
                    .and_then(|s| s.summary.as_ref())
                    .and_then(|sum| sum.params.get(i))
                    .is_some_and(|c| {
                        matches!(c.mutation, crate::summary::ParamMutation::ReadOnly)
                            && !c.calls_methods
                    });
            if !is_safe_readonly {
                env.heap_mut().invalidate_alloc(alloc, &self.store);
                self.heap_mut_log
                    .push(super::lifecycle::HeapMutLogEntry { alloc });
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
}
