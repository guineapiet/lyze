mod cmp;

use lyze_hir::{AssignTarget, BinaryOp, BindingId, Expr, ExprId, LogicalOp, UnaryOp};

use crate::builtins::lookup_member_on_type;
use crate::domain::CmpMask;
use crate::summary::SymNode;
use crate::ty::{Ty, TypeId};

use super::flow::{AccessPath, AccessRoot};
use super::{FlowEnv, InferCtx, StoredPredicate};

const MAX_PREDICATE_DEPTH: u8 = 4;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum NarrowTarget {
    Binding(BindingId),
    Path(AccessPath),
}

impl<'a> InferCtx<'a> {
    pub(super) fn extract_access_path(&self, expr_id: ExprId) -> Option<AccessPath> {
        match &self.hir.exprs[expr_id.0 as usize] {
            Expr::This | Expr::Super => Some(AccessPath {
                root: AccessRoot::This,
                props: Vec::new(),
            }),
            Expr::Ident { ref_id } => self.hir.references[ref_id.0 as usize]
                .resolved
                .map(AccessPath::binding),
            Expr::Member { object, prop, .. } => {
                let base = self.extract_access_path(*object)?;
                base.extend(prop.clone())
            }
            Expr::Assign { target, .. } => match target {
                AssignTarget::Binding {
                    binding: Some(b), ..
                } => Some(AccessPath::binding(*b)),
                AssignTarget::Member { object, prop } => {
                    let base = self.extract_access_path(*object)?;
                    base.extend(prop.clone())
                }
                _ => None,
            },
            _ => None,
        }
    }

    pub(super) fn extract_binding_or_member(&self, expr_id: ExprId) -> Option<NarrowTarget> {
        let path = self.extract_access_path(expr_id)?;
        if path.props.is_empty() {
            match path.root {
                AccessRoot::Binding(b) => Some(NarrowTarget::Binding(b)),
                AccessRoot::This => None,
            }
        } else {
            Some(NarrowTarget::Path(path))
        }
    }

    pub(super) fn capture_predicate_alias(
        &self,
        binding: BindingId,
        expr_id: ExprId,
        env: &mut FlowEnv,
    ) {
        if !self.is_predicate_expr(expr_id, 0) {
            return;
        }
        let mut refs = Vec::new();
        self.collect_predicate_bindings(expr_id, 0, &mut refs);
        refs.sort_by_key(|b| b.0);
        refs.dedup();
        if refs.is_empty() {
            return;
        }
        let rev_stamps = refs.into_iter().map(|b| (b, env.get_rev(b))).collect();
        env.predicate_aliases.insert(
            binding,
            StoredPredicate {
                expr_id,
                rev_stamps,
            },
        );
    }

    fn is_predicate_expr(&self, expr_id: ExprId, depth: u8) -> bool {
        if depth > MAX_PREDICATE_DEPTH {
            return false;
        }
        match &self.hir.exprs[expr_id.0 as usize] {
            Expr::Binary { op, .. } => matches!(
                op,
                BinaryOp::StrictEq
                    | BinaryOp::StrictNeq
                    | BinaryOp::Eq
                    | BinaryOp::Neq
                    | BinaryOp::Lt
                    | BinaryOp::Lte
                    | BinaryOp::Gt
                    | BinaryOp::Gte
                    | BinaryOp::Instanceof
                    | BinaryOp::In
            ),
            Expr::Call { callee, .. } => {
                if let Expr::Member { object, prop, .. } = &self.hir.exprs[callee.0 as usize] {
                    if &**prop == "isArray"
                        && let Expr::Ident { ref_id } = &self.hir.exprs[object.0 as usize]
                        && &*self.hir.references[ref_id.0 as usize].name == "Array"
                    {
                        return true;
                    }
                    if matches!(
                        &**prop,
                        "isFinite" | "isInteger" | "isSafeInteger" | "isNaN"
                    ) && let Expr::Ident { ref_id } = &self.hir.exprs[object.0 as usize]
                        && &*self.hir.references[ref_id.0 as usize].name == "Number"
                    {
                        return true;
                    }
                    if matches!(&**prop, "startsWith" | "endsWith" | "includes" | "test") {
                        return true;
                    }
                }
                false
            }
            Expr::Unary {
                op: UnaryOp::Not,
                arg,
            } => self.is_predicate_expr(*arg, depth + 1),
            Expr::Logical {
                op: LogicalOp::And | LogicalOp::Or,
                left,
                right,
            } => {
                self.is_predicate_expr(*left, depth + 1)
                    || self.is_predicate_expr(*right, depth + 1)
            }
            _ => false,
        }
    }

    fn collect_predicate_bindings(&self, expr_id: ExprId, depth: u8, out: &mut Vec<BindingId>) {
        if depth > MAX_PREDICATE_DEPTH {
            return;
        }
        match &self.hir.exprs[expr_id.0 as usize] {
            Expr::Ident { ref_id } => {
                if let Some(b) = self.hir.references[ref_id.0 as usize].resolved {
                    out.push(b);
                }
            }
            Expr::Member { object, .. } => {
                self.collect_predicate_bindings(*object, depth + 1, out);
            }
            Expr::Unary { arg, .. } => {
                self.collect_predicate_bindings(*arg, depth + 1, out);
            }
            Expr::Binary { left, right, .. } | Expr::Logical { left, right, .. } => {
                self.collect_predicate_bindings(*left, depth + 1, out);
                self.collect_predicate_bindings(*right, depth + 1, out);
            }
            Expr::Call { args, .. } => {
                for &arg in args {
                    self.collect_predicate_bindings(arg.expr_id(), depth + 1, out);
                }
            }
            Expr::Sequence(exprs) => {
                for &e in exprs {
                    self.collect_predicate_bindings(e, depth + 1, out);
                }
            }
            _ => {}
        }
    }

    fn collect_and_conjuncts(&self, expr_id: ExprId, depth: u8, out: &mut Vec<ExprId>) {
        if depth < MAX_PREDICATE_DEPTH
            && let Expr::Logical {
                op: LogicalOp::And,
                left,
                right,
            } = self.hir.exprs[expr_id.0 as usize]
        {
            self.collect_and_conjuncts(left, depth + 1, out);
            self.collect_and_conjuncts(right, depth + 1, out);
            return;
        }
        out.push(expr_id);
    }

    fn predicate_stamps_fresh(
        &self,
        expr_id: ExprId,
        stamps: &[(BindingId, u32)],
        env: &FlowEnv,
    ) -> bool {
        let mut refs = Vec::new();
        self.collect_predicate_bindings(expr_id, 0, &mut refs);
        refs.into_iter().all(|b| {
            stamps
                .iter()
                .find(|(sb, _)| *sb == b)
                .is_some_and(|(_, rev)| env.get_rev(b) == *rev)
        })
    }

    pub(super) fn apply_condition_narrowing(
        &mut self,
        expr_id: ExprId,
        truthy: bool,
        env: &mut FlowEnv,
    ) {
        if self.options.trace_flow {
            let label = if truthy {
                "if (cond)".into()
            } else {
                "else (!cond)".into()
            };
            let prev = self.current_narrow_cond.replace((Some(expr_id), label));
            self.apply_condition_narrowing_depth(expr_id, truthy, env, 0);
            self.current_narrow_cond = prev;
        } else {
            self.apply_condition_narrowing_depth(expr_id, truthy, env, 0);
        }
    }

    fn apply_condition_narrowing_depth(
        &mut self,
        expr_id: ExprId,
        truthy: bool,
        env: &mut FlowEnv,
        depth: u8,
    ) {
        if depth > MAX_PREDICATE_DEPTH {
            return;
        }
        let expr = self.hir.exprs[expr_id.0 as usize].clone();
        match expr {
            Expr::Unary {
                op: UnaryOp::Not,
                arg,
            } => {
                self.apply_condition_narrowing_depth(arg, !truthy, env, depth + 1);
            }
            Expr::Logical {
                op: LogicalOp::And,
                left,
                right,
            } => {
                if truthy {
                    self.apply_condition_narrowing_depth(left, true, env, depth + 1);
                    self.apply_condition_narrowing_depth(right, true, env, depth + 1);
                }
            }
            Expr::Logical {
                op: LogicalOp::Or,
                left,
                right,
            } => {
                if !truthy {
                    self.apply_condition_narrowing_depth(left, false, env, depth + 1);
                    self.apply_condition_narrowing_depth(right, false, env, depth + 1);
                }
            }
            Expr::Binary { op, left, right } => {
                self.apply_binary_narrowing(expr_id, op, left, right, truthy, env);
            }
            Expr::Call { callee, args, .. } => {
                self.apply_return_arm_delta_narrowing(expr_id, truthy, env);
                if let Expr::Member { object, prop, .. } = self.hir.exprs[callee.0 as usize].clone()
                    && let Some(&arg0) = args.first()
                {
                    let arg0 = arg0.expr_id();
                    if &*prop == "has"
                        && truthy
                        && let Some(alloc) = self.expr_alloc_id(object, env)
                        && let Some(kw) = self.key_witness_from_expr(arg0, env)
                        && let Some(crate::heap::HeapFact::Collection(cf)) = env.heap.get_mut(alloc)
                    {
                        cf.add_key(kw);
                        return;
                    }
                    if &*prop == "hasOwn"
                        && truthy
                        && args.len() >= 2
                        && let Expr::Ident { ref_id } = &self.hir.exprs[object.0 as usize]
                        && &*self.hir.references[ref_id.0 as usize].name == "Object"
                        && let Some(alloc) = self.expr_alloc_id(arg0, env)
                        && let Some(kw) = self.key_witness_from_expr(args[1].expr_id(), env)
                    {
                        env.heap.record_has_key(alloc, kw);
                        return;
                    }
                    if &*prop == "isArray"
                        && let Expr::Ident { ref_id } = &self.hir.exprs[object.0 as usize]
                        && &*self.hir.references[ref_id.0 as usize].name == "Array"
                        && let Some(target) = self.extract_binding_or_member(arg0)
                    {
                        let cur = self.get_target_type(&target, env);
                        let next = if truthy {
                            self.filter_array_type(cur)
                        } else {
                            self.exclude_array_type(cur)
                        };
                        self.set_target_type(&target, next, env);
                        return;
                    }
                    if let Expr::Ident { ref_id } = &self.hir.exprs[object.0 as usize]
                        && &*self.hir.references[ref_id.0 as usize].name == "Number"
                        && self.hir.references[ref_id.0 as usize].resolved.is_none()
                        && let Some(target) = self.extract_binding_or_member(arg0)
                    {
                        let cur = self.get_target_type(&target, env);
                        if let Some(nd) = self.store.as_num_domain(cur) {
                            let next_nd = match &*prop {
                                "isFinite" => Some(nd.narrow_is_finite(truthy)),
                                "isInteger" => Some(nd.narrow_is_integer(truthy)),
                                "isSafeInteger" => Some(nd.narrow_is_safe_integer(truthy)),
                                "isNaN" => Some(nd.narrow_is_nan(truthy)),
                                _ => None,
                            };
                            if let Some(nnd) = next_nd {
                                let next = self.store.refined_number(nnd);
                                self.set_target_type(&target, next, env);
                                return;
                            }
                        }
                    }
                    if matches!(&*prop, "startsWith" | "endsWith" | "includes")
                        && let Some(target) = self.extract_binding_or_member(object)
                        && let Expr::Str(lit) = self.hir.exprs[arg0.0 as usize].clone()
                    {
                        let cur = self.get_target_type(&target, env);
                        if let Some(sd) = self.store.as_str_domain(cur) {
                            let next_sd = match &*prop {
                                "startsWith" => sd.narrow_starts_with(&lit, truthy),
                                "endsWith" => sd.narrow_ends_with(&lit, truthy),
                                "includes" => sd.narrow_includes(&lit, truthy),
                                _ => unreachable!(),
                            };
                            let next = self.store.refined_string(next_sd);
                            self.set_target_type(&target, next, env);
                            return;
                        }
                    }
                    if &*prop == "test"
                        && let Expr::RegExp { pattern, flags } =
                            self.hir.exprs[object.0 as usize].clone()
                        && let Some(target) = self.extract_binding_or_member(arg0)
                    {
                        let cur = self.get_target_type(&target, env);
                        if let Some(sd) = self.store.as_str_domain(cur) {
                            let next_sd = sd.narrow_regex_test(&pattern, &flags, truthy);
                            let next = self.store.refined_string(next_sd);
                            self.set_target_type(&target, next, env);
                        }
                        return;
                    }
                }
                let callee_ty = self.expr_types[callee.0 as usize];
                if let Ty::Callable(c) = self.store.get(callee_ty).clone()
                    && let Some(sig) = c.call_sigs.first()
                    && let Some(summary) = sig.summary.clone()
                    && let Some((wt, wf)) = summary.pred_corr
                {
                    let guard = if truthy { wt } else { wf };
                    for atom in summary.bdd.extract_conjuncts(guard) {
                        if let Some(SymNode::Param(pidx)) =
                            summary.nodes.get(atom.primary_sym().0 as usize)
                            && let Some(&arg_expr) = args.get(*pidx as usize)
                            && let Some(target) = self.extract_binding_or_member(arg_expr.expr_id())
                        {
                            self.apply_guard_atom_narrowing(&target, &atom, env);
                        }
                    }
                }
            }
            Expr::Ident { ref_id } => {
                if let Some(b) = self.hir.references[ref_id.0 as usize].resolved {
                    if let Some(pred) = env.predicate_aliases.get(&b).cloned() {
                        if truthy {
                            let mut conjuncts = Vec::new();
                            self.collect_and_conjuncts(pred.expr_id, 0, &mut conjuncts);
                            for c in conjuncts {
                                if self.predicate_stamps_fresh(c, &pred.rev_stamps, env) {
                                    self.apply_condition_narrowing_depth(c, true, env, depth + 1);
                                }
                            }
                        } else if pred
                            .rev_stamps
                            .iter()
                            .all(|(rb, rev)| env.get_rev(*rb) == *rev)
                        {
                            self.apply_condition_narrowing_depth(
                                pred.expr_id,
                                false,
                                env,
                                depth + 1,
                            );
                        }
                    }
                    let cur = env.get_binding(b);
                    let next = if truthy {
                        self.store.keep_truthy(cur)
                    } else {
                        self.store.keep_falsy(cur)
                    };
                    env.narrow_binding(b, next);
                    if let Some(alias_path) = env.resolve_path_alias(b)
                        && !alias_path.props.is_empty()
                    {
                        env.narrow_path(alias_path, next);
                    }
                    for (target_b, narrowed_ty) in env.fresh_flag_implications(b, truthy) {
                        env.narrow_binding(target_b, narrowed_ty);
                    }
                }
            }
            _ => {
                if let Some(target) = self.extract_binding_or_member(expr_id) {
                    let cur = self.get_target_type(&target, env);
                    let next = if truthy {
                        self.store.keep_truthy(cur)
                    } else {
                        self.store.keep_falsy(cur)
                    };
                    self.set_target_type(&target, next, env);
                }
            }
        }
    }

    pub(super) fn record_if_flag_implications(
        &self,
        test: ExprId,
        then_env: &FlowEnv,
        else_env: &FlowEnv,
        env: &mut FlowEnv,
    ) {
        if then_env.terminated || else_env.terminated {
            return;
        }
        let flag_info = match &self.hir.exprs[test.0 as usize] {
            Expr::Ident { ref_id } => self.hir.references[ref_id.0 as usize]
                .resolved
                .map(|b| (b, true)),
            Expr::Unary {
                op: UnaryOp::Not,
                arg,
            } => match &self.hir.exprs[arg.0 as usize] {
                Expr::Ident { ref_id } => self.hir.references[ref_id.0 as usize]
                    .resolved
                    .map(|b| (b, false)),
                _ => None,
            },
            _ => None,
        };
        let Some((flag_b, is_pos)) = flag_info else {
            return;
        };
        let f_rev = env.get_rev(flag_b);
        let len = then_env.bindings.len().min(else_env.bindings.len());
        for i in 0..len {
            let target_b = BindingId(i as u32);
            if target_b == flag_b {
                continue;
            }
            let tt = then_env.bindings[i];
            let et = else_env.bindings[i];
            if tt == et {
                continue;
            }
            let t_null = self.store.is_nullable(tt);
            let e_null = self.store.is_nullable(et);
            if !t_null && e_null && !matches!(self.store.get(tt), Ty::Never | Ty::Unknown) {
                env.record_flag_implication(super::flow::FlagImplication {
                    flag: flag_b,
                    flag_rev: f_rev,
                    polarity: is_pos,
                    target: target_b,
                    target_rev: env.get_rev(target_b),
                    narrowed_ty: tt,
                });
            } else if !e_null && t_null && !matches!(self.store.get(et), Ty::Never | Ty::Unknown) {
                env.record_flag_implication(super::flow::FlagImplication {
                    flag: flag_b,
                    flag_rev: f_rev,
                    polarity: !is_pos,
                    target: target_b,
                    target_rev: env.get_rev(target_b),
                    narrowed_ty: et,
                });
            }
        }
    }

    fn apply_binary_narrowing(
        &mut self,
        expr_id: ExprId,
        op: BinaryOp,
        left: ExprId,
        right: ExprId,
        truthy: bool,
        env: &mut FlowEnv,
    ) {
        match op {
            BinaryOp::StrictEq | BinaryOp::StrictNeq => {
                let eq = if matches!(op, BinaryOp::StrictEq) {
                    truthy
                } else {
                    !truthy
                };
                if self.apply_typeof_narrowing(left, right, eq, env) {
                    return;
                }
                if self.apply_typeof_narrowing(right, left, eq, env) {
                    return;
                }
                let l_ty = self.expr_types[left.0 as usize];
                let r_ty = self.expr_types[right.0 as usize];
                if let Some(target) = self.extract_binding_or_member(left) {
                    self.apply_equality_narrowing(&target, r_ty, eq, env);
                } else if let Some(target) = self.extract_binding_or_member(right) {
                    self.apply_equality_narrowing(&target, l_ty, eq, env);
                }
            }
            BinaryOp::Lt | BinaryOp::Lte | BinaryOp::Gt | BinaryOp::Gte => {
                self.record_upper_bound_from_condition(expr_id, truthy, env);
                let raw_mask = match op {
                    BinaryOp::Lt => CmpMask::lt(),
                    BinaryOp::Lte => CmpMask::lte(),
                    BinaryOp::Gt => CmpMask::gt(),
                    BinaryOp::Gte => CmpMask::gte(),
                    _ => unreachable!(),
                };
                let mask = if truthy {
                    raw_mask
                } else {
                    raw_mask.complement()
                };
                let flip = |m: CmpMask| -> CmpMask {
                    let mut bits = m.0 & (CmpMask::EQ | CmpMask::UNORD);
                    if m.has(CmpMask::LT) {
                        bits |= CmpMask::GT;
                    }
                    if m.has(CmpMask::GT) {
                        bits |= CmpMask::LT;
                    }
                    CmpMask(bits)
                };
                let l_ty = self.expr_types[left.0 as usize];
                let r_ty = self.expr_types[right.0 as usize];
                if let Some(target) = self.extract_binding_or_member(left) {
                    self.apply_relational_narrowing(&target, r_ty, mask, env);
                } else if let Some(target) = self.extract_binding_or_member(right) {
                    self.apply_relational_narrowing(&target, l_ty, flip(mask), env);
                }
            }
            BinaryOp::Eq | BinaryOp::Neq => {
                let eq = if matches!(op, BinaryOp::Eq) {
                    truthy
                } else {
                    !truthy
                };
                if self.apply_typeof_narrowing(left, right, eq, env) {
                    return;
                }
                if self.apply_typeof_narrowing(right, left, eq, env) {
                    return;
                }
                let l_ty = self.expr_types[left.0 as usize];
                let r_ty = self.expr_types[right.0 as usize];
                let r_nullish = matches!(self.store.get(r_ty), Ty::Null | Ty::Undefined);
                let l_nullish = matches!(self.store.get(l_ty), Ty::Null | Ty::Undefined);
                if r_nullish && let Some(target) = self.extract_binding_or_member(left) {
                    let cur = self.get_target_type(&target, env);
                    let next = if eq {
                        self.keep_nullish(cur)
                    } else {
                        self.store.remove_nullish(cur)
                    };
                    self.set_target_type(&target, next, env);
                } else if l_nullish && let Some(target) = self.extract_binding_or_member(right) {
                    let cur = self.get_target_type(&target, env);
                    let next = if eq {
                        self.keep_nullish(cur)
                    } else {
                        self.store.remove_nullish(cur)
                    };
                    self.set_target_type(&target, next, env);
                }
            }
            BinaryOp::Instanceof => {
                if let Some(target) = self.extract_binding_or_member(left)
                    && let Some(inst_ty) = self.resolve_ctor_instance(right)
                {
                    let cur = self.get_target_type(&target, env);
                    let next = if truthy {
                        inst_ty
                    } else {
                        self.exclude_assignable(cur, inst_ty)
                    };
                    self.set_target_type(&target, next, env);
                }
            }
            BinaryOp::In => {
                if let Expr::Str(prop_name) = self.hir.exprs[left.0 as usize].clone()
                    && let Some(target) = self.extract_binding_or_member(right)
                {
                    let cur = self.get_target_type(&target, env);
                    if let Ty::Union(members) = self.store.get(cur).clone() {
                        let kept: Vec<TypeId> = members
                            .into_iter()
                            .filter(|&m| {
                                let has =
                                    lookup_member_on_type(&mut self.store, m, &prop_name).is_some();
                                if truthy { has } else { !has }
                            })
                            .collect();
                        if !kept.is_empty() {
                            let next = self.store.union(kept);
                            self.set_target_type(&target, next, env);
                        }
                    }
                }
            }
            _ => {}
        }
    }
}
