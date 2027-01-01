mod cmp;
pub(in crate::infer) mod map_has;
mod path;

use lyze_hir::{BinaryOp, Expr, ExprId, LogicalOp, UnaryOp};

use crate::builtins::lookup_member_on_type;
use crate::domain::CmpMask;
use crate::summary::SymNode;
use crate::ty::{Ty, TypeId, TypeStore};

use super::flow::{AccessPath, AccessRoot};
use super::{FlowEnv, InferCtx};

const MAX_PREDICATE_DEPTH: u8 = 16;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum NarrowTarget {
    Binding(lyze_hir::BindingId),
    Path(AccessPath),
}

impl<'a> InferCtx<'a> {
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
                } else {
                    let mut left_env = env.clone();
                    self.apply_condition_narrowing_depth(left, false, &mut left_env, depth + 1);
                    let mut right_env = env.clone();
                    self.apply_condition_narrowing_depth(left, true, &mut right_env, depth + 1);
                    self.apply_condition_narrowing_depth(right, false, &mut right_env, depth + 1);
                    *env = left_env.join(&right_env, &mut self.store);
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
                } else {
                    let mut left_env = env.clone();
                    self.apply_condition_narrowing_depth(left, true, &mut left_env, depth + 1);
                    let mut right_env = env.clone();
                    self.apply_condition_narrowing_depth(left, false, &mut right_env, depth + 1);
                    self.apply_condition_narrowing_depth(right, true, &mut right_env, depth + 1);
                    *env = left_env.join(&right_env, &mut self.store);
                }
            }
            Expr::Binary { op, left, right } => {
                self.apply_binary_narrowing(expr_id, op, left, right, truthy, env, depth);
            }
            Expr::Call { callee, args, .. } => {
                self.apply_return_arm_delta_narrowing(expr_id, truthy, env);
                if let Expr::Member { object, prop, .. } = self.hir.exprs[callee.0 as usize].clone()
                    && let Some(&arg0) = args.first()
                {
                    let arg0 = arg0.expr_id();
                    if &*prop == "has" && truthy {
                        let mut matched_alloc = false;
                        if let Some(alloc) = self.expr_alloc_id(object, env)
                            && let Some(kw) = self.key_witness_from_expr(arg0, env)
                            && let Some(crate::heap::HeapFact::Collection(cf)) =
                                env.heap_mut().get_mut(alloc)
                        {
                            cf.add_key(kw);
                            matched_alloc = true;
                        }
                        self.record_map_has_fact(object, arg0, env);
                        if matched_alloc {
                            return;
                        }
                        if let Some(recv_ty) = self.expr_types.get(object.0 as usize).copied()
                            && self.is_map_like_ty(recv_ty)
                        {
                            return;
                        }
                    }
                    if &*prop == "hasOwn"
                        && truthy
                        && args.len() >= 2
                        && let Expr::Ident { ref_id } = &self.hir.exprs[object.0 as usize]
                        && &*self.hir.references[ref_id.0 as usize].name == "Object"
                        && let Some(alloc) = self.expr_alloc_id(arg0, env)
                        && let Some(kw) = self.key_witness_from_expr(args[1].expr_id(), env)
                    {
                        env.heap_mut().record_has_key(alloc, kw);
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
                                _ => return,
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
                {
                    if let Some((pidx, Some(pred_ty), false)) = sig.type_predicate
                        && let Some(&arg_expr) = args.get(pidx as usize)
                        && let Some(target) = self.extract_binding_or_member(arg_expr.expr_id())
                    {
                        let pred_ty = self.store.substitute_type_params(pred_ty, &[]);
                        let cur = self.get_target_type(&target, env);
                        let next = if truthy {
                            let met = self.store.meet(cur, pred_ty);
                            if met == TypeStore::NEVER {
                                pred_ty
                            } else {
                                met
                            }
                        } else {
                            self.exclude_assignable(cur, pred_ty)
                        };
                        self.set_target_type(&target, next, env);
                        return;
                    }
                    if let Some(summary) = sig.summary.clone()
                        && let Some((wt, wf)) = summary.pred_corr
                    {
                        let guard = if truthy { wt } else { wf };
                        for atom in summary.bdd.extract_conjuncts(guard) {
                            if let Some(SymNode::Param(pidx)) =
                                summary.nodes.get(atom.primary_sym().0 as usize)
                                && let Some(&arg_expr) = args.get(*pidx as usize)
                                && let Some(target) =
                                    self.extract_binding_or_member(arg_expr.expr_id())
                            {
                                self.apply_guard_atom_narrowing(&target, &atom, env);
                            }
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
                let mut opt_bases = Vec::new();
                self.collect_optional_bases(expr_id, &mut opt_bases);
                let has_opt = !opt_bases.is_empty();
                if truthy {
                    for base in opt_bases.into_iter().rev() {
                        let cur = self.get_target_type(&base, env);
                        if !matches!(self.store.get(cur), Ty::Error) && self.store.is_nullable(cur)
                        {
                            let next = self.store.remove_nullish(cur);
                            let base_path = match &base {
                                NarrowTarget::Binding(b) => AccessPath::binding(*b),
                                NarrowTarget::Path(p) => p.clone(),
                            };
                            env.invalidate_path_children(&base_path);
                            self.set_target_type(&base, next, env);
                        }
                    }
                }
                if (truthy || !has_opt)
                    && let Some(target) = self.extract_binding_or_member(expr_id)
                {
                    let cur = self.get_target_type(&target, env);
                    let mut next = if truthy {
                        self.store.keep_truthy(cur)
                    } else {
                        self.store.keep_falsy(cur)
                    };
                    if truthy
                        && !self.options.strict
                        && next == TypeStore::NEVER
                        && matches!(self.store.get(cur), Ty::Null)
                        && matches!(
                            &target,
                            NarrowTarget::Path(p)
                                if p.root == AccessRoot::This && p.props.len() == 1
                        )
                    {
                        next = TypeStore::DYNAMIC_OPEN_PROP;
                    }
                    self.set_target_type(&target, next, env);
                    if let NarrowTarget::Path(ref path) = target
                        && !path.props.is_empty()
                    {
                        self.narrow_parent_union_by_truthiness(path, truthy, env);
                    }
                }
            }
        }
    }

    fn narrow_parent_union_by_truthiness(
        &mut self,
        path: &AccessPath,
        truthy: bool,
        env: &mut FlowEnv,
    ) {
        let Some((prop, parent_props)) = path.props.split_last() else {
            return;
        };
        let parent_target = if parent_props.is_empty() {
            match path.root {
                AccessRoot::Binding(b) => NarrowTarget::Binding(b),
                _ => return,
            }
        } else {
            NarrowTarget::Path(AccessPath {
                root: path.root.clone(),
                props: parent_props.to_vec(),
            })
        };
        let parent_ty = self.get_target_type(&parent_target, env);
        let parent_ty = self.store.unwrap_recursive_alias(parent_ty);
        let Ty::Union(members) = self.store.get(parent_ty).clone() else {
            return;
        };
        let orig_len = members.len();
        let kept: Vec<TypeId> = members
            .into_iter()
            .filter(|&m| {
                let m_unwrapped = self.store.unwrap_recursive_alias(m);
                if let Some(p_ty) = lookup_member_on_type(&mut self.store, m_unwrapped, prop) {
                    let is_opt = matches!(
                        self.store.get(m_unwrapped),
                        Ty::Object(o)
                            if o.properties.iter().any(|p| p.name == *prop && p.optional)
                    );
                    let eff = if is_opt {
                        self.store.union([p_ty, TypeStore::UNDEFINED])
                    } else {
                        p_ty
                    };
                    if truthy {
                        self.store.keep_truthy(eff) != TypeStore::NEVER
                    } else {
                        self.store.keep_falsy(eff) != TypeStore::NEVER
                    }
                } else if self.store.is_gradual(m_unwrapped)
                    || matches!(self.store.get(m_unwrapped), Ty::Object(o) if o.open)
                {
                    true
                } else {
                    !truthy
                }
            })
            .collect();
        if !kept.is_empty() && kept.len() < orig_len {
            let next = self.store.union(kept);
            self.set_target_type(&parent_target, next, env);
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn apply_binary_narrowing(
        &mut self,
        expr_id: ExprId,
        op: BinaryOp,
        left: ExprId,
        right: ExprId,
        truthy: bool,
        env: &mut FlowEnv,
        depth: u8,
    ) {
        match op {
            BinaryOp::StrictEq | BinaryOp::StrictNeq => {
                let eq = if matches!(op, BinaryOp::StrictEq) {
                    truthy
                } else {
                    !truthy
                };
                if let Expr::Bool(b) = self.hir.exprs[right.0 as usize]
                    && !matches!(self.hir.exprs[left.0 as usize], Expr::Binary { .. })
                {
                    self.apply_condition_narrowing_depth(left, eq == b, env, depth + 1);
                    return;
                }
                if let Expr::Bool(b) = self.hir.exprs[left.0 as usize]
                    && !matches!(self.hir.exprs[right.0 as usize], Expr::Binary { .. })
                {
                    self.apply_condition_narrowing_depth(right, eq == b, env, depth + 1);
                    return;
                }
                if self.apply_typeof_narrowing(left, right, eq, env) {
                    return;
                }
                if self.apply_typeof_narrowing(right, left, eq, env) {
                    return;
                }
                let l_ty = self.expr_types[left.0 as usize];
                let r_ty = self.expr_types[right.0 as usize];
                if (eq && self.store.is_disjoint(TypeStore::UNDEFINED, r_ty))
                    || (!eq && matches!(self.store.get(r_ty), Ty::Undefined))
                {
                    self.narrow_optional_bases_non_nullish(left, env);
                }
                if (eq && self.store.is_disjoint(TypeStore::UNDEFINED, l_ty))
                    || (!eq && matches!(self.store.get(l_ty), Ty::Undefined))
                {
                    self.narrow_optional_bases_non_nullish(right, env);
                }
                if eq {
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
                        self.hir.exprs[left.0 as usize].clone(),
                        self.hir.exprs[right.0 as usize].clone(),
                    ) && ap.as_ref() == "length"
                        && bp.as_ref() == "length"
                        && let (Some(ap_path), Some(bp_path)) =
                            (self.extract_access_path(ao), self.extract_access_path(bo))
                    {
                        env.record_len_equiv(ap_path, bp_path);
                    } else if !self.options.certified
                        && let Some((len_path, k)) = self
                            .extract_const_len_eq(left, right)
                            .or_else(|| self.extract_const_len_eq(right, left))
                    {
                        env.narrow_path(len_path, self.store.number_lit(k.to_bits()));
                    }
                }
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
                    _ => return,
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
                    && let Some(inst_ty) = self.resolve_ctor_instance(right, env)
                {
                    let cur = self.get_target_type(&target, env);
                    if !matches!(self.store.get(cur), Ty::Error) {
                        let next = if truthy {
                            self.store.meet(cur, inst_ty)
                        } else {
                            self.exclude_assignable(cur, inst_ty)
                        };
                        self.set_target_type(&target, next, env);
                    }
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
                                let is_optional = matches!(
                                    self.store.get(m),
                                    Ty::Object(o) if o.properties.iter().any(|p| p.name == prop_name && p.optional)
                                );
                                if truthy {
                                    has
                                } else {
                                    !has || is_optional
                                }
                            })
                            .collect();
                        if !kept.is_empty() {
                            let next = self.store.union(kept);
                            self.set_target_type(&target, next, env);
                        }
                    } else if truthy
                        && lookup_member_on_type(&mut self.store, cur, &prop_name).is_none()
                    {
                        let base_path = match target {
                            NarrowTarget::Binding(b) => AccessPath::binding(b),
                            NarrowTarget::Path(p) => p,
                        };
                        if let Some(prop_path) = base_path.extend(prop_name) {
                            env.narrow_path(prop_path, TypeStore::DYNAMIC_OPEN_PROP);
                        }
                    }
                }
            }
            _ => {}
        }
    }
}
