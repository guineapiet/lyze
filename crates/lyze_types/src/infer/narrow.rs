use lyze_hir::{BinaryOp, BindingId, Expr, ExprId, LogicalOp, UnaryOp};

use crate::builtins::lookup_member_on_type;
use crate::domain::{CmpMask, SymbolDomain};
use crate::summary::{GuardAtom, SymNode};
use crate::ty::{FnSig, Ty, TypeId, TypeStore};

use super::{FlowEnv, InferCtx, StoredPredicate};

const MAX_PREDICATE_DEPTH: u8 = 4;

pub(super) enum NarrowTarget {
    Binding(BindingId),
    Member(BindingId, Box<str>),
}

impl<'a> InferCtx<'a> {
    pub(super) fn extract_binding_or_member(&self, expr_id: ExprId) -> Option<NarrowTarget> {
        match &self.hir.exprs[expr_id.0 as usize] {
            Expr::Ident { ref_id } => self.hir.references[ref_id.0 as usize]
                .resolved
                .map(NarrowTarget::Binding),
            Expr::Member { object, prop, .. } => {
                if let Expr::Ident { ref_id } = &self.hir.exprs[object.0 as usize]
                    && let Some(b) = self.hir.references[ref_id.0 as usize].resolved
                {
                    return Some(NarrowTarget::Member(b, prop.clone()));
                }
                None
            }
            _ => None,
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
                    self.collect_predicate_bindings(arg, depth + 1, out);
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
        self.apply_condition_narrowing_depth(expr_id, truthy, env, 0);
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
                        && let Some(kw) = self.key_witness_from_expr(args[1], env)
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
                if let Ty::Function(sig) = self.store.get(callee_ty).clone()
                    && let Some(summary) = sig.summary
                    && let Some((wt, wf)) = summary.pred_corr
                {
                    let guard = if truthy { wt } else { wf };
                    for atom in summary.bdd.extract_conjuncts(guard) {
                        if let Some(SymNode::Param(pidx)) =
                            summary.nodes.get(atom.primary_sym().0 as usize)
                            && let Some(&arg_expr) = args.get(*pidx as usize)
                            && let Some(target) = self.extract_binding_or_member(arg_expr)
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

    fn keep_nullish(&mut self, cur: TypeId) -> TypeId {
        match self.store.get(cur).clone() {
            Ty::Null => TypeStore::NULL,
            Ty::Undefined | Ty::Void => TypeStore::UNDEFINED,
            Ty::Any | Ty::Unknown | Ty::Dynamic(_) => {
                self.store.union([TypeStore::NULL, TypeStore::UNDEFINED])
            }
            Ty::Union(members) => {
                let mut kept = Vec::new();
                for m in members {
                    if matches!(self.store.get(m), Ty::Null | Ty::Undefined | Ty::Void) {
                        kept.push(m);
                    }
                }
                if kept.is_empty() {
                    TypeStore::NEVER
                } else {
                    self.store.union(kept)
                }
            }
            _ => TypeStore::NEVER,
        }
    }

    fn resolve_ctor_instance(&self, expr_id: ExprId) -> Option<TypeId> {
        if let Expr::Ident { ref_id } = self.hir.exprs[expr_id.0 as usize] {
            let r = &self.hir.references[ref_id.0 as usize];
            if let Some(b) = r.resolved
                && let Some(&inst) = self.class_instances.get(&b)
            {
                return Some(inst);
            }
            if r.resolved.is_none()
                && let Some(&inst) = self.builtins.ctor_instances.get(&r.name)
            {
                return Some(inst);
            }
        }
        None
    }

    fn apply_typeof_narrowing(
        &mut self,
        typeof_expr: ExprId,
        str_expr: ExprId,
        eq: bool,
        env: &mut FlowEnv,
    ) -> bool {
        let Expr::Unary {
            op: UnaryOp::Typeof,
            arg,
        } = self.hir.exprs[typeof_expr.0 as usize]
        else {
            return false;
        };
        let Expr::Str(tag) = self.hir.exprs[str_expr.0 as usize].clone() else {
            return false;
        };
        let Some(target) = self.extract_binding_or_member(arg) else {
            return false;
        };
        let cur = self.get_target_type(&target, env);
        let next = self.narrow_by_typeof(cur, &tag, eq);
        self.set_target_type(&target, next, env);
        true
    }

    fn matches_typeof_tag(&self, ty: TypeId, tag: &str) -> bool {
        match tag {
            "string" => matches!(
                self.store.get(ty),
                Ty::String | Ty::StringLiteral(_) | Ty::RefinedString(_)
            ),
            "number" => matches!(
                self.store.get(ty),
                Ty::Number | Ty::NumberLiteral(_) | Ty::RefinedNumber(_)
            ),
            "boolean" => matches!(self.store.get(ty), Ty::Boolean | Ty::BoolLiteral(_)),
            "bigint" => matches!(self.store.get(ty), Ty::BigInt | Ty::RefinedBigInt(_)),
            "symbol" => matches!(self.store.get(ty), Ty::Symbol | Ty::RefinedSymbol(_)),
            "undefined" => matches!(self.store.get(ty), Ty::Undefined | Ty::Void),
            "function" => matches!(self.store.get(ty), Ty::Function(_) | Ty::Overloaded(_)),
            "object" => matches!(
                self.store.get(ty),
                Ty::Object(_)
                    | Ty::Array(_)
                    | Ty::Tuple(_)
                    | Ty::Null
                    | Ty::Map(_, _)
                    | Ty::Set(_)
                    | Ty::Promise(_)
            ),
            _ => true,
        }
    }

    fn narrow_by_typeof(&mut self, cur: TypeId, tag: &str, eq: bool) -> TypeId {
        let target_ty = match tag {
            "string" => TypeStore::STRING,
            "number" => TypeStore::NUMBER,
            "boolean" => TypeStore::BOOLEAN,
            "bigint" => TypeStore::BIGINT,
            "symbol" => TypeStore::SYMBOL,
            "undefined" => TypeStore::UNDEFINED,
            "function" => self.store.intern(Ty::Function(FnSig::simple(
                vec![],
                Some(TypeStore::UNKNOWN),
                TypeStore::UNKNOWN,
            ))),
            "object" => TypeStore::UNKNOWN,
            _ => return cur,
        };
        if matches!(self.store.get(cur), Ty::Unknown | Ty::Any | Ty::Dynamic(_)) {
            return if eq && tag != "object" {
                target_ty
            } else {
                cur
            };
        }
        if let Ty::Union(members) = self.store.get(cur).clone() {
            let kept: Vec<TypeId> = members
                .into_iter()
                .filter(|&m| {
                    let matches_tag = self.matches_typeof_tag(m, tag);
                    if eq { matches_tag } else { !matches_tag }
                })
                .collect();
            return self.store.union(kept);
        }
        let matches_tag = self.matches_typeof_tag(cur, tag);
        if eq {
            if matches_tag { cur } else { TypeStore::NEVER }
        } else if matches_tag {
            TypeStore::NEVER
        } else {
            cur
        }
    }

    fn is_unit_type(&self, id: TypeId) -> bool {
        match self.store.get(id) {
            Ty::Null
            | Ty::Undefined
            | Ty::StringLiteral(_)
            | Ty::NumberLiteral(_)
            | Ty::BoolLiteral(_) => true,
            Ty::RefinedBigInt(bd) => bd.singleton_value().is_some(),
            Ty::RefinedSymbol(sd) => {
                matches!(sd, SymbolDomain::Unique(_) | SymbolDomain::Registered(_))
            }
            _ => false,
        }
    }

    fn apply_relational_narrowing(
        &mut self,
        target: &NarrowTarget,
        rhs: TypeId,
        mask: CmpMask,
        env: &mut FlowEnv,
    ) {
        if let NarrowTarget::Member(b, prop) = target
            && &**prop == "length"
            && let Some(c_bits) = self
                .store
                .as_num_domain(rhs)
                .and_then(|d| d.singleton_f64())
        {
            let cur_obj = env.get_binding(*b);
            if let Some(sd) = self.store.as_str_domain(cur_obj) {
                let next_sd = sd.narrow_length_cmp(mask, f64::from_bits(c_bits));
                let next_str = self.store.refined_string(next_sd);
                env.narrow_binding(*b, next_str);
            }
        }
        let cur = self.get_target_type(target, env);
        if let Some(c_bits) = self
            .store
            .as_num_domain(rhs)
            .and_then(|d| d.singleton_f64())
            && let Some(nd) = self.store.as_num_domain(cur)
        {
            let next_nd = nd.narrow_cmp(mask, f64::from_bits(c_bits));
            let next = self.store.refined_number(next_nd);
            self.set_target_type(target, next, env);
            return;
        }
        if let Some(c) = self
            .store
            .as_bigint_domain(rhs)
            .and_then(|d| d.singleton_value())
            && let Some(bd) = self.store.as_bigint_domain(cur)
        {
            let next_bd = bd.narrow_cmp(mask, c);
            let next = self.store.refined_bigint(next_bd);
            self.set_target_type(target, next, env);
        }
    }

    pub(super) fn apply_equality_narrowing(
        &mut self,
        target: &NarrowTarget,
        rhs: TypeId,
        eq: bool,
        env: &mut FlowEnv,
    ) {
        let rhs_is_unit = self.is_unit_type(rhs);
        if let NarrowTarget::Member(b, prop) = target {
            let base_ty = env.get_binding(*b);
            if let Ty::Union(members) = self.store.get(base_ty).clone() {
                let kept: Vec<TypeId> = members
                    .into_iter()
                    .filter(|&m| {
                        let Some(pt) = lookup_member_on_type(&mut self.store, m, prop) else {
                            return !eq;
                        };
                        if eq {
                            !self.store.is_disjoint(pt, rhs)
                        } else if rhs_is_unit {
                            pt != rhs
                        } else {
                            true
                        }
                    })
                    .collect();
                if !kept.is_empty() {
                    let narrowed_obj = self.store.union(kept);
                    env.narrow_binding(*b, narrowed_obj);
                }
            }
        }

        if let NarrowTarget::Member(b, prop) = target
            && &**prop == "length"
            && let Some(c_bits) = self
                .store
                .as_num_domain(rhs)
                .and_then(|d| d.singleton_f64())
        {
            let cur_obj = env.get_binding(*b);
            if let Some(sd) = self.store.as_str_domain(cur_obj) {
                let mask = if eq { CmpMask::eq() } else { CmpMask::neq() };
                let next_sd = sd.narrow_length_cmp(mask, f64::from_bits(c_bits));
                let next_str = self.store.refined_string(next_sd);
                env.narrow_binding(*b, next_str);
            }
        }

        let cur = self.get_target_type(target, env);
        let next = if eq {
            if matches!(self.store.get(rhs), Ty::Null) {
                TypeStore::NULL
            } else if matches!(self.store.get(rhs), Ty::Undefined) {
                TypeStore::UNDEFINED
            } else if rhs_is_unit {
                rhs
            } else {
                cur
            }
        } else if matches!(self.store.get(rhs), Ty::Null) {
            self.store.remove_null(cur)
        } else if matches!(self.store.get(rhs), Ty::Undefined) {
            self.store.remove_undefined(cur)
        } else if let Some(c_bits) = self
            .store
            .as_num_domain(rhs)
            .and_then(|d| d.singleton_f64())
            && let Some(nd) = self.store.as_num_domain(cur)
        {
            let next_nd = nd.narrow_cmp(CmpMask::neq(), f64::from_bits(c_bits));
            self.store.refined_number(next_nd)
        } else if let Some(c) = self
            .store
            .as_bigint_domain(rhs)
            .and_then(|d| d.singleton_value())
            && let Some(bd) = self.store.as_bigint_domain(cur)
        {
            let next_bd = bd.exclude_singleton(c);
            self.store.refined_bigint(next_bd)
        } else if let Ty::StringLiteral(s) = self.store.get(rhs).clone()
            && let Some(sd) = self.store.as_str_domain(cur)
        {
            let next_sd = sd.narrow_exclude_lit(&s);
            self.store.refined_string(next_sd)
        } else if rhs_is_unit {
            self.exclude_assignable(cur, rhs)
        } else {
            cur
        };
        self.set_target_type(target, next, env);
    }

    fn exclude_assignable(&mut self, cur: TypeId, excl: TypeId) -> TypeId {
        match self.store.get(cur).clone() {
            Ty::Union(members) => {
                let kept: Vec<TypeId> = members
                    .into_iter()
                    .filter(|&m| m != excl && !self.store.is_assignable(m, excl))
                    .collect();
                self.store.union(kept)
            }
            _ => {
                if cur == excl {
                    TypeStore::NEVER
                } else {
                    cur
                }
            }
        }
    }

    fn filter_array_type(&mut self, cur: TypeId) -> TypeId {
        match self.store.get(cur).clone() {
            Ty::Array(_) | Ty::Tuple(_) => cur,
            Ty::Union(members) => {
                let kept: Vec<TypeId> = members
                    .into_iter()
                    .filter(|&m| matches!(self.store.get(m), Ty::Array(_) | Ty::Tuple(_)))
                    .collect();
                if kept.is_empty() {
                    self.store.array(TypeStore::UNKNOWN)
                } else {
                    self.store.union(kept)
                }
            }
            _ => self.store.array(TypeStore::UNKNOWN),
        }
    }

    fn exclude_array_type(&mut self, cur: TypeId) -> TypeId {
        match self.store.get(cur).clone() {
            Ty::Union(members) => {
                let kept: Vec<TypeId> = members
                    .into_iter()
                    .filter(|&m| !matches!(self.store.get(m), Ty::Array(_) | Ty::Tuple(_)))
                    .collect();
                self.store.union(kept)
            }
            _ => cur,
        }
    }

    fn get_target_type(&mut self, target: &NarrowTarget, env: &FlowEnv) -> TypeId {
        match target {
            NarrowTarget::Binding(b) => env.get_binding(*b),
            NarrowTarget::Member(b, prop) => {
                if let Some(m) = env.get_member(*b, prop) {
                    return m;
                }
                let obj = env.get_binding(*b);
                lookup_member_on_type(&mut self.store, obj, prop).unwrap_or(TypeStore::UNKNOWN)
            }
        }
    }

    fn set_target_type(&mut self, target: &NarrowTarget, ty: TypeId, env: &mut FlowEnv) {
        match target {
            NarrowTarget::Binding(b) => {
                env.narrow_binding(*b, ty);
                self.apply_tuple_correlation_narrowing(*b, ty, env);
            }
            NarrowTarget::Member(b, prop) => env.narrow_member(*b, prop.clone(), ty),
        }
    }

    pub(super) fn apply_guard_atom_narrowing(
        &mut self,
        target: &NarrowTarget,
        atom: &GuardAtom,
        env: &mut FlowEnv,
    ) {
        let cur = self.get_target_type(target, env);
        let next = match atom {
            GuardAtom::TypeOf { tag, .. } => self.narrow_by_typeof(cur, tag, true),
            GuardAtom::Nullish(_) => self.keep_nullish(cur),
            GuardAtom::Truthy(_) => self.store.keep_truthy(cur),
            GuardAtom::InstanceOf { nominal_name, .. } => {
                if let Some(nom) = self.store.nominal_by_name(nominal_name)
                    && let Some(inst) = self.store.nominal_instance_ty(nom)
                {
                    inst
                } else {
                    cur
                }
            }
            GuardAtom::InNumDomain { domain, .. } => {
                if let Some(actual) = self.store.as_num_domain(cur) {
                    self.store.refined_number(actual.intersect(domain))
                } else {
                    self.store.refined_number(domain.clone())
                }
            }
            GuardAtom::InStrDomain { domain, .. } => {
                if let Some(actual) = self.store.as_str_domain(cur) {
                    let merged = crate::domain::StrDomain {
                        len: actual.len.intersect(&domain.len),
                        prefix: if domain.prefix.len() >= actual.prefix.len() {
                            domain.prefix.clone()
                        } else {
                            actual.prefix
                        },
                        suffix: if domain.suffix.len() >= actual.suffix.len() {
                            domain.suffix.clone()
                        } else {
                            actual.suffix
                        },
                        contains: actual.contains,
                        excludes_lit: actual.excludes_lit,
                        excludes_sub: actual.excludes_sub,
                        charset: actual.charset & domain.charset,
                    };
                    self.store.refined_string(merged)
                } else {
                    self.store.refined_string(domain.clone())
                }
            }
            GuardAtom::InBigIntDomain { domain, .. } => {
                if let Some(actual) = self.store.as_bigint_domain(cur) {
                    self.store.refined_bigint(actual.intersect(domain))
                } else {
                    self.store.refined_bigint(domain.clone())
                }
            }
            GuardAtom::RelCmp { .. } => cur,
        };
        self.set_target_type(target, next, env);
    }
}
