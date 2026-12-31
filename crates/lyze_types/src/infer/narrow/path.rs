use lyze_hir::{AssignTarget, BinaryOp, BindingId, Expr, ExprId, LogicalOp, UnaryOp};

use crate::ty::Ty;

use super::super::flow::{AccessPath, AccessRoot};
use super::super::{FlowEnv, InferCtx, StoredPredicate};
use super::NarrowTarget;

const MAX_PREDICATE_DEPTH: u8 = 16;

impl<'a> InferCtx<'a> {
    pub(in crate::infer) fn extract_access_path(&self, expr_id: ExprId) -> Option<AccessPath> {
        match &self.hir.exprs[expr_id.0 as usize] {
            Expr::This | Expr::Super => Some(AccessPath {
                root: AccessRoot::This,
                props: Vec::new(),
            }),
            Expr::Ident { ref_id } => {
                let reference = &self.hir.references[ref_id.0 as usize];
                if let Some(b) = reference.resolved {
                    Some(AccessPath::binding(b))
                } else {
                    Some(AccessPath {
                        root: AccessRoot::Global(reference.name.clone()),
                        props: Vec::new(),
                    })
                }
            }
            Expr::Member { object, prop, .. } => {
                let base = self.extract_access_path(*object)?;
                base.extend(prop.clone())
            }
            Expr::Index { object, index, .. } => {
                let base = self.extract_access_path(*object)?;
                if let Expr::Number(bits) = self.hir.exprs[index.0 as usize] {
                    let n = f64::from_bits(bits);
                    if n.is_finite() && n >= 0.0 && n.fract() == 0.0 && n <= 64.0 {
                        return base.extend(format!("[{}]", n as u64).into());
                    }
                }
                None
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

    pub(in crate::infer) fn extract_binding_or_member(
        &self,
        expr_id: ExprId,
    ) -> Option<NarrowTarget> {
        let path = self.extract_access_path(expr_id)?;
        if path.props.is_empty() {
            match path.root {
                AccessRoot::Binding(b) => Some(NarrowTarget::Binding(b)),
                AccessRoot::This | AccessRoot::Global(_) => None,
            }
        } else {
            Some(NarrowTarget::Path(path))
        }
    }

    pub(in crate::infer) fn capture_predicate_alias(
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

    pub(super) fn collect_and_conjuncts(&self, expr_id: ExprId, depth: u8, out: &mut Vec<ExprId>) {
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

    pub(super) fn predicate_stamps_fresh(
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

    pub(super) fn collect_optional_bases(&self, expr_id: ExprId, out: &mut Vec<NarrowTarget>) {
        if let Expr::Member {
            object, optional, ..
        } = &self.hir.exprs[expr_id.0 as usize]
        {
            if *optional && let Some(target) = self.extract_binding_or_member(*object) {
                out.push(target);
            }
            self.collect_optional_bases(*object, out);
        }
    }

    pub(super) fn narrow_optional_bases_non_nullish(&mut self, expr_id: ExprId, env: &mut FlowEnv) {
        let mut bases = Vec::new();
        self.collect_optional_bases(expr_id, &mut bases);
        for base in bases.into_iter().rev() {
            let cur = self.get_target_type(&base, env);
            if !matches!(self.store.get(cur), Ty::Error) && self.store.is_nullable(cur) {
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

    pub(in crate::infer) fn record_ternary_flag_implication(
        &mut self,
        target_b: BindingId,
        init_expr: ExprId,
        env: &mut FlowEnv,
    ) {
        let Expr::Conditional {
            test,
            consequent,
            alternate,
        } = self.hir.exprs[init_expr.0 as usize]
        else {
            return;
        };
        let cons_ty = self
            .expr_types
            .get(consequent.0 as usize)
            .copied()
            .unwrap_or(crate::ty::TypeStore::UNKNOWN);
        let alt_ty = self
            .expr_types
            .get(alternate.0 as usize)
            .copied()
            .unwrap_or(crate::ty::TypeStore::UNKNOWN);
        let c_falsy = self.store.keep_truthy(cons_ty) == crate::ty::TypeStore::NEVER;
        let a_falsy = self.store.keep_truthy(alt_ty) == crate::ty::TypeStore::NEVER;
        if let Expr::Binary {
            op: BinaryOp::Instanceof,
            left,
            right,
        } = self.hir.exprs[test.0 as usize]
            && let Expr::Ident { ref_id } = self.hir.exprs[left.0 as usize]
            && let Some(lhs_b) = self.hir.references[ref_id.0 as usize].resolved
            && lhs_b != target_b
            && let Some(inst_ty) = self.resolve_ctor_instance(right, env)
        {
            if a_falsy && !c_falsy {
                env.record_flag_implication(super::super::flow::FlagImplication {
                    flag: target_b,
                    flag_rev: env.get_rev(target_b),
                    polarity: true,
                    str_eq: None,
                    target: lhs_b,
                    target_rev: env.get_rev(lhs_b),
                    narrowed_ty: inst_ty,
                });
                return;
            }
            if c_falsy && !a_falsy {
                env.record_flag_implication(super::super::flow::FlagImplication {
                    flag: target_b,
                    flag_rev: env.get_rev(target_b),
                    polarity: false,
                    str_eq: None,
                    target: lhs_b,
                    target_rev: env.get_rev(lhs_b),
                    narrowed_ty: inst_ty,
                });
                return;
            }
        }
        let flag_info = self.extract_flag_predicate(test);
        let Some((flag_b, is_pos, str_eq)) = flag_info else {
            return;
        };
        if flag_b == target_b {
            return;
        }
        let c_null = self.store.is_nullable(cons_ty);
        let a_null = self.store.is_nullable(alt_ty);
        let f_rev = env.get_rev(flag_b);
        let t_rev = env.get_rev(target_b);
        if !c_null && a_null && !matches!(self.store.get(cons_ty), Ty::Never | Ty::Unknown) {
            env.record_flag_implication(super::super::flow::FlagImplication {
                flag: flag_b,
                flag_rev: f_rev,
                polarity: is_pos,
                str_eq,
                target: target_b,
                target_rev: t_rev,
                narrowed_ty: cons_ty,
            });
        } else if !a_null && c_null && !matches!(self.store.get(alt_ty), Ty::Never | Ty::Unknown) {
            env.record_flag_implication(super::super::flow::FlagImplication {
                flag: flag_b,
                flag_rev: f_rev,
                polarity: !is_pos,
                str_eq,
                target: target_b,
                target_rev: t_rev,
                narrowed_ty: alt_ty,
            });
        }
    }

    fn extract_flag_predicate(
        &self,
        expr_id: ExprId,
    ) -> Option<(BindingId, bool, Option<Box<str>>)> {
        match &self.hir.exprs[expr_id.0 as usize] {
            Expr::Ident { ref_id } => self.hir.references[ref_id.0 as usize]
                .resolved
                .map(|b| (b, true, None)),
            Expr::Unary {
                op: UnaryOp::Not,
                arg,
            } => match &self.hir.exprs[arg.0 as usize] {
                Expr::Ident { ref_id } => self.hir.references[ref_id.0 as usize]
                    .resolved
                    .map(|b| (b, false, None)),
                _ => None,
            },
            Expr::Binary { op, left, right } => {
                let is_eq = match op {
                    lyze_hir::BinaryOp::StrictEq | lyze_hir::BinaryOp::Eq => true,
                    lyze_hir::BinaryOp::StrictNeq | lyze_hir::BinaryOp::Neq => false,
                    _ => return None,
                };
                let pair = match (
                    &self.hir.exprs[left.0 as usize],
                    &self.hir.exprs[right.0 as usize],
                ) {
                    (Expr::Ident { ref_id }, other) | (other, Expr::Ident { ref_id }) => {
                        let b = self.hir.references[ref_id.0 as usize].resolved?;
                        (b, other)
                    }
                    _ => return None,
                };
                match pair.1 {
                    Expr::Bool(lit) => Some((pair.0, is_eq == *lit, None)),
                    Expr::Str(s) => Some((pair.0, is_eq, Some(s.clone()))),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    pub(in crate::infer) fn record_if_flag_implications(
        &self,
        test: ExprId,
        then_env: &FlowEnv,
        else_env: &FlowEnv,
        env: &mut FlowEnv,
    ) {
        if then_env.terminated || else_env.terminated {
            return;
        }
        let flag_info = self.extract_flag_predicate(test);
        let Some((flag_b, is_pos, str_eq)) = flag_info else {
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
                env.record_flag_implication(super::super::flow::FlagImplication {
                    flag: flag_b,
                    flag_rev: f_rev,
                    polarity: is_pos,
                    str_eq: str_eq.clone(),
                    target: target_b,
                    target_rev: env.get_rev(target_b),
                    narrowed_ty: tt,
                });
            } else if !e_null && t_null && !matches!(self.store.get(et), Ty::Never | Ty::Unknown) {
                env.record_flag_implication(super::super::flow::FlagImplication {
                    flag: flag_b,
                    flag_rev: f_rev,
                    polarity: !is_pos,
                    str_eq: str_eq.clone(),
                    target: target_b,
                    target_rev: env.get_rev(target_b),
                    narrowed_ty: et,
                });
            }
        }
    }
}
