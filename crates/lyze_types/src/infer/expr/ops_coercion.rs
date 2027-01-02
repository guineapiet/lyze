use lyze_hir::{Expr, ExprId, LogicalOp, UnaryOp};

use crate::ty::{Ty, TypeId, TypeStore};

use crate::infer::{FlowEnv, InferCtx, TypeDiagCode};

const VALID_TYPEOF_STRINGS: &[&str] = &[
    "string",
    "number",
    "boolean",
    "bigint",
    "symbol",
    "undefined",
    "object",
    "function",
];

impl<'a> InferCtx<'a> {
    pub(super) fn is_symbol_like(&self, ty: TypeId) -> bool {
        match self.store.get(ty) {
            Ty::Symbol | Ty::RefinedSymbol(_) => true,
            Ty::Union(members) => {
                !members.is_empty() && members.iter().all(|&m| self.is_symbol_like(m))
            }
            _ => false,
        }
    }

    pub(super) fn is_definitely_primitive(&self, ty: TypeId) -> bool {
        match self.store.get(ty) {
            Ty::Number
            | Ty::NumberLiteral(_)
            | Ty::RefinedNumber(_)
            | Ty::String
            | Ty::StringLiteral(_)
            | Ty::RefinedString(_)
            | Ty::Boolean
            | Ty::BoolLiteral(_)
            | Ty::BigInt
            | Ty::RefinedBigInt(_)
            | Ty::Symbol
            | Ty::RefinedSymbol(_)
            | Ty::Null
            | Ty::Undefined
            | Ty::Void => true,
            Ty::Union(members) => {
                !members.is_empty() && members.iter().all(|&m| self.is_definitely_primitive(m))
            }
            _ => false,
        }
    }

    pub(super) fn emit_coercion_type_error(&mut self, expr_id: ExprId, msg: String) -> TypeId {
        self.record_thrown_error_names(&["TypeError"]);
        if self.in_try_catch_depth == 0 && !self.in_expected_throw {
            self.emit(TypeDiagCode::AlwaysThrows, expr_id, msg, None);
        }
        TypeStore::NEVER
    }

    pub(super) fn check_symbol_numeric_operand(
        &mut self,
        expr_id: ExprId,
        op_str: &str,
        l_ty: TypeId,
        r_ty: Option<TypeId>,
    ) -> bool {
        if self.is_symbol_like(l_ty) {
            self.emit_coercion_type_error(
                expr_id,
                format!("Cannot convert a Symbol value to a number in `{op_str}`"),
            );
            return true;
        }
        if let Some(rt) = r_ty
            && self.is_symbol_like(rt)
        {
            self.emit_coercion_type_error(
                expr_id,
                format!("Cannot convert a Symbol value to a number in `{op_str}`"),
            );
            return true;
        }
        if crate::summary::eval::is_null_proto_no_prim(&self.store, l_ty)
            || r_ty.is_some_and(|rt| crate::summary::eval::is_null_proto_no_prim(&self.store, rt))
        {
            self.emit_coercion_type_error(
                expr_id,
                format!("Cannot convert object to primitive value in `{op_str}`"),
            );
            return true;
        }
        false
    }

    pub(super) fn number_or_bigint(&mut self) -> TypeId {
        self.store.union([TypeStore::NUMBER, TypeStore::BIGINT])
    }

    pub(super) fn check_in_rhs(
        &mut self,
        expr_id: ExprId,
        right: ExprId,
        rhs: TypeId,
        _env: &FlowEnv,
    ) -> Option<TypeId> {
        if self.is_definitely_primitive(rhs) {
            return Some(self.emit_coercion_type_error(
                expr_id,
                format!(
                    "Cannot use `in` operator on primitive value of type `{}`",
                    self.store.display(rhs)
                ),
            ));
        }
        if self.is_unconditional_entry_flow()
            && !self.options.strict
            && let lyze_hir::Expr::Ident { ref_id } = self.hir.exprs[right.0 as usize]
            && let Some(b) = self.hir.references[ref_id.0 as usize].resolved
            && let Some(frame) = self.param_demand_stack.last_mut()
            && let Some(entry) = frame.entries.iter_mut().find(|e| e.binding == b)
            && entry.demanded_ty.is_none()
        {
            entry.demanded_ty = Some(self.store.open_object(Vec::new(), None, None));
        }
        None
    }

    pub(super) fn check_instanceof_rhs(&mut self, expr_id: ExprId, rhs: TypeId) -> Option<TypeId> {
        if self.is_definitely_primitive(rhs) {
            return Some(self.emit_coercion_type_error(
                expr_id,
                format!(
                    "Right-hand side of `instanceof` is not an object (`{}`)",
                    self.store.display(rhs)
                ),
            ));
        }
        None
    }

    pub(super) fn is_array_like_ty(&self, ty: TypeId) -> bool {
        match self.store.get(ty) {
            Ty::Array(_) | Ty::Tuple(_) => true,
            Ty::Object(o) => o.nominal.is_some_and(|n| {
                self.store.is_stdlib_nominal(n)
                    && (crate::ty::is_numeric_typed_array_name(self.store.nominal_name(n))
                        || matches!(
                            self.store.nominal_name(n),
                            "BigInt64Array" | "BigUint64Array" | "ReadonlyArray"
                        ))
            }),
            Ty::Union(ms) => ms
                .iter()
                .filter(|&&m| !matches!(self.store.get(m), Ty::Null | Ty::Undefined))
                .any(|&m| self.is_array_like_ty(m)),
            _ => false,
        }
    }

    pub(in crate::infer) fn is_oob_undef_expr(&self, expr_id: ExprId) -> bool {
        match &self.hir.exprs[expr_id.0 as usize] {
            Expr::Ident { ref_id } => self.hir.references[ref_id.0 as usize]
                .resolved
                .is_some_and(|b| self.oob_undef_bindings.contains(&b)),
            Expr::Index { object, .. } => {
                let obj_ty = self.expr_types[object.0 as usize];
                self.is_array_like_ty(obj_ty)
                    || matches!(self.store.get(obj_ty), Ty::Object(o) if o.string_index.is_some())
            }
            Expr::Call { callee, .. } => {
                let Expr::Member { object, prop, .. } = &self.hir.exprs[callee.0 as usize] else {
                    return false;
                };
                let obj_ty = self.expr_types[object.0 as usize];
                if prop.as_ref() == "get"
                    && (matches!(self.store.get(obj_ty), Ty::Map(_, _))
                        || matches!(self.store.get(obj_ty), Ty::Object(o) if o.nominal.is_some_and(|n| self.store.nominal_name(n) == "WeakMap")))
                {
                    return true;
                }
                if !matches!(prop.as_ref(), "pop" | "shift" | "at" | "find" | "findLast") {
                    return false;
                }
                self.is_array_like_ty(obj_ty)
            }
            _ => false,
        }
    }

    pub(super) fn is_oob_undef_cmp(
        &self,
        left: ExprId,
        l_ty: TypeId,
        right: ExprId,
        r_ty: TypeId,
    ) -> bool {
        let target = if matches!(self.store.get(r_ty), Ty::Undefined | Ty::Null) {
            Some(left)
        } else if matches!(self.store.get(l_ty), Ty::Undefined | Ty::Null) {
            Some(right)
        } else {
            None
        };
        target.is_some_and(|eid| self.is_oob_undef_expr(eid))
    }

    pub(super) fn is_nullable_lifecycle_cmp(
        &self,
        left: ExprId,
        l_ty: TypeId,
        right: ExprId,
        r_ty: TypeId,
    ) -> bool {
        let member = if matches!(self.store.get(r_ty), Ty::Null | Ty::Undefined) {
            Some(left)
        } else if matches!(self.store.get(l_ty), Ty::Null | Ty::Undefined) {
            Some(right)
        } else {
            None
        };
        let Some(member_eid) = member else {
            return false;
        };
        let Expr::Member { object, prop, .. } = &self.hir.exprs[member_eid.0 as usize] else {
            return false;
        };
        let obj_ty = self.expr_types[object.0 as usize];
        let Ty::Object(obj) = self.store.get(obj_ty) else {
            return false;
        };
        let Some(nom) = obj.nominal else {
            return false;
        };
        self.store.is_nullable_lifecycle_field(nom, prop)
    }

    pub(super) fn check_typeof_typo(&mut self, expr_id: ExprId, left: ExprId, right: ExprId) {
        let pair = if matches!(
            self.hir.exprs[left.0 as usize],
            Expr::Unary {
                op: UnaryOp::Typeof,
                ..
            }
        ) {
            Some(right)
        } else if matches!(
            self.hir.exprs[right.0 as usize],
            Expr::Unary {
                op: UnaryOp::Typeof,
                ..
            }
        ) {
            Some(left)
        } else {
            None
        };
        if let Some(str_expr) = pair
            && let Expr::Str(s) = self.hir.exprs[str_expr.0 as usize].clone()
            && !VALID_TYPEOF_STRINGS.contains(&&*s)
        {
            self.emit(
                TypeDiagCode::ImpossibleComparison,
                expr_id,
                format!("`typeof` will never return \"{s}\""),
                Some(format!(
                    "Valid values are: {}",
                    VALID_TYPEOF_STRINGS.join(", ")
                )),
            );
        }
    }

    pub(super) fn is_string_like(&self, ty: TypeId) -> bool {
        match self.store.get(ty) {
            Ty::String | Ty::StringLiteral(_) | Ty::RefinedString(_) => true,
            Ty::Union(members) => {
                !members.is_empty() && members.iter().all(|&m| self.is_string_like(m))
            }
            _ => false,
        }
    }

    pub(in crate::infer) fn is_bigint_like(&self, ty: TypeId) -> bool {
        match self.store.get(ty) {
            Ty::BigInt | Ty::RefinedBigInt(_) => true,
            Ty::Union(members) => {
                !members.is_empty() && members.iter().all(|&m| self.is_bigint_like(m))
            }
            _ => false,
        }
    }

    pub(super) fn is_concrete_non_bigint(&self, ty: TypeId) -> bool {
        match self.store.get(ty) {
            Ty::Number
            | Ty::NumberLiteral(_)
            | Ty::RefinedNumber(_)
            | Ty::Boolean
            | Ty::BoolLiteral(_)
            | Ty::String
            | Ty::StringLiteral(_)
            | Ty::RefinedString(_)
            | Ty::Null
            | Ty::Undefined
            | Ty::Void
            | Ty::Symbol
            | Ty::RefinedSymbol(_) => true,
            Ty::Union(members) => {
                !members.is_empty() && members.iter().all(|&m| self.is_concrete_non_bigint(m))
            }
            _ => false,
        }
    }

    pub(in crate::infer) fn is_number_or_bool_like(&self, ty: TypeId) -> bool {
        match self.store.get(ty) {
            Ty::Number
            | Ty::NumberLiteral(_)
            | Ty::RefinedNumber(_)
            | Ty::Boolean
            | Ty::BoolLiteral(_) => true,
            Ty::Union(members) => {
                !members.is_empty() && members.iter().all(|&m| self.is_number_or_bool_like(m))
            }
            _ => false,
        }
    }

    pub(super) fn infer_logical(
        &mut self,
        op: LogicalOp,
        left: ExprId,
        right: ExprId,
        env: &mut FlowEnv,
        contextual: Option<TypeId>,
    ) -> TypeId {
        self.probe_eval_depth += 1;
        let l_ty = self.infer_expr(left, env, None);
        self.probe_eval_depth -= 1;
        let mut r_env = env.clone();
        self.cond_eval_depth += 1;
        let out = match op {
            LogicalOp::And => {
                self.apply_condition_narrowing(left, true, &mut r_env);
                let r_ty = self.infer_expr(right, &mut r_env, contextual);
                let falsy_l = self.store.keep_falsy(l_ty);
                self.store.union([falsy_l, r_ty])
            }
            LogicalOp::Or => {
                self.apply_condition_narrowing(left, false, &mut r_env);
                let truthy_l = self.store.keep_truthy(l_ty);
                let r_ctx = contextual.or_else(|| {
                    (!self.store.is_gradual(truthy_l)
                        && matches!(self.store.get(truthy_l), Ty::Object(_)))
                    .then_some(truthy_l)
                });
                let r_ty = self.infer_expr(right, &mut r_env, r_ctx);
                self.store.union([truthy_l, r_ty])
            }
            LogicalOp::NullishCoalesce => {
                let non_null_l = self.store.remove_nullish(l_ty);
                let r_ctx = contextual.or_else(|| {
                    (!self.store.is_gradual(non_null_l)
                        && matches!(self.store.get(non_null_l), Ty::Object(_)))
                    .then_some(non_null_l)
                });
                let r_ty = self.infer_expr(right, &mut r_env, r_ctx);
                self.store.union([non_null_l, r_ty])
            }
        };
        self.cond_eval_depth -= 1;
        out
    }
}
