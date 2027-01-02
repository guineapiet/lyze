use lyze_hir::{BinaryOp, Expr, ExprId, UnaryOp};

use crate::domain::{NumDomain, StrDomain};
use crate::summary::{SymBinOp, ThrowState, eval_inline_add_throw, eval_inline_bigint_op_throw};
use crate::ty::{Ty, TypeId, TypeStore};

use crate::infer::{FlowEnv, InferCtx, TypeDiagCode};

impl<'a> InferCtx<'a> {
    pub(super) fn infer_unary(
        &mut self,
        expr_id: ExprId,
        op: UnaryOp,
        arg: ExprId,
        env: &mut FlowEnv,
    ) -> TypeId {
        if op == UnaryOp::Typeof
            && let Expr::Member {
                object,
                prop,
                optional,
            } = self.hir.exprs[arg.0 as usize].clone()
        {
            let _ = self.infer_member_probe(arg, object, &prop, optional, env);
            return TypeStore::STRING;
        }
        if op == UnaryOp::Delete
            && let Expr::Member {
                object,
                prop,
                optional,
            } = self.hir.exprs[arg.0 as usize].clone()
        {
            let _ = self.infer_member_probe(arg, object, &prop, optional, env);
            let obj_ty = self.expr_types[object.0 as usize];
            if !self.check_readonly_write(expr_id, object, &prop, obj_ty, env)
                && !self.check_frozen_mutation(
                    expr_id,
                    object,
                    &format!("delete property `{prop}`"),
                    env,
                )
                && let Some(alloc) = self.expr_alloc_id(object, env)
            {
                if let Some(crate::heap::HeapFact::Shape(sf)) = env.heap_mut().get_mut(alloc) {
                    sf.delete_prop(&prop);
                }
                self.bump_heap_rev(env, alloc);
            }
            return TypeStore::BOOLEAN;
        }
        if op == UnaryOp::Not
            && !self.options.strict
            && let Expr::Member {
                object,
                prop,
                optional,
            } = self.hir.exprs[arg.0 as usize].clone()
            && prop.starts_with('_')
        {
            let obj_ty = self.infer_expr(object, env, None);
            if let Ty::Object(obj) = self.store.get(obj_ty)
                && let Some(nom) = obj.nominal
                && self.store.is_stdlib_nominal(nom)
                && matches!(
                    self.store.nominal_name(nom),
                    "HTMLElement" | "HTMLDivElement" | "Element"
                )
            {
                let _ = self.infer_member_probe(arg, object, &prop, optional, env);
                return TypeStore::BOOLEAN;
            }
        }
        let is_probe_u = matches!(op, UnaryOp::Not | UnaryOp::Typeof | UnaryOp::Delete);
        if is_probe_u {
            self.probe_eval_depth += 1;
        }
        let arg_ty = self.infer_expr(arg, env, None);
        if is_probe_u {
            self.probe_eval_depth -= 1;
        }
        match op {
            UnaryOp::Typeof => TypeStore::STRING,
            UnaryOp::Not => TypeStore::BOOLEAN,
            UnaryOp::Delete => {
                match self.hir.exprs[arg.0 as usize].clone() {
                    Expr::Member { object, prop, .. } => {
                        let obj_ty = self.expr_types[object.0 as usize];
                        if !self.check_readonly_write(expr_id, object, &prop, obj_ty, env)
                            && !self.check_frozen_mutation(
                                expr_id,
                                object,
                                &format!("delete property `{prop}`"),
                                env,
                            )
                            && let Some(alloc) = self.expr_alloc_id(object, env)
                        {
                            if let Some(crate::heap::HeapFact::Shape(sf)) =
                                env.heap_mut().get_mut(alloc)
                            {
                                sf.delete_prop(&prop);
                            }
                            self.bump_heap_rev(env, alloc);
                        }
                    }
                    Expr::Index { object, .. } => {
                        if !self.check_frozen_mutation(expr_id, object, "delete element", env)
                            && let Some(alloc) = self.expr_alloc_id(object, env)
                        {
                            if let Some(crate::heap::HeapFact::Array(af)) =
                                env.heap_mut().get_mut(alloc)
                            {
                                af.dense = false;
                            }
                            self.bump_heap_rev(env, alloc);
                        }
                    }
                    _ => {}
                }
                TypeStore::BOOLEAN
            }
            UnaryOp::Neg => {
                if self.check_symbol_numeric_operand(expr_id, "-", arg_ty, None) {
                    TypeStore::NEVER
                } else if let Some(nd) = self.store.as_num_domain(arg_ty) {
                    self.store.refined_number(nd.neg())
                } else if let Some(bd) = self.store.as_bigint_domain(arg_ty) {
                    self.store.refined_bigint(bd.neg())
                } else if matches!(self.store.get(arg_ty), Ty::Unknown | Ty::Object(_))
                    && self.options.strict
                {
                    self.number_or_bigint()
                } else {
                    TypeStore::NUMBER
                }
            }
            UnaryOp::Plus => {
                if self.is_bigint_like(arg_ty) {
                    self.emit_coercion_type_error(
                        expr_id,
                        "Cannot convert a BigInt value to a number with unary `+`".to_string(),
                    )
                } else if self.check_symbol_numeric_operand(expr_id, "+", arg_ty, None) {
                    TypeStore::NEVER
                } else {
                    TypeStore::NUMBER
                }
            }
            UnaryOp::BitNot => {
                if self.check_symbol_numeric_operand(expr_id, "~", arg_ty, None) {
                    TypeStore::NEVER
                } else if self.is_bigint_like(arg_ty) {
                    if let Some(bd) = self.store.as_bigint_domain(arg_ty) {
                        self.store.refined_bigint(bd.bit_not())
                    } else {
                        TypeStore::BIGINT
                    }
                } else if matches!(self.store.get(arg_ty), Ty::Unknown | Ty::Object(_))
                    && self.options.strict
                {
                    self.number_or_bigint()
                } else {
                    TypeStore::NUMBER
                }
            }
            UnaryOp::Void => TypeStore::UNDEFINED,
        }
    }

    pub(super) fn expr_to_str_domain(&self, ty: TypeId) -> StrDomain {
        if let Some(sd) = self.store.as_str_domain(ty) {
            return sd;
        }
        if let Some(nd) = self.store.as_num_domain(ty) {
            if let Some(bits) = nd.singleton_f64() {
                let s = crate::domain::num::format_num(f64::from_bits(bits));
                return StrDomain::from_literal(&s);
            }
            return StrDomain::non_empty();
        }
        if let Some(bd) = self.store.as_bigint_domain(ty) {
            if let Some(v) = bd.singleton_value() {
                return StrDomain::from_literal(&v.to_string());
            }
            return StrDomain::non_empty();
        }
        match self.store.get(ty) {
            Ty::BoolLiteral(true) => StrDomain::from_literal("true"),
            Ty::BoolLiteral(false) => StrDomain::from_literal("false"),
            Ty::Null => StrDomain::from_literal("null"),
            Ty::Undefined => StrDomain::from_literal("undefined"),
            _ => StrDomain::top(),
        }
    }

    pub(super) fn infer_add_type(&mut self, l_ty: TypeId, r_ty: TypeId) -> TypeId {
        if self.is_string_like(l_ty) || self.is_string_like(r_ty) {
            if (self.is_string_like(l_ty) && self.is_string_like(r_ty))
                || (matches!(
                    self.store.get(l_ty),
                    Ty::StringLiteral(_) | Ty::RefinedString(_)
                ) && self.store.as_num_domain(r_ty).is_some())
                || (matches!(
                    self.store.get(r_ty),
                    Ty::StringLiteral(_) | Ty::RefinedString(_)
                ) && self.store.as_num_domain(l_ty).is_some())
            {
                let ls = self.expr_to_str_domain(l_ty);
                let rs = self.expr_to_str_domain(r_ty);
                return self.store.refined_string(ls.concat(&rs));
            }
            TypeStore::STRING
        } else if self.is_bigint_like(l_ty) && self.is_bigint_like(r_ty) {
            if let (Some(lb), Some(rb)) = (
                self.store.as_bigint_domain(l_ty),
                self.store.as_bigint_domain(r_ty),
            ) {
                self.store.refined_bigint(lb.add(&rb))
            } else {
                TypeStore::BIGINT
            }
        } else if self.is_number_or_bool_like(l_ty) && self.is_number_or_bool_like(r_ty) {
            if let (Some(ln), Some(rn)) = (
                self.store.as_num_domain(l_ty),
                self.store.as_num_domain(r_ty),
            ) {
                self.store.refined_number(ln.add(&rn))
            } else {
                TypeStore::NUMBER
            }
        } else if self.store.is_gradual(l_ty) || self.store.is_gradual(r_ty) {
            if matches!(self.store.get(l_ty), Ty::Any) || matches!(self.store.get(r_ty), Ty::Any) {
                TypeStore::ANY
            } else if self.store.is_assignable(l_ty, TypeStore::STRING)
                && !self.store.is_gradual(l_ty)
                || self.store.is_assignable(r_ty, TypeStore::STRING) && !self.store.is_gradual(r_ty)
            {
                TypeStore::STRING
            } else if matches!(self.store.get(l_ty), Ty::Dynamic(_)) {
                l_ty
            } else {
                r_ty
            }
        } else {
            TypeStore::UNKNOWN
        }
    }

    fn to_arith_num_domain(&self, ty: TypeId) -> Option<NumDomain> {
        if self.store.is_gradual(ty)
            || matches!(self.store.get(ty), Ty::Never | Ty::Error | Ty::Unknown)
        {
            return None;
        }
        if let Some(nd) = self.store.as_num_domain(ty) {
            return Some(nd);
        }
        if let Some(sd) = self.store.as_str_domain(ty) {
            return Some(sd.to_number_domain());
        }
        if matches!(self.store.get(ty), Ty::Undefined) {
            return Some(NumDomain::explicit_nan());
        }
        None
    }

    fn is_already_pure_nan(&self, ty: TypeId) -> bool {
        self.store
            .as_num_domain(ty)
            .is_some_and(|nd| nd.is_pure_nan())
    }

    fn check_nan_arith(
        &mut self,
        expr_id: ExprId,
        op_str: &str,
        l_ty: TypeId,
        r_ty: TypeId,
        out: &NumDomain,
    ) {
        if out.is_pure_nan() && !self.is_already_pure_nan(l_ty) && !self.is_already_pure_nan(r_ty) {
            self.emit(
                TypeDiagCode::NanArithmetic,
                expr_id,
                format!(
                    "Arithmetic operation `{}` {} `{}` always produces NaN",
                    self.store.display(l_ty),
                    op_str,
                    self.store.display(r_ty)
                ),
                Some("Convert operands to valid numbers or guard against zero/NaN".to_string()),
            );
        }
    }

    fn emit_bigint_type_error(&mut self, expr_id: ExprId, msg: String) -> TypeId {
        self.record_thrown_error_names(&["TypeError"]);
        if self.in_try_catch_depth == 0 && !self.in_expected_throw {
            self.emit(TypeDiagCode::AlwaysThrows, expr_id, msg, None);
        }
        TypeStore::NEVER
    }

    fn is_mixed_bigint_non_bigint(&self, l_ty: TypeId, r_ty: TypeId) -> bool {
        (self.is_bigint_like(l_ty) && self.is_concrete_non_bigint(r_ty))
            || (self.is_concrete_non_bigint(l_ty) && self.is_bigint_like(r_ty))
    }

    pub(super) fn infer_binary(
        &mut self,
        expr_id: ExprId,
        op: BinaryOp,
        left: ExprId,
        right: ExprId,
        env: &mut FlowEnv,
    ) -> TypeId {
        let is_probe_cmp = matches!(
            op,
            BinaryOp::Eq | BinaryOp::Neq | BinaryOp::StrictEq | BinaryOp::StrictNeq
        );
        let l_is_nullish_lit = matches!(
            self.hir.exprs[left.0 as usize],
            Expr::Undefined | Expr::Null
        );
        let r_is_nullish_lit = matches!(
            self.hir.exprs[right.0 as usize],
            Expr::Undefined | Expr::Null
        );
        let l_is_str_lit = matches!(self.hir.exprs[left.0 as usize], Expr::Str(_));
        let r_is_str_lit = matches!(self.hir.exprs[right.0 as usize], Expr::Str(_));
        let l_ty = if is_probe_cmp && r_is_nullish_lit {
            self.infer_optional_chain_base(left, env)
        } else if is_probe_cmp
            && r_is_str_lit
            && let Expr::Member {
                object,
                prop,
                optional,
            } = self.hir.exprs[left.0 as usize].clone()
            && self
                .extract_access_path(object)
                .is_some_and(|p| self.resolve_path_type(&p, env) == TypeStore::UNKNOWN)
        {
            self.infer_member_probe(left, object, &prop, optional, env)
        } else {
            if is_probe_cmp {
                self.probe_eval_depth += 1;
            }
            let ty = self.infer_expr(left, env, None);
            if is_probe_cmp {
                self.probe_eval_depth -= 1;
            }
            ty
        };
        let r_ty = if is_probe_cmp && l_is_nullish_lit {
            self.infer_optional_chain_base(right, env)
        } else if is_probe_cmp
            && l_is_str_lit
            && let Expr::Member {
                object,
                prop,
                optional,
            } = self.hir.exprs[right.0 as usize].clone()
            && self
                .extract_access_path(object)
                .is_some_and(|p| self.resolve_path_type(&p, env) == TypeStore::UNKNOWN)
        {
            self.infer_member_probe(right, object, &prop, optional, env)
        } else {
            if is_probe_cmp {
                self.probe_eval_depth += 1;
            }
            let ty = self.infer_expr(right, env, None);
            if is_probe_cmp {
                self.probe_eval_depth -= 1;
            }
            ty
        };
        self.record_binary_op_param_demand(op, left, right, l_ty, r_ty, env);
        match op {
            BinaryOp::Add | BinaryOp::Lt | BinaryOp::Lte | BinaryOp::Gt | BinaryOp::Gte => {
                self.mark_unguarded_dynamic_param_use(left, env);
                self.mark_unguarded_dynamic_param_use(right, env);
            }
            BinaryOp::Sub
            | BinaryOp::Mul
            | BinaryOp::Div
            | BinaryOp::Mod
            | BinaryOp::Pow
            | BinaryOp::BitOr
            | BinaryOp::BitAnd
            | BinaryOp::BitXor
            | BinaryOp::Shl
            | BinaryOp::Shr
            | BinaryOp::Ushr
                if !self.is_unconditional_entry_flow() =>
            {
                self.mark_unguarded_dynamic_param_use(left, env);
                self.mark_unguarded_dynamic_param_use(right, env);
            }
            _ => {}
        }
        if self.options.certified
            && matches!(
                op,
                BinaryOp::Add
                    | BinaryOp::Sub
                    | BinaryOp::Mul
                    | BinaryOp::Div
                    | BinaryOp::Mod
                    | BinaryOp::Pow
                    | BinaryOp::Lt
                    | BinaryOp::Lte
                    | BinaryOp::Gt
                    | BinaryOp::Gte
            )
        {
            self.check_certified_impure_coercion(left, l_ty, "binary operator");
            self.check_certified_impure_coercion(right, r_ty, "binary operator");
        }
        match op {
            BinaryOp::Add => {
                if let Some(err) = eval_inline_add_throw(&self.store, l_ty, r_ty) {
                    self.record_thrown_error_names(&[err.display_name()]);
                    if self.in_try_catch_depth == 0 && !self.in_expected_throw {
                        self.emit(
                            TypeDiagCode::AlwaysThrows,
                            expr_id,
                            format!(
                                "Operation `+` between `{}` and `{}` always throws {}",
                                self.store.display(l_ty),
                                self.store.display(r_ty),
                                err.display_name()
                            ),
                            None,
                        );
                    }
                    return TypeStore::NEVER;
                }
                self.infer_add_type(l_ty, r_ty)
            }
            BinaryOp::Sub => {
                if self.check_symbol_numeric_operand(expr_id, "-", l_ty, Some(r_ty)) {
                    return TypeStore::NEVER;
                }
                if self.is_mixed_bigint_non_bigint(l_ty, r_ty) {
                    return self.emit_bigint_type_error(
                        expr_id,
                        format!(
                            "Cannot mix BigInt and `{}` with `-`",
                            self.store.display(if self.is_bigint_like(l_ty) {
                                r_ty
                            } else {
                                l_ty
                            })
                        ),
                    );
                }
                if let (Some(lb), Some(rb)) = (
                    self.store.as_bigint_domain(l_ty),
                    self.store.as_bigint_domain(r_ty),
                ) {
                    self.store.refined_bigint(lb.sub(&rb))
                } else if let (Some(ln), Some(rn)) = (
                    self.to_arith_num_domain(l_ty),
                    self.to_arith_num_domain(r_ty),
                ) {
                    let out = ln.sub(&rn);
                    self.check_nan_arith(expr_id, "-", l_ty, r_ty, &out);
                    self.store.refined_number(out)
                } else {
                    self.numeric_or_bigint_fallback(l_ty, r_ty)
                }
            }
            BinaryOp::Mul => {
                if self.check_symbol_numeric_operand(expr_id, "*", l_ty, Some(r_ty)) {
                    return TypeStore::NEVER;
                }
                if self.is_mixed_bigint_non_bigint(l_ty, r_ty) {
                    return self.emit_bigint_type_error(
                        expr_id,
                        format!(
                            "Cannot mix BigInt and `{}` with `*`",
                            self.store.display(if self.is_bigint_like(l_ty) {
                                r_ty
                            } else {
                                l_ty
                            })
                        ),
                    );
                }
                if let (Some(lb), Some(rb)) = (
                    self.store.as_bigint_domain(l_ty),
                    self.store.as_bigint_domain(r_ty),
                ) {
                    self.store.refined_bigint(lb.mul(&rb))
                } else if let (Some(ln), Some(rn)) = (
                    self.to_arith_num_domain(l_ty),
                    self.to_arith_num_domain(r_ty),
                ) {
                    let out = ln.mul(&rn);
                    self.check_nan_arith(expr_id, "*", l_ty, r_ty, &out);
                    self.store.refined_number(out)
                } else {
                    self.numeric_or_bigint_fallback(l_ty, r_ty)
                }
            }
            BinaryOp::Div => {
                if self.check_symbol_numeric_operand(expr_id, "/", l_ty, Some(r_ty)) {
                    return TypeStore::NEVER;
                }
                if let Some(ThrowState::Always(errs)) =
                    eval_inline_bigint_op_throw(&self.store, SymBinOp::Div, l_ty, r_ty)
                {
                    let err_name = errs[0].display_name();
                    self.record_thrown_error_names(&[err_name]);
                    if self.in_try_catch_depth == 0 && !self.in_expected_throw {
                        let msg = if err_name == "TypeError" {
                            format!(
                                "Cannot mix BigInt and other types with `/`; always throws {err_name}"
                            )
                        } else {
                            format!("BigInt division by zero always throws {err_name}")
                        };
                        self.emit(TypeDiagCode::AlwaysThrows, expr_id, msg, None);
                    }
                    return TypeStore::NEVER;
                }
                if let (Some(lb), Some(rb)) = (
                    self.store.as_bigint_domain(l_ty),
                    self.store.as_bigint_domain(r_ty),
                ) {
                    self.store.refined_bigint(lb.div(&rb))
                } else if let (Some(ln), Some(rn)) = (
                    self.to_arith_num_domain(l_ty),
                    self.to_arith_num_domain(r_ty),
                ) {
                    let out = ln.div(&rn);
                    self.check_nan_arith(expr_id, "/", l_ty, r_ty, &out);
                    self.store.refined_number(out)
                } else {
                    self.numeric_or_bigint_fallback(l_ty, r_ty)
                }
            }
            BinaryOp::Mod => {
                if self.check_symbol_numeric_operand(expr_id, "%", l_ty, Some(r_ty)) {
                    return TypeStore::NEVER;
                }
                if let Some(ThrowState::Always(errs)) =
                    eval_inline_bigint_op_throw(&self.store, SymBinOp::Mod, l_ty, r_ty)
                {
                    let err_name = errs[0].display_name();
                    self.record_thrown_error_names(&[err_name]);
                    if self.in_try_catch_depth == 0 && !self.in_expected_throw {
                        let msg = if err_name == "TypeError" {
                            format!(
                                "Cannot mix BigInt and other types with `%`; always throws {err_name}"
                            )
                        } else {
                            format!("BigInt remainder by zero always throws {err_name}")
                        };
                        self.emit(TypeDiagCode::AlwaysThrows, expr_id, msg, None);
                    }
                    return TypeStore::NEVER;
                }
                if self.is_bigint_like(l_ty) && self.is_bigint_like(r_ty) {
                    TypeStore::BIGINT
                } else if let (Some(ln), Some(rn)) = (
                    self.to_arith_num_domain(l_ty),
                    self.to_arith_num_domain(r_ty),
                ) {
                    let out = ln.rem(&rn);
                    self.check_nan_arith(expr_id, "%", l_ty, r_ty, &out);
                    self.store.refined_number(out)
                } else {
                    self.numeric_or_bigint_fallback(l_ty, r_ty)
                }
            }
            BinaryOp::Pow => {
                if self.check_symbol_numeric_operand(expr_id, "**", l_ty, Some(r_ty)) {
                    return TypeStore::NEVER;
                }
                if let Some(ThrowState::Always(errs)) =
                    eval_inline_bigint_op_throw(&self.store, SymBinOp::Pow, l_ty, r_ty)
                {
                    let err_name = errs[0].display_name();
                    self.record_thrown_error_names(&[err_name]);
                    if self.in_try_catch_depth == 0 && !self.in_expected_throw {
                        let msg = if err_name == "TypeError" {
                            format!(
                                "Cannot mix BigInt and other types with `**`; always throws {err_name}"
                            )
                        } else {
                            format!("BigInt negative exponent always throws {err_name}")
                        };
                        self.emit(TypeDiagCode::AlwaysThrows, expr_id, msg, None);
                    }
                    return TypeStore::NEVER;
                }
                if self.is_bigint_like(l_ty) && self.is_bigint_like(r_ty) {
                    TypeStore::BIGINT
                } else if let (Some(ln), Some(rn)) = (
                    self.to_arith_num_domain(l_ty),
                    self.to_arith_num_domain(r_ty),
                ) {
                    let out = ln.pow(&rn);
                    self.check_nan_arith(expr_id, "**", l_ty, r_ty, &out);
                    self.store.refined_number(out)
                } else {
                    self.numeric_or_bigint_fallback(l_ty, r_ty)
                }
            }
            BinaryOp::BitOr => {
                if self.check_symbol_numeric_operand(expr_id, "|", l_ty, Some(r_ty)) {
                    return TypeStore::NEVER;
                }
                if self.is_mixed_bigint_non_bigint(l_ty, r_ty) {
                    return self.emit_bigint_type_error(
                        expr_id,
                        "Cannot mix BigInt and other types with `|`".to_string(),
                    );
                }
                if self.is_bigint_like(l_ty) && self.is_bigint_like(r_ty) {
                    if let (Some(lb), Some(rb)) = (
                        self.store.as_bigint_domain(l_ty),
                        self.store.as_bigint_domain(r_ty),
                    ) {
                        self.store.refined_bigint(lb.bit_or(&rb))
                    } else {
                        TypeStore::BIGINT
                    }
                } else if matches!(self.store.get(r_ty), Ty::NumberLiteral(bits) if f64::from_bits(*bits) == 0.0)
                    || matches!(self.store.get(l_ty), Ty::NumberLiteral(bits) if f64::from_bits(*bits) == 0.0)
                {
                    self.store.refined_number(NumDomain::int32())
                } else {
                    self.numeric_or_bigint_fallback(l_ty, r_ty)
                }
            }
            BinaryOp::Ushr => {
                if self.check_symbol_numeric_operand(expr_id, ">>>", l_ty, Some(r_ty)) {
                    return TypeStore::NEVER;
                }
                if self.is_bigint_like(l_ty) || self.is_bigint_like(r_ty) {
                    return self.emit_bigint_type_error(
                        expr_id,
                        "BigInts have no unsigned right shift, use `>>` instead".to_string(),
                    );
                }
                if matches!(self.store.get(r_ty), Ty::NumberLiteral(bits) if f64::from_bits(*bits) == 0.0)
                {
                    self.store.refined_number(NumDomain::uint32())
                } else {
                    TypeStore::NUMBER
                }
            }
            BinaryOp::BitAnd | BinaryOp::BitXor | BinaryOp::Shl | BinaryOp::Shr => {
                let op_str = match op {
                    BinaryOp::BitAnd => "&",
                    BinaryOp::BitXor => "^",
                    BinaryOp::Shl => "<<",
                    BinaryOp::Shr => ">>",
                    _ => return TypeStore::ERROR,
                };
                if self.check_symbol_numeric_operand(expr_id, op_str, l_ty, Some(r_ty)) {
                    return TypeStore::NEVER;
                }
                if self.is_mixed_bigint_non_bigint(l_ty, r_ty) {
                    return self.emit_bigint_type_error(
                        expr_id,
                        format!("Cannot mix BigInt and other types with `{op_str}`"),
                    );
                }
                if self.is_bigint_like(l_ty) && self.is_bigint_like(r_ty) {
                    if let (Some(lb), Some(rb)) = (
                        self.store.as_bigint_domain(l_ty),
                        self.store.as_bigint_domain(r_ty),
                    ) {
                        let out = match op {
                            BinaryOp::BitAnd => lb.bit_and(&rb),
                            BinaryOp::BitXor => lb.bit_xor(&rb),
                            BinaryOp::Shl => lb.shl(&rb),
                            BinaryOp::Shr => lb.shr(&rb),
                            _ => return TypeStore::BIGINT,
                        };
                        self.store.refined_bigint(out)
                    } else {
                        TypeStore::BIGINT
                    }
                } else {
                    self.numeric_or_bigint_fallback(l_ty, r_ty)
                }
            }
            BinaryOp::StrictEq | BinaryOp::StrictNeq => {
                self.check_typeof_typo(expr_id, left, right);
                if self.store.is_disjoint(l_ty, r_ty)
                    && !self.is_nullable_lifecycle_cmp(left, l_ty, right, r_ty)
                    && !self.is_oob_undef_cmp(left, l_ty, right, r_ty)
                {
                    self.emit(
                        TypeDiagCode::ImpossibleComparison,
                        expr_id,
                        format!(
                            "Comparison between `{}` and `{}` appears unintentional because the types have no overlap",
                            self.store.display(l_ty),
                            self.store.display(r_ty)
                        ),
                        None,
                    );
                }
                TypeStore::BOOLEAN
            }
            BinaryOp::Eq | BinaryOp::Neq => {
                self.check_typeof_typo(expr_id, left, right);
                let l_null_proto = crate::summary::eval::is_null_proto_no_prim(&self.store, l_ty);
                let r_null_proto = crate::summary::eval::is_null_proto_no_prim(&self.store, r_ty);
                let is_prim_for_eq = |ty: TypeId| {
                    matches!(
                        self.store.get(ty),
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
                    )
                };
                if (l_null_proto && is_prim_for_eq(r_ty)) || (r_null_proto && is_prim_for_eq(l_ty))
                {
                    return self.emit_coercion_type_error(
                        expr_id,
                        "Cannot convert object to primitive value in loose equality".to_string(),
                    );
                }
                TypeStore::BOOLEAN
            }
            BinaryOp::Lt | BinaryOp::Lte | BinaryOp::Gt | BinaryOp::Gte => {
                if self.check_symbol_numeric_operand(expr_id, "<", l_ty, Some(r_ty)) {
                    return TypeStore::NEVER;
                }
                TypeStore::BOOLEAN
            }
            BinaryOp::In => {
                if let Some(t) = self.check_in_rhs(expr_id, right, r_ty, env) {
                    t
                } else {
                    TypeStore::BOOLEAN
                }
            }
            BinaryOp::Instanceof => {
                if let Some(t) = self.check_instanceof_rhs(expr_id, r_ty) {
                    t
                } else {
                    TypeStore::BOOLEAN
                }
            }
        }
    }

    fn numeric_or_bigint_fallback(&mut self, l_ty: TypeId, r_ty: TypeId) -> TypeId {
        let is_proven_number = |s: &mut TypeStore, ty: TypeId| {
            ty != TypeStore::NEVER && !s.is_gradual(ty) && s.is_assignable(ty, TypeStore::NUMBER)
        };
        let is_proven_bigint = |s: &mut TypeStore, ty: TypeId| {
            ty != TypeStore::NEVER && !s.is_gradual(ty) && s.is_assignable(ty, TypeStore::BIGINT)
        };
        if is_proven_number(&mut self.store, l_ty) || is_proven_number(&mut self.store, r_ty) {
            return TypeStore::NUMBER;
        }
        if is_proven_bigint(&mut self.store, l_ty) || is_proven_bigint(&mut self.store, r_ty) {
            return TypeStore::BIGINT;
        }
        let l_obj = matches!(self.store.get(l_ty), Ty::Object(_));
        let r_obj = matches!(self.store.get(r_ty), Ty::Object(_));
        if matches!(self.store.get(l_ty), Ty::Unknown)
            || matches!(self.store.get(r_ty), Ty::Unknown)
            || (self.options.strict && (l_obj || r_obj))
        {
            self.number_or_bigint()
        } else {
            TypeStore::NUMBER
        }
    }
}
