use lyze_hir::{BinaryOp, Expr, ExprId, LogicalOp, UnaryOp};

use crate::domain::{NumDomain, StrDomain};
use crate::summary::{SymBinOp, ThrowState, eval_inline_add_throw, eval_inline_bigint_op_throw};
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
        let arg_ty = self.infer_expr(arg, env, None);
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
                if let Some(nd) = self.store.as_num_domain(arg_ty) {
                    self.store.refined_number(nd.neg())
                } else if let Some(bd) = self.store.as_bigint_domain(arg_ty) {
                    self.store.refined_bigint(bd.neg())
                } else {
                    TypeStore::NUMBER
                }
            }
            UnaryOp::Plus => TypeStore::NUMBER,
            UnaryOp::BitNot => {
                if self.is_bigint_like(arg_ty) {
                    if let Some(bd) = self.store.as_bigint_domain(arg_ty) {
                        self.store.refined_bigint(bd.bit_not())
                    } else {
                        TypeStore::BIGINT
                    }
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
            TypeStore::ANY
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
        let l_ty = self.infer_expr(left, env, None);
        let r_ty = self.infer_expr(right, env, None);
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
                    TypeStore::NUMBER
                }
            }
            BinaryOp::Mul => {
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
                    TypeStore::NUMBER
                }
            }
            BinaryOp::Div => {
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
                    TypeStore::NUMBER
                }
            }
            BinaryOp::Mod => {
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
                    TypeStore::NUMBER
                }
            }
            BinaryOp::Pow => {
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
                    TypeStore::NUMBER
                }
            }
            BinaryOp::BitOr => {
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
                    TypeStore::NUMBER
                }
            }
            BinaryOp::Ushr => {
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
                if self.is_mixed_bigint_non_bigint(l_ty, r_ty) {
                    let op_str = match op {
                        BinaryOp::BitAnd => "&",
                        BinaryOp::BitXor => "^",
                        BinaryOp::Shl => "<<",
                        BinaryOp::Shr => ">>",
                        _ => unreachable!(),
                    };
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
                            _ => unreachable!(),
                        };
                        self.store.refined_bigint(out)
                    } else {
                        TypeStore::BIGINT
                    }
                } else {
                    TypeStore::NUMBER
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
                TypeStore::BOOLEAN
            }
            BinaryOp::Lt
            | BinaryOp::Lte
            | BinaryOp::Gt
            | BinaryOp::Gte
            | BinaryOp::In
            | BinaryOp::Instanceof => TypeStore::BOOLEAN,
        }
    }

    fn is_array_like_ty(&self, ty: TypeId) -> bool {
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
                if prop.as_ref() == "get" && matches!(self.store.get(obj_ty), Ty::Map(_, _)) {
                    return true;
                }
                if !matches!(prop.as_ref(), "pop" | "shift" | "at") {
                    return false;
                }
                self.is_array_like_ty(obj_ty)
            }
            _ => false,
        }
    }

    fn is_oob_undef_cmp(&self, left: ExprId, l_ty: TypeId, right: ExprId, r_ty: TypeId) -> bool {
        let target = if matches!(self.store.get(r_ty), Ty::Undefined) {
            Some(left)
        } else if matches!(self.store.get(l_ty), Ty::Undefined) {
            Some(right)
        } else {
            None
        };
        target.is_some_and(|eid| self.is_oob_undef_expr(eid))
    }

    fn is_nullable_lifecycle_cmp(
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

    fn check_typeof_typo(&mut self, expr_id: ExprId, left: ExprId, right: ExprId) {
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

    fn is_string_like(&self, ty: TypeId) -> bool {
        match self.store.get(ty) {
            Ty::String | Ty::StringLiteral(_) | Ty::RefinedString(_) => true,
            Ty::Union(members) => {
                !members.is_empty() && members.iter().all(|&m| self.is_string_like(m))
            }
            _ => false,
        }
    }

    fn is_bigint_like(&self, ty: TypeId) -> bool {
        match self.store.get(ty) {
            Ty::BigInt | Ty::RefinedBigInt(_) => true,
            Ty::Union(members) => {
                !members.is_empty() && members.iter().all(|&m| self.is_bigint_like(m))
            }
            _ => false,
        }
    }

    fn is_concrete_non_bigint(&self, ty: TypeId) -> bool {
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
    ) -> TypeId {
        let l_ty = self.infer_expr(left, env, None);
        let mut r_env = env.clone();
        match op {
            LogicalOp::And => {
                self.apply_condition_narrowing(left, true, &mut r_env);
                let r_ty = self.infer_expr(right, &mut r_env, None);
                let falsy_l = self.store.keep_falsy(l_ty);
                self.store.union([falsy_l, r_ty])
            }
            LogicalOp::Or => {
                self.apply_condition_narrowing(left, false, &mut r_env);
                let r_ty = self.infer_expr(right, &mut r_env, None);
                let truthy_l = self.store.keep_truthy(l_ty);
                self.store.union([truthy_l, r_ty])
            }
            LogicalOp::NullishCoalesce => {
                let non_null_l = self.store.remove_nullish(l_ty);
                let r_ty = self.infer_expr(right, &mut r_env, None);
                self.store.union([non_null_l, r_ty])
            }
        }
    }
}
