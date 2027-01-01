use lyze_hir::{CallArg, Expr, ExprId};

use crate::infer::{InferCtx, TypeDiagCode};
use crate::ty::{Ty, TypeId, TypeStore};

impl<'a> InferCtx<'a> {
    pub(super) fn try_default_weak_ctor(
        &mut self,
        name: &str,
        args: &[ExprId],
        expected: Option<TypeId>,
        inst_sig_opt: Option<&crate::ty::FnSig>,
    ) -> Option<TypeId> {
        if !matches!(name, "WeakMap" | "WeakSet") {
            return None;
        }
        if args.is_empty() {
            if let Some(exp) = expected
                && let Ty::Object(o) = self.store.get(exp)
                && o.nominal
                    .is_some_and(|n| self.store.nominal_name(n) == name)
            {
                return Some(exp);
            }
            return Some(crate::stdlib_bridge::ensure_stdlib_nominal(
                &mut self.store,
                name,
            ));
        }
        if let Some(sig) = inst_sig_opt
            && self.store.contains_type_param(sig.ret)
        {
            return Some(crate::stdlib_bridge::ensure_stdlib_nominal(
                &mut self.store,
                name,
            ));
        }
        None
    }

    pub(super) fn is_builtin_ctor_skip_check(&self, name: &str) -> bool {
        matches!(
            name,
            "Array"
                | "Map"
                | "Set"
                | "WeakMap"
                | "WeakSet"
                | "RegExp"
                | "Date"
                | "URL"
                | "Error"
                | "TypeError"
                | "RangeError"
                | "SyntaxError"
                | "ReferenceError"
                | "URIError"
                | "EvalError"
                | "AggregateError"
        )
    }

    pub(super) fn is_definitely_non_weak_key(&self, ty: TypeId) -> bool {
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
            | Ty::RefinedSymbol(crate::domain::SymbolDomain::Registered(_))
            | Ty::Null
            | Ty::Undefined
            | Ty::Void => true,
            Ty::Union(members) => {
                !members.is_empty() && members.iter().all(|&m| self.is_definitely_non_weak_key(m))
            }
            _ => false,
        }
    }

    pub(super) fn is_definitely_primitive_including_symbol(&self, ty: TypeId) -> bool {
        match self.store.get(ty) {
            Ty::Symbol | Ty::RefinedSymbol(_) => true,
            Ty::Union(members) => {
                !members.is_empty()
                    && members
                        .iter()
                        .all(|&m| self.is_definitely_primitive_including_symbol(m))
            }
            _ => self.is_definitely_non_weak_key(ty),
        }
    }

    pub(super) fn check_weak_collection_method(
        &mut self,
        recv_ty: TypeId,
        prop: &str,
        args: &[CallArg],
    ) {
        let Ty::Object(o) = self.store.get(recv_ty) else {
            return;
        };
        let Some(nom) = o.nominal else {
            return;
        };
        let name = self.store.nominal_name(nom);
        let should_check = matches!(
            (name, prop),
            ("WeakMap", "set") | ("WeakSet", "add") | ("FinalizationRegistry", "register")
        );
        if !should_check {
            return;
        }
        let Some(arg0) = args.first() else {
            return;
        };
        let arg0_expr = arg0.expr_id();
        let arg0_ty = self.expr_types.get(arg0_expr.0 as usize).copied();
        if let Some(ty) = arg0_ty
            && self.is_definitely_non_weak_key(ty)
        {
            let kind = match name {
                "WeakMap" => "WeakMap key",
                "WeakSet" => "WeakSet value",
                "FinalizationRegistry" => "FinalizationRegistry target",
                _ => "weak reference target",
            };
            self.emit(
                TypeDiagCode::TypeMismatch,
                arg0_expr,
                format!(
                    "Invalid {kind} of type `{}`; expected an object or non-registered symbol",
                    self.store.display(ty)
                ),
                None,
            );
        }
    }

    pub(super) fn check_weak_or_proxy_ctor(
        &mut self,
        ctor_name: &str,
        args: &[ExprId],
        arg_tys: &[TypeId],
    ) -> bool {
        let mut emitted = false;
        match ctor_name {
            "WeakRef" => {
                if let (Some(&e), Some(&t)) = (args.first(), arg_tys.first())
                    && self.is_definitely_non_weak_key(t)
                {
                    self.emit(
                        TypeDiagCode::TypeMismatch,
                        e,
                        format!(
                            "Invalid WeakRef target of type `{}`; expected an object or non-registered symbol",
                            self.store.display(t)
                        ),
                        None,
                    );
                    emitted = true;
                }
            }
            "FinalizationRegistry" => {
                if let (Some(&e), Some(&t)) = (args.first(), arg_tys.first())
                    && self.is_definitely_primitive_including_symbol(t)
                {
                    self.emit(
                        TypeDiagCode::TypeMismatch,
                        e,
                        format!(
                            "FinalizationRegistry cleanup callback of type `{}` is not callable",
                            self.store.display(t)
                        ),
                        None,
                    );
                    emitted = true;
                }
            }
            "Proxy" => {
                if let (Some(&e), Some(&t)) = (args.first(), arg_tys.first())
                    && self.is_definitely_primitive_including_symbol(t)
                {
                    self.emit(
                        TypeDiagCode::TypeMismatch,
                        e,
                        format!(
                            "Cannot create proxy with non-object target of type `{}`",
                            self.store.display(t)
                        ),
                        None,
                    );
                    emitted = true;
                }
                if let (Some(&e), Some(&t)) = (args.get(1), arg_tys.get(1))
                    && self.is_definitely_primitive_including_symbol(t)
                {
                    self.emit(
                        TypeDiagCode::TypeMismatch,
                        e,
                        format!(
                            "Cannot create proxy with non-object handler of type `{}`",
                            self.store.display(t)
                        ),
                        None,
                    );
                    emitted = true;
                }
            }
            "WeakMap" => {
                if let Some(&arg0) = args.first()
                    && let Expr::Array(items) = self.hir.exprs[arg0.0 as usize].clone()
                {
                    for item in items {
                        if let lyze_hir::ArrayItem::Expr(entry_expr) = item
                            && let Expr::Array(pair) = self.hir.exprs[entry_expr.0 as usize].clone()
                            && let Some(lyze_hir::ArrayItem::Expr(k_expr)) = pair.first()
                            && let Some(&k_ty) = self.expr_types.get(k_expr.0 as usize)
                            && self.is_definitely_non_weak_key(k_ty)
                        {
                            self.emit(
                                TypeDiagCode::TypeMismatch,
                                *k_expr,
                                format!(
                                    "Invalid WeakMap key of type `{}`; expected an object or non-registered symbol",
                                    self.store.display(k_ty)
                                ),
                                None,
                            );
                            emitted = true;
                        }
                    }
                }
            }
            "WeakSet" => {
                if let Some(&arg0) = args.first()
                    && let Expr::Array(items) = self.hir.exprs[arg0.0 as usize].clone()
                {
                    for item in items {
                        if let lyze_hir::ArrayItem::Expr(v_expr) = item
                            && let Some(&v_ty) = self.expr_types.get(v_expr.0 as usize)
                            && self.is_definitely_non_weak_key(v_ty)
                        {
                            self.emit(
                                TypeDiagCode::TypeMismatch,
                                v_expr,
                                format!(
                                    "Invalid WeakSet value of type `{}`; expected an object or non-registered symbol",
                                    self.store.display(v_ty)
                                ),
                                None,
                            );
                            emitted = true;
                        }
                    }
                }
            }
            _ => {}
        }
        let _ = TypeStore::UNKNOWN;
        emitted
    }
}
