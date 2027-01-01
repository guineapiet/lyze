use lyze_hir::{AssignTarget, CallArg, Expr, ExprId};

use crate::ty::{Ty, TypeId, TypeStore};

use super::proof_cert::EscapeHatchKind;
use super::{InferCtx, TypeDiagCode};

impl<'a> InferCtx<'a> {
    pub(super) fn check_certified_unit_envelope(&mut self) {
        if !self.options.certified {
            return;
        }
        if !self.hir.is_module && self.hir.scopes.first().is_some_and(|root| !root.is_strict) {
            let anchor = ExprId(0);
            self.record_escape_hatch(
                EscapeHatchKind::SloppyNonStrict,
                None,
                None,
                "classic script is not in strict mode",
            );
            self.emit(
                TypeDiagCode::CertifiedDynamicEscape,
                anchor,
                "Certified mode requires strict mode (`\"use strict\"` or ES module)".to_string(),
                Some(
                    "Add `\"use strict\";` at the top of the script or use ES module syntax"
                        .to_string(),
                ),
            );
        }
        let with_exprs = self.hir.with_stmt_exprs.clone();
        for with_expr in with_exprs {
            self.record_escape_hatch(
                EscapeHatchKind::WithStmt,
                Some(with_expr),
                None,
                "`with` statement",
            );
            self.emit(
                TypeDiagCode::CertifiedDynamicEscape,
                with_expr,
                "`with` statements are forbidden in certified mode".to_string(),
                Some("Reference object properties explicitly instead of using `with`".to_string()),
            );
        }
    }

    pub(super) fn check_certified_call(
        &mut self,
        expr_id: ExprId,
        callee: ExprId,
        args: &[CallArg],
    ) {
        if !self.options.certified {
            return;
        }
        let mut effective_callee = callee;
        loop {
            match &self.hir.exprs[effective_callee.0 as usize] {
                Expr::Sequence(exprs) if !exprs.is_empty() => {
                    if let Some(&last) = exprs.last() {
                        effective_callee = last;
                    } else {
                        break;
                    }
                }
                _ => break,
            }
        }
        match &self.hir.exprs[effective_callee.0 as usize] {
            Expr::Ident { ref_id } => {
                let name = self.hir.references[ref_id.0 as usize].name.as_ref();
                match name {
                    "eval" => {
                        self.record_escape_hatch(
                            EscapeHatchKind::EvalCall,
                            Some(expr_id),
                            None,
                            "eval()",
                        );
                        self.emit(
                            TypeDiagCode::CertifiedDynamicEscape,
                            expr_id,
                            "`eval()` is forbidden in certified mode".to_string(),
                            None,
                        );
                    }
                    "Function" => {
                        self.record_escape_hatch(
                            EscapeHatchKind::NewFunction,
                            Some(expr_id),
                            None,
                            "Function()",
                        );
                        self.emit(
                            TypeDiagCode::CertifiedDynamicEscape,
                            expr_id,
                            "`Function()` dynamic code generation is forbidden in certified mode"
                                .to_string(),
                            None,
                        );
                    }
                    "setTimeout" | "setInterval" => {
                        if let Some(arg0) = args.first()
                            && let Some(arg_ty) =
                                self.expr_types.get(arg0.expr_id().0 as usize).copied()
                            && matches!(
                                self.store.get(arg_ty),
                                Ty::String | Ty::StringLiteral(_) | Ty::RefinedString(_)
                            )
                        {
                            self.record_escape_hatch(
                                EscapeHatchKind::EvalCall,
                                Some(expr_id),
                                None,
                                format!("{name}(string)"),
                            );
                            self.emit(
                                TypeDiagCode::CertifiedDynamicEscape,
                                expr_id,
                                format!(
                                    "String-evaluated `{name}(...)` is forbidden in certified mode"
                                ),
                                Some("Pass a function callback instead of a string".to_string()),
                            );
                        }
                    }
                    _ => {}
                }
            }
            Expr::Member { object, prop, .. } => {
                if let Expr::Ident { ref_id } = &self.hir.exprs[object.0 as usize] {
                    let obj_name = self.hir.references[ref_id.0 as usize].name.as_ref();
                    if matches!(obj_name, "globalThis" | "window" | "self")
                        && matches!(prop.as_ref(), "eval" | "Function")
                    {
                        let kind = if prop.as_ref() == "eval" {
                            EscapeHatchKind::EvalCall
                        } else {
                            EscapeHatchKind::NewFunction
                        };
                        self.record_escape_hatch(
                            kind,
                            Some(expr_id),
                            None,
                            format!("{obj_name}.{prop}"),
                        );
                        self.emit(
                            TypeDiagCode::CertifiedDynamicEscape,
                            expr_id,
                            format!("`{obj_name}.{prop}(...)` is forbidden in certified mode"),
                            None,
                        );
                    } else if matches!(
                        (obj_name, prop.as_ref()),
                        ("Object", "setPrototypeOf") | ("Reflect", "setPrototypeOf")
                    ) {
                        self.record_escape_hatch(
                            EscapeHatchKind::PrototypeMutation,
                            Some(expr_id),
                            None,
                            format!("{obj_name}.setPrototypeOf"),
                        );
                        self.emit(
                            TypeDiagCode::CertifiedDynamicEscape,
                            expr_id,
                            format!(
                                "`{obj_name}.setPrototypeOf(...)` is forbidden in certified mode"
                            ),
                            None,
                        );
                    } else if obj_name == "Proxy" && prop.as_ref() == "revocable" {
                        self.record_escape_hatch(
                            EscapeHatchKind::ProxyCreation,
                            Some(expr_id),
                            None,
                            "Proxy.revocable",
                        );
                        self.emit(
                            TypeDiagCode::CertifiedDynamicEscape,
                            expr_id,
                            "`Proxy.revocable(...)` is forbidden in certified mode".to_string(),
                            None,
                        );
                    }
                }
            }
            _ => {}
        }
    }

    pub(super) fn check_certified_new(&mut self, expr_id: ExprId, callee: ExprId) {
        if !self.options.certified {
            return;
        }
        if let Expr::Ident { ref_id } = &self.hir.exprs[callee.0 as usize] {
            let name = self.hir.references[ref_id.0 as usize].name.as_ref();
            if name == "Function" {
                self.record_escape_hatch(
                    EscapeHatchKind::NewFunction,
                    Some(expr_id),
                    None,
                    "new Function()",
                );
                self.emit(
                    TypeDiagCode::CertifiedDynamicEscape,
                    expr_id,
                    "`new Function(...)` is forbidden in certified mode".to_string(),
                    None,
                );
            } else if name == "Proxy" {
                self.record_escape_hatch(
                    EscapeHatchKind::ProxyCreation,
                    Some(expr_id),
                    None,
                    "new Proxy()",
                );
                self.emit(
                    TypeDiagCode::CertifiedDynamicEscape,
                    expr_id,
                    "`new Proxy(...)` is forbidden in certified mode".to_string(),
                    None,
                );
            }
        }
    }

    pub(super) fn check_certified_assign(&mut self, expr_id: ExprId, target: &AssignTarget) {
        if !self.options.certified {
            return;
        }
        if let AssignTarget::Member { object, prop, .. } = target {
            if prop.as_ref() == "__proto__" {
                self.record_escape_hatch(
                    EscapeHatchKind::PrototypeMutation,
                    Some(expr_id),
                    None,
                    "__proto__ assignment",
                );
                self.emit(
                    TypeDiagCode::CertifiedDynamicEscape,
                    expr_id,
                    "Mutating `__proto__` is forbidden in certified mode".to_string(),
                    None,
                );
                return;
            }
            if let Expr::Member {
                object: root,
                prop: root_prop,
                ..
            } = &self.hir.exprs[object.0 as usize]
                && root_prop.as_ref() == "prototype"
                && let Expr::Ident { ref_id } = &self.hir.exprs[root.0 as usize]
            {
                let target_name = self.hir.references[ref_id.0 as usize].name.as_ref();
                self.record_escape_hatch(
                    EscapeHatchKind::PrototypeMutation,
                    Some(expr_id),
                    None,
                    format!("{target_name}.prototype.{prop}"),
                );
                self.emit(
                    TypeDiagCode::CertifiedDynamicEscape,
                    expr_id,
                    format!(
                        "Mutating `{target_name}.prototype.{prop}` is forbidden in certified mode"
                    ),
                    Some("Define methods inside a `class` body instead".to_string()),
                );
            }
        }
    }

    pub(in crate::infer) fn check_certified_dynamic_use(
        &mut self,
        expr_id: ExprId,
        target_expr: ExprId,
        ty: TypeId,
        env: &super::FlowEnv,
        context: &str,
    ) -> bool {
        if !self.options.certified {
            return false;
        }
        if !matches!(self.store.get(ty), Ty::Any | Ty::Dynamic(_)) {
            return false;
        }
        if matches!(
            self.store.get(ty),
            Ty::Dynamic(crate::ty::DynamicReason::UnannotatedParam)
        ) && self.is_unconditional_entry_flow()
            && self
                .extract_non_optional_param_chain(target_expr, env)
                .is_some()
        {
            return false;
        }
        self.record_escape_hatch(
            EscapeHatchKind::GradualDowncast,
            Some(expr_id),
            None,
            format!("{} in {context}", self.store.display(ty)),
        );
        self.emit(
            TypeDiagCode::CertifiedGradualDowncast,
            expr_id,
            format!(
                "Unchecked dynamic `{}` used in {context} is forbidden in certified mode",
                self.store.display(ty)
            ),
            Some("Narrow or validate the value before using it".to_string()),
        );
        true
    }

    pub(super) fn check_certified_downcast_in_env(
        &mut self,
        expr_id: ExprId,
        actual: TypeId,
        expected: TypeId,
        context: &str,
        env: &super::FlowEnv,
    ) -> bool {
        if !self.options.certified {
            return false;
        }
        if matches!(
            self.store.get(actual),
            Ty::Dynamic(crate::ty::DynamicReason::UnannotatedParam)
        ) && self.is_unconditional_entry_flow()
            && self
                .extract_non_optional_param_chain(expr_id, env)
                .is_some()
        {
            return false;
        }
        if let (Ty::Object(so), Ty::Object(do_)) = (
            self.store.get(actual).clone(),
            self.store.get(expected).clone(),
        ) && so.open
            && do_.nominal.is_none()
            && do_.properties.iter().any(|dp| {
                !dp.optional
                    && !so.properties.iter().any(|sp| sp.name == dp.name)
                    && so
                        .nominal
                        .is_none_or(|sn| self.store.peek_nominal_member(sn, &dp.name).is_none())
            })
        {
            self.record_escape_hatch(
                EscapeHatchKind::GradualDowncast,
                Some(expr_id),
                None,
                format!(
                    "{} -> {}",
                    self.store.display(actual),
                    self.store.display(expected)
                ),
            );
            self.emit(
                TypeDiagCode::CertifiedGradualDowncast,
                expr_id,
                format!(
                    "Implicit gradual downcast from `{}` to `{}` in {context} is forbidden in certified mode",
                    self.store.display(actual),
                    self.store.display(expected)
                ),
                Some(
                    "Narrow or validate the value before assigning to a concrete type".to_string(),
                ),
            );
            return true;
        }
        self.check_certified_downcast(expr_id, actual, expected, context)
    }

    pub(in crate::infer) fn check_certified_downcast(
        &mut self,
        expr_id: ExprId,
        actual: TypeId,
        expected: TypeId,
        context: &str,
    ) -> bool {
        if !self.options.certified {
            return false;
        }
        if expected == TypeStore::UNKNOWN
            || matches!(
                self.store.get(expected),
                Ty::Unknown | Ty::Any | Ty::Dynamic(_) | Ty::Error
            )
        {
            return false;
        }
        if matches!(self.store.get(actual), Ty::Any | Ty::Dynamic(_)) {
            self.record_escape_hatch(
                EscapeHatchKind::GradualDowncast,
                Some(expr_id),
                None,
                format!(
                    "{} -> {}",
                    self.store.display(actual),
                    self.store.display(expected)
                ),
            );
            self.emit(
                TypeDiagCode::CertifiedGradualDowncast,
                expr_id,
                format!(
                    "Implicit gradual downcast from `{}` to `{}` in {context} is forbidden in certified mode",
                    self.store.display(actual),
                    self.store.display(expected)
                ),
                Some("Narrow or validate the value before assigning to a concrete type".to_string()),
            );
            return true;
        }
        false
    }

    pub(super) fn check_certified_container_invariance(
        &mut self,
        expr_id: ExprId,
        actual: TypeId,
        expected: TypeId,
        is_fresh_literal: bool,
    ) -> bool {
        if !self.options.certified || is_fresh_literal {
            return false;
        }
        match (
            self.store.get(actual).clone(),
            self.store.get(expected).clone(),
        ) {
            (Ty::Array(a_elem), Ty::Array(e_elem)) if a_elem != e_elem => {
                if !self.store.is_assignable(e_elem, a_elem) {
                    self.emit(
                        TypeDiagCode::CertifiedVarianceViolation,
                        expr_id,
                        format!(
                            "Aliased mutable array `{}` is not invariant with `{}` in certified mode",
                            self.store.display(actual),
                            self.store.display(expected)
                        ),
                        Some("Use a fresh array literal or copy the array before widening".to_string()),
                    );
                    return true;
                }
            }
            (Ty::Map(ak, av), Ty::Map(ek, ev)) if ak != ek || av != ev => {
                if !self.store.is_assignable(ek, ak) || !self.store.is_assignable(ev, av) {
                    self.emit(
                        TypeDiagCode::CertifiedVarianceViolation,
                        expr_id,
                        format!(
                            "Aliased mutable Map `{}` is not invariant with `{}` in certified mode",
                            self.store.display(actual),
                            self.store.display(expected)
                        ),
                        None,
                    );
                    return true;
                }
            }
            (Ty::Set(a_elem), Ty::Set(e_elem)) if a_elem != e_elem => {
                if !self.store.is_assignable(e_elem, a_elem) {
                    self.emit(
                        TypeDiagCode::CertifiedVarianceViolation,
                        expr_id,
                        format!(
                            "Aliased mutable Set `{}` is not invariant with `{}` in certified mode",
                            self.store.display(actual),
                            self.store.display(expected)
                        ),
                        None,
                    );
                    return true;
                }
            }
            (Ty::Object(a_obj), Ty::Object(e_obj)) => {
                if a_obj.frozen {
                    return false;
                }
                for e_prop in &e_obj.properties {
                    if e_prop.readonly {
                        continue;
                    }
                    if let Some(a_prop) = a_obj.properties.iter().find(|p| p.name == e_prop.name)
                        && a_prop.ty != e_prop.ty
                        && !self.store.is_assignable(e_prop.ty, a_prop.ty)
                    {
                        self.emit(
                            TypeDiagCode::CertifiedVarianceViolation,
                            expr_id,
                            format!(
                                "Mutable property `{}` with type `{}` is not invariant with `{}` in certified mode",
                                e_prop.name,
                                self.store.display(a_prop.ty),
                                self.store.display(e_prop.ty)
                            ),
                            Some("Mark the property `@readonly` or match the exact type".to_string()),
                        );
                        return true;
                    }
                }
            }
            _ => {}
        }
        false
    }

    fn is_certified_primitive_demanded_param(&self, expr_id: ExprId, ty: TypeId) -> bool {
        if ty != TypeStore::DYNAMIC_PARAM {
            return false;
        }
        let lyze_hir::Expr::Ident { ref_id } = self.hir.exprs[expr_id.0 as usize] else {
            return false;
        };
        let Some(b) = self.hir.references[ref_id.0 as usize].resolved else {
            return false;
        };
        for frame in self.param_demand_stack.iter().rev() {
            if let Some(entry) = frame.entries.iter().find(|e| e.binding == b)
                && let Some(d_ty) = entry.demanded_ty
            {
                return !self.store.is_gradual(d_ty)
                    && !matches!(self.store.get(d_ty), Ty::Unknown | Ty::Object(_));
            }
        }
        false
    }

    pub(super) fn check_certified_impure_coercion(
        &mut self,
        expr_id: ExprId,
        ty: TypeId,
        op_desc: &str,
    ) {
        if !self.options.certified {
            return;
        }
        let is_impure = matches!(
            self.store.get(ty),
            Ty::Unknown | Ty::Object(_) | Ty::Any | Ty::Dynamic(_)
        ) && !self.is_certified_primitive_demanded_param(expr_id, ty);
        if is_impure {
            self.record_escape_hatch(
                EscapeHatchKind::ImpureObjectCoercion,
                Some(expr_id),
                None,
                format!("{op_desc} on {}", self.store.display(ty)),
            );
            self.emit(
                TypeDiagCode::CertifiedImpureCoercion,
                expr_id,
                format!(
                    "Implicit coercion on `{}` in `{op_desc}` is forbidden in certified mode",
                    self.store.display(ty)
                ),
                Some("Convert explicitly to a primitive before using this operator".to_string()),
            );
        }
    }

    pub(super) fn check_certified_template_expr(&mut self, expr_id: ExprId, ty: TypeId) {
        if !self.options.certified {
            return;
        }
        let is_impure = matches!(
            self.store.get(ty),
            Ty::Unknown | Ty::Object(_) | Ty::Any | Ty::Dynamic(_)
        ) && !self.is_certified_primitive_demanded_param(expr_id, ty);
        if is_impure {
            self.record_escape_hatch(
                EscapeHatchKind::ImpureObjectCoercion,
                Some(expr_id),
                None,
                format!("template interpolation of {}", self.store.display(ty)),
            );
            self.emit(
                TypeDiagCode::CertifiedImpureCoercion,
                expr_id,
                format!(
                    "Implicit string coercion of `{}` in template literal is forbidden in certified mode",
                    self.store.display(ty)
                ),
                Some("Convert explicitly with `String(...)` or narrow to a primitive".to_string()),
            );
        }
    }

    pub(super) fn is_fresh_literal_expr(&self, expr_id: ExprId) -> bool {
        matches!(
            self.hir.exprs.get(expr_id.0 as usize),
            Some(Expr::Array(_) | Expr::Object(_))
        )
    }

    pub(super) fn is_pure_certified_call(&self, callee: ExprId) -> bool {
        let Some(expr) = self.hir.exprs.get(callee.0 as usize) else {
            return false;
        };
        match expr {
            Expr::Member { object, prop, .. } => {
                let Some(Expr::Ident { ref_id }) = self.hir.exprs.get(object.0 as usize) else {
                    return false;
                };
                let obj_name = self.hir.references[ref_id.0 as usize].name.as_ref();
                matches!(
                    (obj_name, prop.as_ref()),
                    ("Math", _)
                        | (
                            "Number",
                            "isFinite" | "isNaN" | "isInteger" | "isSafeInteger"
                        )
                        | ("Object", "is")
                        | ("Array", "isArray")
                )
            }
            _ => false,
        }
    }

    pub(super) fn invalidate_mutable_paths_after_call(
        &self,
        callee: ExprId,
        env: &mut super::FlowEnv,
    ) {
        if !self.options.certified || env.path_narrowings.is_empty() {
            return;
        }
        if self.is_pure_certified_call(callee) {
            return;
        }
        env.path_narrowings.clear();
    }

    pub(super) fn unwrap_object_getter_prop(
        &mut self,
        value: ExprId,
        fn_ty: TypeId,
        env: &mut super::FlowEnv,
    ) -> TypeId {
        let Some(Expr::Function(func)) = self.hir.exprs.get(value.0 as usize).cloned() else {
            return fn_ty;
        };
        if !func.is_getter {
            return fn_ty;
        }
        for entry in &self.write_log {
            let bi = entry.binding.0 as usize;
            if bi < env.bindings.len() {
                let cur = env.bindings[bi];
                let joined = self.store.union([cur, entry.ty]);
                env.bindings[bi] = joined;
            }
        }
        if let Ty::Callable(c) = self.store.get(fn_ty)
            && let Some(sig) = c.call_sigs.first()
        {
            return sig.ret;
        }
        fn_ty
    }

    pub(super) fn hir_has_getter_named(&self, name: &str) -> bool {
        for stmt in &self.hir.stmts {
            if let lyze_hir::Stmt::ClassDecl(cls) = stmt
                && cls.methods.iter().any(|m| {
                    matches!(m.kind, lyze_hir::ClassMethodKind::Get) && m.name.as_ref() == name
                })
            {
                return true;
            }
        }
        for expr in &self.hir.exprs {
            if let Expr::Class(cls) = expr
                && cls.methods.iter().any(|m| {
                    matches!(m.kind, lyze_hir::ClassMethodKind::Get) && m.name.as_ref() == name
                })
            {
                return true;
            }
        }
        false
    }
}
