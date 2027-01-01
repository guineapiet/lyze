use lyze_hir::{Expr, ExprId};

use crate::builtins::lookup_member_on_type;
use crate::summary::CallThrowInfo;
use crate::ty::{Ty, TypeId, TypeStore};

use crate::infer::{FlowEnv, InferCtx, TypeDiagCode};

impl<'a> InferCtx<'a> {
    pub(super) fn try_infer_json_method(
        &mut self,
        expr_id: ExprId,
        callee: ExprId,
        recv_ty: TypeId,
        prop: &str,
        args: &[ExprId],
        env: &mut FlowEnv,
    ) -> Option<TypeId> {
        match prop {
            "parse" => self.try_infer_json_parse(expr_id, callee, recv_ty, args, env),
            "stringify" => self.try_infer_json_stringify(expr_id, callee, recv_ty, args, env),
            _ => None,
        }
    }

    fn try_infer_json_parse(
        &mut self,
        expr_id: ExprId,
        callee: ExprId,
        recv_ty: TypeId,
        args: &[ExprId],
        env: &mut FlowEnv,
    ) -> Option<TypeId> {
        let &arg0 = args.first()?;
        let arg_ty = self.infer_expr(arg0, env, None);
        for &extra in args.iter().skip(1) {
            let _ = self.infer_expr(extra, env, None);
        }
        let mty = lookup_member_on_type(&mut self.store, recv_ty, "parse");
        if let Some(m) = mty {
            self.record_expr(callee, m);
        }
        let literal_str = match self.store.get(arg_ty).clone() {
            Ty::StringLiteral(s) => Some(s),
            _ => self
                .store
                .as_str_domain(arg_ty)
                .and_then(|sd| sd.singleton_str().map(Box::from)),
        };
        if let Some(s) = literal_str {
            match serde_json::from_str::<serde_json::Value>(&s) {
                Err(_) => {
                    self.record_thrown_error_names(&["SyntaxError"]);
                    if self.in_try_catch_depth == 0 && !self.in_expected_throw {
                        self.emit(
                            TypeDiagCode::AlwaysThrows,
                            expr_id,
                            "JSON.parse on invalid JSON literal always throws SyntaxError"
                                .to_string(),
                            None,
                        );
                    }
                    self.call_throws
                        .insert(expr_id, CallThrowInfo::Always(vec!["SyntaxError".into()]));
                    return Some(TypeStore::NEVER);
                }
                Ok(_) => {
                    self.call_throws.insert(expr_id, CallThrowInfo::Never);
                    return Some(if self.options.strict_null() {
                        TypeStore::UNKNOWN
                    } else {
                        TypeStore::DYNAMIC_UNRESOLVED
                    });
                }
            }
        }
        if let Some(m) = mty
            && let Ty::Callable(c) = self.store.get(m).clone()
            && let Some(sig) = c.call_sigs.first()
        {
            if !sig.throws.is_empty() {
                self.record_declared_sync_throws(expr_id, &sig.throws);
            }
            if matches!(self.store.get(sig.ret), Ty::Unknown) && !self.options.strict_null() {
                return Some(TypeStore::DYNAMIC_UNRESOLVED);
            }
            return Some(sig.ret);
        }
        if let Some(nom) = self.store.stdlib_nominal_by_name("SyntaxError")
            && let Some(inst) = self.store.nominal_instance_ty(nom)
        {
            self.record_declared_sync_throws(expr_id, &[inst]);
        }
        Some(TypeStore::DYNAMIC_UNRESOLVED)
    }

    fn try_infer_json_stringify(
        &mut self,
        expr_id: ExprId,
        callee: ExprId,
        recv_ty: TypeId,
        args: &[ExprId],
        env: &mut FlowEnv,
    ) -> Option<TypeId> {
        let arg0_ty = args
            .first()
            .map(|&a| self.infer_expr(a, env, None))
            .unwrap_or(TypeStore::UNDEFINED);
        let replacer_ty = args.get(1).map(|&a| self.infer_expr(a, env, None));
        for &extra in args.iter().skip(2) {
            let _ = self.infer_expr(extra, env, None);
        }
        if let Some(m) = lookup_member_on_type(&mut self.store, recv_ty, "stringify") {
            self.record_expr(callee, m);
        }
        let has_replacer = replacer_ty
            .is_some_and(|t| !matches!(self.store.get(t), Ty::Null | Ty::Undefined | Ty::Void));
        if self.is_bigint_like(arg0_ty) && !has_replacer {
            self.record_thrown_error_names(&["TypeError"]);
            if self.in_try_catch_depth == 0 && !self.in_expected_throw {
                self.emit(
                    TypeDiagCode::AlwaysThrows,
                    expr_id,
                    "JSON.stringify cannot serialize a BigInt value (always throws TypeError)"
                        .to_string(),
                    None,
                );
            }
            self.call_throws
                .insert(expr_id, CallThrowInfo::Always(vec!["TypeError".into()]));
            return Some(TypeStore::NEVER);
        }
        if !has_replacer && self.may_contain_bigint(&arg0_ty) {
            self.record_thrown_error_names(&["TypeError"]);
            self.call_throws
                .insert(expr_id, CallThrowInfo::May(vec!["TypeError".into()]));
        }
        if has_replacer {
            return Some(if self.options.strict_null() {
                self.store.union([TypeStore::STRING, TypeStore::UNDEFINED])
            } else {
                TypeStore::STRING
            });
        }
        if self.is_always_json_undefined(arg0_ty) {
            return Some(TypeStore::UNDEFINED);
        }
        if self.may_be_json_undefined(arg0_ty)
            || (self.options.strict_null() && matches!(self.store.get(arg0_ty), Ty::Unknown))
        {
            return Some(self.store.union([TypeStore::STRING, TypeStore::UNDEFINED]));
        }
        Some(TypeStore::STRING)
    }

    fn may_contain_bigint(&self, ty: &TypeId) -> bool {
        match self.store.get(*ty) {
            Ty::BigInt | Ty::RefinedBigInt(_) => true,
            Ty::Union(members) => members.iter().any(|m| self.may_contain_bigint(m)),
            _ => false,
        }
    }

    fn is_always_json_undefined(&self, ty: TypeId) -> bool {
        match self.store.get(ty) {
            Ty::Undefined | Ty::Void | Ty::Symbol | Ty::RefinedSymbol(_) => true,
            Ty::Callable(c) => !c.call_sigs.is_empty(),
            Ty::Union(members) => {
                !members.is_empty() && members.iter().all(|&m| self.is_always_json_undefined(m))
            }
            _ => false,
        }
    }

    fn may_be_json_undefined(&self, ty: TypeId) -> bool {
        match self.store.get(ty) {
            Ty::Undefined | Ty::Void | Ty::Symbol | Ty::RefinedSymbol(_) => true,
            Ty::Callable(c) => !c.call_sigs.is_empty(),
            Ty::Union(members) => members.iter().any(|&m| self.may_be_json_undefined(m)),
            _ => false,
        }
    }
    pub(super) fn is_json_ident(&self, receiver: ExprId) -> bool {
        matches!(
            &self.hir.exprs[receiver.0 as usize],
            Expr::Ident { ref_id }
                if &*self.hir.references[ref_id.0 as usize].name == "JSON"
                    && self.hir.references[ref_id.0 as usize].resolved.is_none()
        )
    }

    pub(super) fn try_infer_string_call(
        &mut self,
        expr_id: ExprId,
        callee: ExprId,
        args: &[lyze_hir::CallArg],
        env: &mut FlowEnv,
    ) -> TypeId {
        let mut first_ty = None;
        for (i, &arg) in args.iter().enumerate() {
            let t = self.infer_expr(arg.expr_id(), env, None);
            if i == 0 && !arg.is_spread() {
                first_ty = Some(t);
            }
        }
        if let Some(&g_ty) = self.builtins.globals.get("String") {
            self.record_expr(callee, g_ty);
        }
        if let Some(arg0_ty) = first_ty
            && crate::summary::eval::is_null_proto_no_prim(&self.store, arg0_ty)
        {
            self.record_thrown_error_names(&["TypeError"]);
            if self.in_try_catch_depth == 0 && !self.in_expected_throw {
                self.emit(
                    TypeDiagCode::AlwaysThrows,
                    expr_id,
                    "Cannot convert object to primitive value in `String()`".to_string(),
                    None,
                );
            }
            return TypeStore::NEVER;
        }
        TypeStore::STRING
    }
}
