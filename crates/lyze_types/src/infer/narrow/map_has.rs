use lyze_hir::{Expr, ExprId};

use crate::infer::flow::{AccessPath, AccessRoot};
use crate::infer::{FlowEnv, InferCtx};
use crate::ty::{Ty, TypeId, TypeStore};

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(in crate::infer) enum MapKeyFact {
    Path(AccessPath),
    Str(Box<str>),
    Num(u64),
    Bool(bool),
}

impl MapKeyFact {
    pub(in crate::infer) fn references_root(&self, root: &AccessRoot) -> bool {
        matches!(self, Self::Path(p) if &p.root == root)
    }
}

impl<'a> InferCtx<'a> {
    pub(in crate::infer) fn is_map_like_ty(&self, ty: TypeId) -> bool {
        match self.store.get(ty) {
            Ty::Map(_, _) => true,
            Ty::Object(o) => o
                .nominal
                .is_some_and(|nom| matches!(self.store.nominal_name(nom), "Map" | "ReadonlyMap")),
            Ty::Union(members) => members.iter().any(|&m| self.is_map_like_ty(m)),
            _ => false,
        }
    }

    pub(in crate::infer) fn map_key_fact_from_expr(&self, expr_id: ExprId) -> Option<MapKeyFact> {
        match &self.hir.exprs[expr_id.0 as usize] {
            Expr::Str(s) => Some(MapKeyFact::Str(s.clone())),
            Expr::Number(bits) => Some(MapKeyFact::Num(*bits)),
            Expr::Bool(b) => Some(MapKeyFact::Bool(*b)),
            _ => self.extract_access_path(expr_id).map(MapKeyFact::Path),
        }
    }

    pub(in crate::infer) fn record_map_has_fact(
        &self,
        recv_expr: ExprId,
        key_expr: ExprId,
        env: &mut FlowEnv,
    ) {
        let recv_ty = self.expr_types.get(recv_expr.0 as usize).copied();
        let is_map = recv_ty.is_some_and(|t| self.is_map_like_ty(t));
        if !is_map {
            return;
        }
        if let Some(recv_path) = self.extract_access_path(recv_expr)
            && let Some(key_fact) = self.map_key_fact_from_expr(key_expr)
        {
            env.record_map_has(recv_path, key_fact);
        }
    }

    pub(in crate::infer) fn has_map_has_fact(
        &self,
        recv_expr: ExprId,
        key_expr: ExprId,
        env: &FlowEnv,
    ) -> bool {
        if env.map_has_facts.is_empty() {
            return false;
        }
        if let Some(recv_path) = self.extract_access_path(recv_expr)
            && let Some(key_fact) = self.map_key_fact_from_expr(key_expr)
        {
            return env.map_has_facts.contains(&(recv_path, key_fact));
        }
        false
    }

    pub(in crate::infer) fn try_narrow_map_get_result(
        &mut self,
        recv_expr: ExprId,
        recv_ty: TypeId,
        prop: &str,
        key_expr: Option<ExprId>,
        ret_ty: TypeId,
        env: &FlowEnv,
    ) -> TypeId {
        if prop == "get"
            && self.is_map_like_ty(recv_ty)
            && let Some(k) = key_expr
            && self.has_map_has_fact(recv_expr, k, env)
        {
            let stripped = self.store.remove_undefined(ret_ty);
            if !matches!(self.store.get(stripped), Ty::Never) {
                return stripped;
            }
        }
        let _ = TypeStore::UNKNOWN;
        ret_ty
    }
}
