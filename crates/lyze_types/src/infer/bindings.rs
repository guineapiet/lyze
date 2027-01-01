use lyze_hir::{BindingId, Expr, ExprId, Stmt};

use crate::ty::{Ty, TypeId, TypeStore};

use super::{FlowEnv, InferCtx, MAX_LIFECYCLE_LITERALS};

impl<'a> InferCtx<'a> {
    pub(super) fn record_callable_binding_summary(&mut self, b: BindingId, ty: TypeId) {
        if let Ty::Callable(c) = self.store.get(ty)
            && c.call_sigs.len() == 1
            && c.call_sigs[0].summary.is_some()
        {
            self.fn_summaries.insert(b, c.call_sigs[0].summary.clone());
        }
    }

    pub(super) fn define_binding_both(&mut self, env: &mut FlowEnv, id: BindingId, ty: TypeId) {
        env.set_binding(id, ty);
        self.record_write(id, ty, false);
        let idx = id.0 as usize;
        if let Some(slot) = self.base_binding_types.get_mut(idx) {
            *slot = ty;
        }
        if let Some(slot) = self.init_binding_types.get_mut(idx) {
            *slot = ty;
        }
        self.record_lexical_type_for_binding(id, ty);
    }

    pub(super) fn record_lexical_type_for_binding(&mut self, id: BindingId, ty: TypeId) {
        let Some(info) = self.hir.bindings.get(id.0 as usize) else {
            return;
        };
        let inst = if let Some(&ci) = self.class_instances.get(&id) {
            Some(ci)
        } else if let Ty::Callable(c) = self.store.get(ty) {
            if let Some(proto) = c.prototype_ty {
                Some(proto)
            } else {
                c.ctor_sigs.first().and_then(|sig| {
                    matches!(self.store.get(sig.ret), Ty::Object(o) if o.nominal.is_some())
                        .then_some(sig.ret)
                })
            }
        } else {
            None
        };
        if let Some(inst_ty) = inst {
            self.lexical_types.insert(info.name.clone(), inst_ty);
        }
    }

    pub(super) fn assign_binding_both(&mut self, env: &mut FlowEnv, id: BindingId, ty: TypeId) {
        env.set_binding(id, ty);
        self.record_write(id, ty, self.in_for_let_update);
        if matches!(self.store.get(ty), Ty::Null | Ty::Undefined) {
            self.explicit_nullish_writes.insert(id);
        }
        let idx = id.0 as usize;
        if let Some(slot) = self.base_binding_types.get_mut(idx) {
            if *slot == TypeStore::UNKNOWN {
                *slot = ty;
            } else if *slot != ty {
                let joined = self.store.union([*slot, ty]);
                *slot = self.store.coalesce_literals(joined, MAX_LIFECYCLE_LITERALS);
            }
        }
    }

    pub(super) fn predeclare_hoisted(&mut self, env: &mut FlowEnv) {
        for &stmt_id in &self.hir.root_stmts {
            self.predeclare_stmt(stmt_id, env);
        }
    }

    fn predeclare_stmt(&mut self, stmt_id: lyze_hir::StmtId, env: &mut FlowEnv) {
        match &self.hir.stmts[stmt_id.0 as usize] {
            Stmt::FunctionDecl(func) => {
                if let Some(b) = func.name {
                    let jsdoc = self.jsdoc_map.get(&b).copied();
                    let sig = self.make_placeholder_fn_sig(func, jsdoc);
                    let ty = self.store.function(sig);
                    self.define_binding_both(env, b, ty);
                }
            }
            Stmt::ClassDecl(class) => {
                self.predeclare_class_skeleton(class, env);
            }
            Stmt::ExportNamed { decl: Some(d), .. } | Stmt::ExportDefault { decl: Some(d), .. } => {
                self.predeclare_stmt(*d, env);
            }
            _ => {}
        }
    }

    pub(super) fn lookup_expr_rejects(&self, expr_id: ExprId) -> Vec<TypeId> {
        if let Some(rejs) = self.expr_rejects.get(&expr_id)
            && !rejs.is_empty()
        {
            return rejs.clone();
        }
        if let Expr::Ident { ref_id } = self.hir.exprs[expr_id.0 as usize]
            && let Some(b) = self.hir.references[ref_id.0 as usize].resolved
            && let Some(rejs) = self.binding_rejects.get(&b)
        {
            return rejs.clone();
        }
        Vec::new()
    }

    pub(super) fn type_display_names(&self, tys: &[TypeId]) -> Vec<String> {
        let mut names: Vec<String> = tys
            .iter()
            .map(|&t| {
                if let Ty::Object(obj) = self.store.get(t)
                    && let Some(nom) = obj.nominal
                {
                    return self.store.nominal_name(nom).to_string();
                }
                self.store.display(t)
            })
            .collect();
        names.sort();
        names.dedup();
        names
    }

    pub(super) fn dedup_types_by_name(&self, mut tys: Vec<TypeId>) -> Vec<TypeId> {
        tys.sort_by_key(|&t| {
            if let Ty::Object(obj) = self.store.get(t)
                && let Some(nom) = obj.nominal
            {
                return self.store.nominal_name(nom).to_string();
            }
            self.store.display(t)
        });
        tys.dedup();
        tys
    }
}
