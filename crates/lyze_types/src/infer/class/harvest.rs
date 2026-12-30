use std::collections::BTreeMap;

use lyze_hir::{AssignTarget, Expr, ExprId, FunctionData, ObjectProp, Stmt, StmtId};

use crate::infer::{FlowEnv, InferCtx};
use crate::ty::{CallableTy, FnCallKind, FnSig, NominalId, PropTy, Ty, TypeId, TypeStore};

use super::{PropEntry, prop_visibility};

impl<'a> InferCtx<'a> {
    pub(super) fn resolve_superclass(
        &mut self,
        super_class: Option<ExprId>,
        env: &mut FlowEnv,
    ) -> (Option<NominalId>, Option<TypeId>) {
        let Some(sc_expr) = super_class else {
            return (None, None);
        };
        let sc_ty = self.infer_expr(sc_expr, env, None);
        if let Expr::Ident { ref_id } = self.hir.exprs[sc_expr.0 as usize]
            && let Some(b) = self.hir.references[ref_id.0 as usize].resolved
            && let Some(&inst) = self.class_instances.get(&b)
            && let Ty::Object(obj) = self.store.get(inst)
        {
            return (obj.nominal, Some(sc_ty));
        }
        match self.store.get(sc_ty).clone() {
            Ty::Callable(c) => {
                let nom = c
                    .ctor_sigs
                    .first()
                    .or_else(|| c.call_sigs.first())
                    .and_then(|sig| match self.store.get(sig.ret) {
                        Ty::Object(obj) => obj.nominal,
                        _ => None,
                    })
                    .or(c.nominal);
                (nom, Some(sc_ty))
            }
            Ty::Object(obj) => (obj.nominal, Some(sc_ty)),
            _ => (None, None),
        }
    }

    pub(super) fn build_ctor_ty(
        &mut self,
        static_props: &BTreeMap<Box<str>, PropEntry>,
        ctor_sig: FnSig,
    ) -> TypeId {
        let is_abstract_ctor = matches!(
            ctor_sig.call_kind,
            FnCallKind::ClassCtor { is_abstract: true }
        );
        let prototype_ty = match self.store.get(ctor_sig.ret) {
            Ty::Object(_) => Some(ctor_sig.ret),
            _ => None,
        };
        let nominal = match self.store.get(ctor_sig.ret) {
            Ty::Object(o) => o.nominal,
            _ => None,
        };
        let props_vec = static_props
            .iter()
            .map(|(name, entry)| PropTy {
                name: name.clone(),
                ty: entry.ty,
                optional: entry.optional,
                readonly: entry.readonly,
                visibility: entry.visibility,
            })
            .collect();
        self.store.callable(CallableTy {
            call_sigs: Vec::new(),
            ctor_sigs: vec![ctor_sig],
            is_abstract_ctor,
            static_props: props_vec,
            prototype_ty,
            nominal,
            open: !self.options.strict,
        })
    }

    pub(super) fn harvest_this_props_in_stmts(
        &self,
        stmts: &[StmtId],
        out: &mut BTreeMap<Box<str>, PropEntry>,
    ) {
        for &sid in stmts {
            self.harvest_this_props_in_stmt(sid, out);
        }
    }

    fn harvest_this_props_in_stmt(&self, sid: StmtId, out: &mut BTreeMap<Box<str>, PropEntry>) {
        match &self.hir.stmts[sid.0 as usize] {
            Stmt::Expr(eid) => self.harvest_this_props_in_expr(*eid, out),
            Stmt::Block(stmts) => self.harvest_this_props_in_stmts(stmts, out),
            Stmt::If {
                consequent,
                alternate,
                ..
            } => {
                self.harvest_this_props_in_stmt(*consequent, out);
                if let Some(alt) = alternate {
                    self.harvest_this_props_in_stmt(*alt, out);
                }
            }
            Stmt::While { body, .. }
            | Stmt::DoWhile { body, .. }
            | Stmt::For { body, .. }
            | Stmt::ForIn { body, .. }
            | Stmt::ForOf { body, .. } => self.harvest_this_props_in_stmt(*body, out),
            Stmt::Switch { cases, .. } => {
                for c in cases {
                    self.harvest_this_props_in_stmts(&c.stmts, out);
                }
            }
            Stmt::Try {
                block,
                catch_body,
                finally_body,
                ..
            } => {
                self.harvest_this_props_in_stmts(block, out);
                if let Some(cb) = catch_body {
                    self.harvest_this_props_in_stmts(cb, out);
                }
                if let Some(fb) = finally_body {
                    self.harvest_this_props_in_stmts(fb, out);
                }
            }
            _ => {}
        }
    }

    fn harvest_this_props_in_expr(&self, eid: ExprId, out: &mut BTreeMap<Box<str>, PropEntry>) {
        match &self.hir.exprs[eid.0 as usize] {
            Expr::Assign {
                target: AssignTarget::Member { object, prop },
                ..
            } if matches!(self.hir.exprs[object.0 as usize], Expr::This) => {
                let e_jsdoc = self.expr_jsdoc.get(&eid).copied();
                let entry = PropEntry {
                    ty: TypeStore::UNKNOWN,
                    optional: false,
                    readonly: e_jsdoc.is_some_and(|j| j.readonly),
                    visibility: prop_visibility(prop, e_jsdoc),
                };
                out.entry(prop.clone())
                    .and_modify(|existing| {
                        existing.readonly = existing.readonly || entry.readonly;
                        if entry.visibility > existing.visibility {
                            existing.visibility = entry.visibility;
                        }
                    })
                    .or_insert(entry);
            }
            Expr::Call { callee, args, .. } => {
                if let Expr::Member { object, prop, .. } = &self.hir.exprs[callee.0 as usize]
                    && let Expr::Ident { ref_id } = self.hir.exprs[object.0 as usize]
                    && self.hir.references[ref_id.0 as usize].name.as_ref() == "Object"
                    && let Some(&arg0) = args.first()
                    && matches!(self.hir.exprs[arg0.expr_id().0 as usize], Expr::This)
                {
                    if prop.as_ref() == "defineProperty"
                        && let Some(&arg1) = args.get(1)
                        && let Expr::Str(k) = &self.hir.exprs[arg1.expr_id().0 as usize]
                    {
                        out.entry(k.clone())
                            .or_insert_with(|| PropEntry::plain(TypeStore::UNKNOWN));
                    } else if prop.as_ref() == "defineProperties"
                        && let Some(&arg1) = args.get(1)
                        && let Expr::Object(props) = &self.hir.exprs[arg1.expr_id().0 as usize]
                    {
                        for p in props {
                            if let ObjectProp::Prop { key, .. } = p {
                                out.entry(key.clone())
                                    .or_insert_with(|| PropEntry::plain(TypeStore::UNKNOWN));
                            }
                        }
                    }
                }
            }
            _ => {}
        }
    }

    pub(super) fn collect_this_writes_in_stmts(
        &self,
        stmts: &[StmtId],
        out: &mut BTreeMap<Box<str>, Vec<TypeId>>,
    ) {
        for &sid in stmts {
            self.collect_this_writes_in_stmt(sid, out);
        }
    }

    fn collect_this_writes_in_stmt(&self, sid: StmtId, out: &mut BTreeMap<Box<str>, Vec<TypeId>>) {
        match &self.hir.stmts[sid.0 as usize] {
            Stmt::Expr(eid) => {
                if let Expr::Assign {
                    target: AssignTarget::Member { object, prop },
                    value,
                    ..
                } = &self.hir.exprs[eid.0 as usize]
                    && matches!(self.hir.exprs[object.0 as usize], Expr::This)
                {
                    let vt = self.expr_types[value.0 as usize];
                    if vt != TypeStore::UNKNOWN {
                        out.entry(prop.clone()).or_default().push(vt);
                    }
                }
            }
            Stmt::Block(stmts) => self.collect_this_writes_in_stmts(stmts, out),
            Stmt::If {
                consequent,
                alternate,
                ..
            } => {
                self.collect_this_writes_in_stmt(*consequent, out);
                if let Some(alt) = alternate {
                    self.collect_this_writes_in_stmt(*alt, out);
                }
            }
            Stmt::While { body, .. }
            | Stmt::DoWhile { body, .. }
            | Stmt::For { body, .. }
            | Stmt::ForIn { body, .. }
            | Stmt::ForOf { body, .. } => self.collect_this_writes_in_stmt(*body, out),
            Stmt::Switch { cases, .. } => {
                for c in cases {
                    self.collect_this_writes_in_stmts(&c.stmts, out);
                }
            }
            Stmt::Try {
                block,
                catch_body,
                finally_body,
                ..
            } => {
                self.collect_this_writes_in_stmts(block, out);
                if let Some(cb) = catch_body {
                    self.collect_this_writes_in_stmts(cb, out);
                }
                if let Some(fb) = finally_body {
                    self.collect_this_writes_in_stmts(fb, out);
                }
            }
            _ => {}
        }
    }

    pub(in crate::infer) fn harvest_fn_this_props(&self, func: &FunctionData) -> Vec<Box<str>> {
        let mut map = BTreeMap::new();
        self.harvest_this_props_in_stmts(&func.body, &mut map);
        map.into_keys().collect()
    }
}
