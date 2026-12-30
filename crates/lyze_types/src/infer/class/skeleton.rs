use std::collections::{BTreeMap, HashSet};

use lyze_hir::{ClassData, ClassMethodKind, FunctionData};

use crate::infer::{FlowEnv, InferCtx};
use crate::ty::{ArityMode, CallableTy, FnCallKind, FnSig, PropTy, TypeStore};

use super::{PropEntry, prop_visibility};

impl<'a> InferCtx<'a> {
    pub(in crate::infer) fn predeclare_class_skeleton(
        &mut self,
        class: &ClassData,
        env: &mut FlowEnv,
    ) {
        let Some(b) = class.name else {
            return;
        };
        let name = self.hir.bindings[b.0 as usize].name.clone();
        let is_abstract = self.jsdoc_map.get(&b).is_some_and(|j| j.is_abstract);
        let (parent_nom, _) = self.resolve_superclass(class.super_class, env);
        let nom = self.alloc_module_nominal(name, parent_nom);

        let mut props: BTreeMap<Box<str>, PropEntry> = BTreeMap::new();
        let setter_names: HashSet<Box<str>> = class
            .methods
            .iter()
            .filter(|m| !m.is_static && m.kind == ClassMethodKind::Set)
            .map(|m| m.name.clone())
            .collect();

        for field in class.fields.iter().filter(|f| !f.is_static) {
            let f_jsdoc = field.jsdoc.as_ref();
            let ty = f_jsdoc
                .and_then(|j| j.type_ann.as_ref())
                .map(|expr| self.eval_type(expr))
                .unwrap_or_else(|| self.placeholder_ty());
            props.insert(
                field.name.clone(),
                PropEntry {
                    ty,
                    optional: false,
                    readonly: f_jsdoc.is_some_and(|j| j.readonly),
                    visibility: prop_visibility(&field.name, f_jsdoc),
                },
            );
        }

        for method in class.methods.iter().filter(|m| !m.is_static) {
            if method.kind == ClassMethodKind::Set {
                continue;
            }
            let m_jsdoc = method.jsdoc.as_ref();
            let mut stub_sig = self.make_placeholder_fn_sig(&method.func, m_jsdoc);
            if !self.options.strict
                && m_jsdoc.is_none_or(|j| j.params.is_empty())
                && stub_sig.rest_param.is_none()
            {
                for p in &mut stub_sig.params {
                    p.optional = true;
                }
                if stub_sig.params.is_empty() {
                    stub_sig.rest_param = Some(TypeStore::DYNAMIC_UNRESOLVED);
                }
            }
            let stub_ty = match method.kind {
                ClassMethodKind::Get => stub_sig.ret,
                ClassMethodKind::Set => continue,
                ClassMethodKind::Method => self.store.function(stub_sig),
            };
            let is_readonly = m_jsdoc.is_some_and(|j| j.readonly)
                || (method.kind == ClassMethodKind::Get && !setter_names.contains(&method.name));
            props.insert(
                method.name.clone(),
                PropEntry {
                    ty: stub_ty,
                    optional: false,
                    readonly: is_readonly,
                    visibility: prop_visibility(&method.name, m_jsdoc),
                },
            );
        }

        if let Some(ctor) = &class.constructor {
            self.harvest_this_props_in_stmts(&ctor.body, &mut props);
        }
        for method in class.methods.iter().filter(|m| !m.is_static) {
            self.harvest_this_props_in_stmts(&method.func.body, &mut props);
        }

        let prop_vec: Vec<PropTy> = props
            .into_iter()
            .map(|(k, v)| PropTy {
                name: k,
                ty: v.ty,
                optional: v.optional,
                readonly: v.readonly,
                visibility: v.visibility,
            })
            .collect();
        let inst_base = self.store.object_full(prop_vec, None, Some(nom));
        let inst = if !self.options.strict || self.class_has_dynamic_this_writes(class) {
            self.store.set_object_open(inst_base, true)
        } else {
            inst_base
        };
        self.store.set_nominal_instance_ty(nom, inst);
        self.class_instances.insert(b, inst);
        let mut ctor_sig = FnSig::simple(vec![], None, inst);
        ctor_sig.arity = ArityMode::PlainJs;
        ctor_sig.call_kind = FnCallKind::ClassCtor { is_abstract };
        let ctor = self.store.callable(CallableTy {
            call_sigs: Vec::new(),
            ctor_sigs: vec![ctor_sig],
            is_abstract_ctor: is_abstract,
            static_props: Vec::new(),
            prototype_ty: Some(inst),
            nominal: Some(nom),
            open: !self.options.strict,
        });
        self.class_ctors.insert(b, ctor);
        self.define_binding_both(env, b, ctor);
    }

    pub(in crate::infer) fn harvest_fn_this_props(&mut self, func: &FunctionData) -> Vec<Box<str>> {
        let mut map = BTreeMap::new();
        self.harvest_this_props_in_stmts(&func.body, &mut map);
        map.into_keys().collect()
    }

    pub(super) fn class_has_dynamic_this_writes(&self, class: &ClassData) -> bool {
        if let Some(ctor) = &class.constructor
            && self.stmts_have_dynamic_this_write(&ctor.body)
        {
            return true;
        }
        for method in class.methods.iter().filter(|m| !m.is_static) {
            if self.stmts_have_dynamic_this_write(&method.func.body) {
                return true;
            }
        }
        false
    }

    fn stmts_have_dynamic_this_write(&self, stmts: &[lyze_hir::StmtId]) -> bool {
        let mut seen = HashSet::new();
        let mut stack: Vec<lyze_hir::StmtId> = stmts.to_vec();
        while let Some(sid) = stack.pop() {
            if !seen.insert(sid) {
                continue;
            }
            match &self.hir.stmts[sid.0 as usize] {
                lyze_hir::Stmt::Expr(eid) | lyze_hir::Stmt::Throw(eid) => {
                    if self.expr_has_dynamic_this_write(*eid) {
                        return true;
                    }
                }
                lyze_hir::Stmt::Return(Some(eid)) => {
                    if self.expr_has_dynamic_this_write(*eid) {
                        return true;
                    }
                }
                lyze_hir::Stmt::VarDecl { declarators, .. } => {
                    for d in declarators {
                        if let Some(e) = d.init
                            && self.expr_has_dynamic_this_write(e)
                        {
                            return true;
                        }
                    }
                }
                lyze_hir::Stmt::Block(inner) => stack.extend(inner.iter().copied()),
                lyze_hir::Stmt::If {
                    test,
                    consequent,
                    alternate,
                } => {
                    if self.expr_has_dynamic_this_write(*test) {
                        return true;
                    }
                    stack.push(*consequent);
                    if let Some(a) = alternate {
                        stack.push(*a);
                    }
                }
                lyze_hir::Stmt::While { test, body } | lyze_hir::Stmt::DoWhile { body, test } => {
                    if self.expr_has_dynamic_this_write(*test) {
                        return true;
                    }
                    stack.push(*body);
                }
                lyze_hir::Stmt::For {
                    init,
                    test,
                    update,
                    body,
                } => {
                    if let Some(i) = init {
                        stack.push(*i);
                    }
                    if let Some(t) = test
                        && self.expr_has_dynamic_this_write(*t)
                    {
                        return true;
                    }
                    if let Some(u) = update
                        && self.expr_has_dynamic_this_write(*u)
                    {
                        return true;
                    }
                    stack.push(*body);
                }
                lyze_hir::Stmt::ForOf { right, body, .. }
                | lyze_hir::Stmt::ForIn { right, body, .. } => {
                    if self.expr_has_dynamic_this_write(*right) {
                        return true;
                    }
                    stack.push(*body);
                }
                lyze_hir::Stmt::Switch {
                    discriminant,
                    cases,
                } => {
                    if self.expr_has_dynamic_this_write(*discriminant) {
                        return true;
                    }
                    for c in cases {
                        stack.extend(c.stmts.iter().copied());
                    }
                }
                lyze_hir::Stmt::Try {
                    block,
                    catch_body,
                    finally_body,
                    ..
                } => {
                    stack.extend(block.iter().copied());
                    if let Some(cb) = catch_body {
                        stack.extend(cb.iter().copied());
                    }
                    if let Some(fb) = finally_body {
                        stack.extend(fb.iter().copied());
                    }
                }
                lyze_hir::Stmt::Labeled { body, .. } => stack.push(*body),
                _ => {}
            }
        }
        false
    }

    fn expr_has_dynamic_this_write(&self, eid: lyze_hir::ExprId) -> bool {
        let mut seen = HashSet::new();
        let mut stack = vec![eid];
        while let Some(cur) = stack.pop() {
            if !seen.insert(cur) {
                continue;
            }
            match &self.hir.exprs[cur.0 as usize] {
                lyze_hir::Expr::Assign { target, value, .. } => {
                    if let lyze_hir::AssignTarget::Index { object, .. } = target
                        && matches!(self.hir.exprs[object.0 as usize], lyze_hir::Expr::This)
                    {
                        return true;
                    }
                    stack.push(*value);
                }
                lyze_hir::Expr::Call { callee, args, .. } => {
                    if let lyze_hir::Expr::Member { object, prop, .. } =
                        &self.hir.exprs[callee.0 as usize]
                        && prop.as_ref() == "assign"
                        && let lyze_hir::Expr::Ident { ref_id } = self.hir.exprs[object.0 as usize]
                        && self.hir.references[ref_id.0 as usize].resolved.is_none()
                        && self.hir.references[ref_id.0 as usize].name.as_ref() == "Object"
                        && args.first().is_some_and(|a| {
                            matches!(self.hir.exprs[a.expr_id().0 as usize], lyze_hir::Expr::This)
                        })
                    {
                        return true;
                    }
                    stack.push(*callee);
                    for a in args {
                        stack.push(a.expr_id());
                    }
                }
                lyze_hir::Expr::Binary { left, right, .. }
                | lyze_hir::Expr::Logical { left, right, .. } => {
                    stack.push(*left);
                    stack.push(*right);
                }
                lyze_hir::Expr::Conditional {
                    test,
                    consequent,
                    alternate,
                } => {
                    stack.push(*test);
                    stack.push(*consequent);
                    stack.push(*alternate);
                }
                lyze_hir::Expr::Sequence(es) => stack.extend(es.iter().copied()),
                lyze_hir::Expr::Function(f) if self.stmts_have_dynamic_this_write(&f.body) => {
                    return true;
                }
                _ => {}
            }
        }
        false
    }
}
