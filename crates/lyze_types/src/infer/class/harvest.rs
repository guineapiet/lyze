use std::collections::{BTreeMap, HashSet};

use lyze_hir::{
    AssignTarget, ClassData, ClassMethodKind, Expr, ExprId, FunctionData, ObjectProp, Stmt, StmtId,
};

use crate::infer::{FlowEnv, InferCtx};
use crate::ty::{
    ArityMode, CallableTy, FnCallKind, FnSig, NominalId, PropTy, PropVisibility, Ty, TypeId,
    TypeStore,
};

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
        let inst = if !self.options.strict {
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

    pub(super) fn inherit_parent_method_optionality(
        &mut self,
        parent_nom: Option<NominalId>,
        method_name: &str,
        fn_ty: TypeId,
    ) -> TypeId {
        let Some(p_nom) = parent_nom else {
            return fn_ty;
        };
        let Some(base_sig) = self.find_parent_method_sig(p_nom, method_name) else {
            return fn_ty;
        };
        let Ty::Callable(mut callable) = self.store.get(fn_ty).clone() else {
            return fn_ty;
        };
        let Some(sig) = callable.call_sigs.first_mut() else {
            return fn_ty;
        };
        let mut changed = false;
        let mut saw_optional = false;
        for (i, p) in sig.params.iter_mut().enumerate() {
            let base_opt = base_sig.params.get(i).is_some_and(|bp| bp.optional);
            if base_opt || saw_optional {
                if !p.optional {
                    p.optional = true;
                    changed = true;
                }
                saw_optional = true;
            } else if p.optional {
                saw_optional = true;
            }
        }
        if changed {
            self.store.callable(callable)
        } else {
            fn_ty
        }
    }

    fn find_parent_method_sig(&self, parent_nom: NominalId, method_name: &str) -> Option<FnSig> {
        let mut cur = Some(parent_nom);
        let mut steps = 0usize;
        while let Some(pid) = cur {
            if let Some(p_inst) = self.store.nominal_instance_ty(pid)
                && let Ty::Object(p_obj) = self.store.get(p_inst)
                && let Some(prop) = p_obj.properties.iter().find(|p| &*p.name == method_name)
                && let Ty::Callable(c) = self.store.get(prop.ty)
                && let Some(sig) = c.call_sigs.first()
            {
                return Some(sig.clone());
            }
            cur = self.store.nominal_parent(pid);
            steps += 1;
            if steps > 32 {
                break;
            }
        }
        None
    }

    pub(super) fn try_apply_object_define_props_on_this(
        &mut self,
        call_eid: ExprId,
        env: &mut FlowEnv,
        instance_props: &mut BTreeMap<Box<str>, PropEntry>,
    ) -> bool {
        let Expr::Call { callee, args, .. } = self.hir.exprs[call_eid.0 as usize].clone() else {
            return false;
        };
        let Expr::Member { object, prop, .. } = self.hir.exprs[callee.0 as usize].clone() else {
            return false;
        };
        let Expr::Ident { ref_id } = self.hir.exprs[object.0 as usize] else {
            return false;
        };
        if self.hir.references[ref_id.0 as usize].name.as_ref() != "Object" {
            return false;
        }
        let Some(&arg0) = args.first() else {
            return false;
        };
        if !matches!(self.hir.exprs[arg0.expr_id().0 as usize], Expr::This) {
            return false;
        }
        if prop.as_ref() == "defineProperty"
            && let Some(&arg1) = args.get(1)
            && let Some(&arg2) = args.get(2)
            && let Expr::Str(k) = self.hir.exprs[arg1.expr_id().0 as usize].clone()
        {
            self.apply_descriptor_on_prop(k, arg2.expr_id(), env, instance_props);
            return true;
        }
        if prop.as_ref() == "defineProperties"
            && let Some(&arg1) = args.get(1)
            && let Expr::Object(props) = self.hir.exprs[arg1.expr_id().0 as usize].clone()
        {
            for p in props {
                if let ObjectProp::Prop { key, value } = p {
                    self.apply_descriptor_on_prop(key, value, env, instance_props);
                }
            }
            return true;
        }
        false
    }

    fn apply_descriptor_on_prop(
        &mut self,
        key: Box<str>,
        desc_eid: ExprId,
        env: &mut FlowEnv,
        instance_props: &mut BTreeMap<Box<str>, PropEntry>,
    ) {
        let Expr::Object(desc_props) = self.hir.exprs[desc_eid.0 as usize].clone() else {
            return;
        };
        let mut val_ty: Option<TypeId> = None;
        let mut has_get = false;
        let mut has_set = false;
        let mut writable: Option<bool> = None;
        for dp in desc_props {
            let ObjectProp::Prop { key: dk, value: dv } = dp else {
                continue;
            };
            match dk.as_ref() {
                "value" => {
                    let vt = self.infer_expr(dv, env, None);
                    val_ty = Some(if vt == TypeStore::UNKNOWN {
                        self.placeholder_ty()
                    } else {
                        vt
                    });
                }
                "get" => {
                    has_get = true;
                    let gt = if let Expr::Function(f) = self.hir.exprs[dv.0 as usize].clone() {
                        let jsdoc = self.expr_jsdoc.get(&dv).copied();
                        let fn_ty = self.infer_method(&f, env, jsdoc);
                        self.record_expr(dv, fn_ty)
                    } else {
                        self.infer_expr(dv, env, None)
                    };
                    if let Ty::Callable(c) = self.store.get(gt)
                        && let Some(sig) = c.call_sigs.first()
                    {
                        val_ty = Some(sig.ret);
                    }
                }
                "set" => {
                    has_set = true;
                    if let Expr::Function(f) = self.hir.exprs[dv.0 as usize].clone() {
                        let jsdoc = self.expr_jsdoc.get(&dv).copied();
                        let fn_ty = self.infer_method(&f, env, jsdoc);
                        self.record_expr(dv, fn_ty);
                    } else {
                        let _ = self.infer_expr(dv, env, None);
                    }
                }
                "writable" => {
                    if let Expr::Bool(b) = self.hir.exprs[dv.0 as usize] {
                        writable = Some(b);
                    }
                }
                _ => {}
            }
        }
        let readonly = if has_get {
            !has_set
        } else {
            writable == Some(false)
        };
        let ty = val_ty.unwrap_or_else(|| self.placeholder_ty());
        instance_props.insert(
            key,
            PropEntry {
                ty,
                optional: false,
                readonly,
                visibility: PropVisibility::Public,
            },
        );
    }

    pub(in crate::infer) fn harvest_fn_this_props(&self, func: &FunctionData) -> Vec<Box<str>> {
        let mut map = BTreeMap::new();
        self.harvest_this_props_in_stmts(&func.body, &mut map);
        map.into_keys().collect()
    }

    pub(in crate::infer) fn ensure_fn_prototype_nominal(
        &mut self,
        fn_b: lyze_hir::BindingId,
        env: &mut FlowEnv,
    ) -> NominalId {
        let cur = env.get_binding(fn_b);
        if let Ty::Callable(c) = self.store.get(cur).clone() {
            if let Some(proto) = c.prototype_ty
                && let Ty::Object(o) = self.store.get(proto)
                && let Some(nom) = o.nominal
            {
                return nom;
            }
            let name = self.hir.bindings[fn_b.0 as usize].name.clone();
            let nom = self.alloc_module_nominal(name, None);
            let inst = self.store.open_object(Vec::new(), None, Some(nom));
            self.store.set_nominal_instance_ty(nom, inst);
            let mut updated = c;
            updated.prototype_ty = Some(inst);
            if updated.nominal.is_none() {
                updated.nominal = Some(nom);
            }
            let new_ty = self.store.callable(updated);
            self.define_binding_both(env, fn_b, new_ty);
            return nom;
        }
        let name = self.hir.bindings[fn_b.0 as usize].name.clone();
        let nom = self.alloc_module_nominal(name, None);
        let inst = self.store.open_object(Vec::new(), None, Some(nom));
        self.store.set_nominal_instance_ty(nom, inst);
        nom
    }

    pub(in crate::infer) fn set_fn_prototype_ty(
        &mut self,
        fn_b: lyze_hir::BindingId,
        inst_ty: TypeId,
        env: &mut FlowEnv,
    ) {
        let cur = env.get_binding(fn_b);
        if let Ty::Callable(mut c) = self.store.get(cur).clone() {
            c.prototype_ty = Some(inst_ty);
            let new_ty = self.store.callable(c);
            self.define_binding_both(env, fn_b, new_ty);
        }
    }

    pub(in crate::infer) fn mark_object_readonly(&mut self, ty: TypeId) -> TypeId {
        if let Ty::Object(mut obj) = self.store.get(ty).clone() {
            for p in &mut obj.properties {
                p.readonly = true;
            }
            self.store.intern(Ty::Object(obj))
        } else {
            ty
        }
    }
}
