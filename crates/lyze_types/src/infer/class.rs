use std::collections::{BTreeMap, HashSet};

use lyze_hir::{
    AssignTarget, ClassData, ClassMethodKind, Expr, ExprId, FunctionData, JsDocInfo, ObjectProp,
    Stmt, StmtId,
};

use crate::ty::{ArityMode, FnCallKind, FnSig, NominalId, ParamTy, PropTy, PropVisibility, Ty, TypeId, TypeStore};

use super::{FlowEnv, InferCtx};

#[derive(Clone, Debug)]
struct PropEntry {
    ty: TypeId,
    optional: bool,
    readonly: bool,
    visibility: PropVisibility,
}

impl PropEntry {
    fn plain(ty: TypeId) -> Self {
        Self {
            ty,
            optional: false,
            readonly: false,
            visibility: PropVisibility::Public,
        }
    }

    fn merge_from(&mut self, other: PropEntry, store: &mut TypeStore) {
        self.ty = if self.ty == other.ty {
            self.ty
        } else if matches!(self.ty, TypeStore::UNKNOWN) {
            other.ty
        } else if matches!(other.ty, TypeStore::UNKNOWN) {
            self.ty
        } else {
            store.union([self.ty, other.ty])
        };
        self.optional = self.optional && other.optional;
        self.readonly = self.readonly || other.readonly;
        if other.visibility > self.visibility {
            self.visibility = other.visibility;
        }
    }
}

fn prop_visibility(name: &str, jsdoc: Option<&JsDocInfo>) -> PropVisibility {
    if name.starts_with('#') {
        PropVisibility::HardPrivate
    } else if jsdoc.is_some_and(|j| j.is_private) {
        PropVisibility::JsDocPrivate
    } else {
        PropVisibility::Public
    }
}

fn build_object_from_entries(
    store: &mut TypeStore,
    entries: &BTreeMap<Box<str>, PropEntry>,
    nominal: Option<NominalId>,
    open: bool,
) -> TypeId {
    let props: Vec<PropTy> = entries
        .iter()
        .map(|(k, v)| PropTy {
            name: k.clone(),
            ty: v.ty,
            optional: v.optional,
            readonly: v.readonly,
            visibility: v.visibility,
        })
        .collect();
    let id = store.object_full(props, None, nominal);
    if open {
        store.set_object_open(id, true)
    } else {
        id
    }
}

impl<'a> InferCtx<'a> {
    pub(super) fn infer_class(&mut self, class: &ClassData, env: &mut FlowEnv) -> TypeId {
        let name = class
            .name
            .map(|b| self.hir.bindings[b.0 as usize].name.clone())
            .unwrap_or_else(|| "AnonymousClass".into());
        let is_abstract = class
            .name
            .and_then(|b| self.jsdoc_map.get(&b))
            .is_some_and(|j| j.is_abstract);

        let (parent_nom, super_ctor_ty) = self.resolve_superclass(class.super_class, env);

        let nom = if let Some(b) = class.name
            && let Some(&inst) = self.class_instances.get(&b)
            && let Ty::Object(obj) = self.store.get(inst)
            && let Some(existing) = obj.nominal
        {
            if parent_nom.is_some() {
                self.store.set_nominal_parent(existing, parent_nom);
            }
            existing
        } else {
            self.store.new_nominal(name, parent_nom)
        };

        let mut instance_props: BTreeMap<Box<str>, PropEntry> = BTreeMap::new();
        let mut static_props: BTreeMap<Box<str>, PropEntry> = BTreeMap::new();

        if let Some(p_nom) = parent_nom {
            let mut chain = Vec::new();
            let mut cur = Some(p_nom);
            let mut steps = 0usize;
            while let Some(pid) = cur {
                chain.push(pid);
                cur = self.store.nominal_parent(pid);
                steps += 1;
                if steps > 32 {
                    break;
                }
            }
            for pid in chain.into_iter().rev() {
                if let Some(p_inst) = self.store.nominal_instance_ty(pid)
                    && let Ty::Object(p_obj) = self.store.get(p_inst)
                {
                    for p in &p_obj.properties {
                        instance_props.insert(
                            p.name.clone(),
                            PropEntry {
                                ty: p.ty,
                                optional: p.optional,
                                readonly: p.readonly,
                                visibility: p.visibility,
                            },
                        );
                    }
                }
            }
        }

        let mut literal_init_fields: BTreeMap<Box<str>, TypeId> = BTreeMap::new();
        let mut annotated_fields: HashSet<Box<str>> = HashSet::new();
        let mut placeholder_null_fields: HashSet<Box<str>> = HashSet::new();
        for field in &class.fields {
            let f_jsdoc = field.jsdoc.as_ref();
            let ann_ty = f_jsdoc
                .and_then(|j| j.type_ann.as_ref())
                .map(|expr| self.eval_type(expr));
            if ann_ty.is_some() && !field.is_static {
                annotated_fields.insert(field.name.clone());
            }
            let field_ty = if let Some(init) = field.init {
                let raw = self.infer_expr(init, env, ann_ty);
                if !field.is_static && field.name.starts_with('#') {
                    literal_init_fields.insert(field.name.clone(), raw);
                }
                if !field.is_static
                    && ann_ty.is_none()
                    && matches!(self.store.get(raw), Ty::Null | Ty::Undefined)
                {
                    placeholder_null_fields.insert(field.name.clone());
                }
                if let Some(a) = ann_ty {
                    a
                } else if matches!(self.store.get(raw), Ty::Array(e) if *e == TypeStore::NEVER) {
                    self.store.array(TypeStore::DYNAMIC_UNRESOLVED)
                } else {
                    self.store.widen_union_literals(raw)
                }
            } else {
                if !field.is_static && ann_ty.is_none() {
                    placeholder_null_fields.insert(field.name.clone());
                }
                ann_ty.unwrap_or(TypeStore::UNDEFINED)
            };
            let entry = PropEntry {
                ty: field_ty,
                optional: false,
                readonly: f_jsdoc.is_some_and(|j| j.readonly),
                visibility: prop_visibility(&field.name, f_jsdoc),
            };
            if field.is_static {
                static_props.insert(field.name.clone(), entry);
            } else {
                instance_props.insert(field.name.clone(), entry);
            }
        }
        if let Some(b) = class.name
            && !literal_init_fields.is_empty()
        {
            self.class_init_fields.insert(b, literal_init_fields);
        }

        for method in class.methods.iter().filter(|m| !m.is_static) {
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
                ClassMethodKind::Method => self.store.intern(Ty::Function(stub_sig)),
            };
            instance_props.insert(
                method.name.clone(),
                PropEntry {
                    ty: stub_ty,
                    optional: false,
                    readonly: m_jsdoc.is_some_and(|j| j.readonly)
                        || method.kind == ClassMethodKind::Get,
                    visibility: prop_visibility(&method.name, m_jsdoc),
                },
            );
        }

        if let Some(ctor) = &class.constructor {
            self.harvest_this_props_in_stmts(&ctor.body, &mut instance_props);
        }
        for method in class.methods.iter().filter(|m| !m.is_static) {
            self.harvest_this_props_in_stmts(&method.func.body, &mut instance_props);
        }

        let phase1_inst =
            build_object_from_entries(&mut self.store, &instance_props, Some(nom), true);
        self.store.set_nominal_instance_ty(nom, phase1_inst);
        if let Some(b) = class.name {
            self.class_instances.insert(b, phase1_inst);
        }

        let mut ctor_params = Vec::new();
        let mut ctor_rest = None;
        if let Some(ctor) = &class.constructor {
            let mut ctor_env = self.closure_env(env);
            ctor_env.super_initialized = if class.super_class.is_some() {
                Some(false)
            } else {
                None
            };
            for p in &ctor.params {
                let pt = self.unannotated_param_ty();
                if let Some(b) = p.binding {
                    let bt = if p.is_rest { self.store.array(pt) } else { pt };
                    self.define_binding_both(&mut ctor_env, b, bt);
                }
                if p.is_rest {
                    ctor_rest = Some(pt);
                } else {
                    let pname = p
                        .binding
                        .map(|b| self.hir.bindings[b.0 as usize].name.clone())
                        .unwrap_or_else(|| "_".into());
                    ctor_params.push(ParamTy {
                        name: pname,
                        ty: pt,
                        optional: p.default.is_some(),
                    });
                }
            }

            self.this_stack.push(phase1_inst);
            self.current_class_nominal.push(nom);
            self.super_parent_stack.push(parent_nom);
            self.super_ctor_stack.push(super_ctor_ty);

            for &sid in &ctor.body {
                if let Stmt::Expr(eid) = self.hir.stmts[sid.0 as usize]
                    && let Expr::Assign {
                        target: AssignTarget::Member { object, prop },
                        value,
                        ..
                    } = self.hir.exprs[eid.0 as usize].clone()
                    && matches!(self.hir.exprs[object.0 as usize], Expr::This)
                {
                    if ctor_env.super_initialized == Some(false) {
                        self.emit(
                            super::TypeDiagCode::SuperBeforeThis,
                            object,
                            "Must call `super()` in derived constructor before accessing `this`"
                                .to_string(),
                            Some("Call `super(...)` before referencing `this`".to_string()),
                        );
                    }
                    let e_jsdoc = self.expr_jsdoc.get(&eid).copied();
                    let ann_ty = e_jsdoc
                        .and_then(|j| j.type_ann.as_ref())
                        .map(|expr| self.eval_type(expr));
                    if ann_ty.is_some() {
                        annotated_fields.insert(prop.clone());
                        placeholder_null_fields.remove(&prop);
                    }
                    let val_ty = self.infer_expr(value, &mut ctor_env, ann_ty);
                    if ann_ty.is_none()
                        && !annotated_fields.contains(&prop)
                        && matches!(self.store.get(val_ty), Ty::Null | Ty::Undefined)
                    {
                        placeholder_null_fields.insert(prop.clone());
                    }
                    let widened = if let Some(a) = ann_ty {
                        a
                    } else if matches!(self.store.get(val_ty), Ty::Array(e) if *e == TypeStore::NEVER)
                    {
                        self.store.array(TypeStore::DYNAMIC_UNRESOLVED)
                    } else {
                        self.store.widen_union_literals(val_ty)
                    };
                    let new_entry = PropEntry {
                        ty: widened,
                        optional: false,
                        readonly: e_jsdoc.is_some_and(|j| j.readonly),
                        visibility: prop_visibility(&prop, e_jsdoc),
                    };
                    instance_props
                        .entry(prop)
                        .and_modify(|existing| {
                            existing.merge_from(new_entry.clone(), &mut self.store);
                        })
                        .or_insert(new_entry);
                    let updated_inst = build_object_from_entries(
                        &mut self.store,
                        &instance_props,
                        Some(nom),
                        true,
                    );
                    if let Some(slot) = self.this_stack.last_mut() {
                        *slot = updated_inst;
                    }
                    self.store.set_nominal_instance_ty(nom, updated_inst);
                    continue;
                }
                self.infer_stmt(sid, &mut ctor_env);
            }

            self.super_ctor_stack.pop();
            self.super_parent_stack.pop();
            self.current_class_nominal.pop();
            self.this_stack.pop();
        }

        let current_inst =
            build_object_from_entries(&mut self.store, &instance_props, Some(nom), true);
        self.store.set_nominal_instance_ty(nom, current_inst);

        let mut method_env = env.clone();
        if let Some(b) = class.name {
            self.class_instances.insert(b, current_inst);
            let mut prelim_ctor_sig =
                FnSig::simple(ctor_params.clone(), ctor_rest, current_inst);
            prelim_ctor_sig.arity = ArityMode::PlainJs;
            prelim_ctor_sig.call_kind = FnCallKind::ClassCtor { is_abstract };
            let prelim_ctor_ty = self.build_ctor_ty(&static_props, prelim_ctor_sig);
            self.class_ctors.insert(b, prelim_ctor_ty);
            method_env.set_binding(b, prelim_ctor_ty);
        }

        for method in class.methods.iter().filter(|m| !m.is_static) {
            let m_jsdoc = method.jsdoc.as_ref();
            self.this_stack.push(current_inst);
            self.current_class_nominal.push(nom);
            self.super_parent_stack.push(parent_nom);
            let m_fn_ty = self.infer_method(&method.func, &method_env, m_jsdoc);
            self.super_parent_stack.pop();
            self.current_class_nominal.pop();
            self.this_stack.pop();
            let prop_ty = match method.kind {
                ClassMethodKind::Get => match self.store.get(m_fn_ty) {
                    Ty::Function(sig) => sig.ret,
                    _ => TypeStore::UNKNOWN,
                },
                ClassMethodKind::Set => {
                    continue;
                }
                ClassMethodKind::Method => m_fn_ty,
            };
            instance_props.insert(
                method.name.clone(),
                PropEntry {
                    ty: prop_ty,
                    optional: false,
                    readonly: m_jsdoc.is_some_and(|j| j.readonly)
                        || method.kind == ClassMethodKind::Get,
                    visibility: prop_visibility(&method.name, m_jsdoc),
                },
            );
        }

        if !placeholder_null_fields.is_empty() {
            let mut method_writes: BTreeMap<Box<str>, Vec<TypeId>> = BTreeMap::new();
            for method in class.methods.iter().filter(|m| !m.is_static) {
                self.collect_this_writes_in_stmts(&method.func.body, &mut method_writes);
            }
            for prop_name in &placeholder_null_fields {
                if annotated_fields.contains(prop_name) {
                    continue;
                }
                let Some(written_tys) = method_writes.get(prop_name) else {
                    continue;
                };
                let non_null_tys: Vec<TypeId> = written_tys
                    .iter()
                    .copied()
                    .filter(|&t| t != TypeStore::UNKNOWN && !self.store.is_nullable(t))
                    .collect();
                if non_null_tys.is_empty() {
                    continue;
                }
                let merged_non_null = self.store.union(non_null_tys);
                if let Some(entry) = instance_props.get_mut(prop_name) {
                    if self.options.strict {
                        entry.ty = self.store.union([entry.ty, merged_non_null]);
                    } else if matches!(self.store.get(entry.ty), Ty::Null | Ty::Undefined) {
                        entry.ty = merged_non_null;
                    } else {
                        let stripped = self.store.remove_nullish(entry.ty);
                        entry.ty = self.store.union([stripped, merged_non_null]);
                    }
                }
            }
        }

        let final_inst_base =
            build_object_from_entries(&mut self.store, &instance_props, Some(nom), true);
        let final_inst = if let Some(b) = class.name
            && let Some(init_map) = self.class_init_fields.get(&b)
            && !init_map.is_empty()
        {
            let init_vec = init_map.iter().map(|(k, &v)| (k.clone(), v)).collect();
            self.store.set_object_init_fields(final_inst_base, init_vec)
        } else {
            final_inst_base
        };
        self.store.set_nominal_instance_ty(nom, final_inst);

        if let Some(b) = class.name {
            self.class_instances.insert(b, final_inst);
            let mut updated_ctor_sig = FnSig::simple(ctor_params.clone(), ctor_rest, final_inst);
            updated_ctor_sig.arity = ArityMode::PlainJs;
            updated_ctor_sig.call_kind = FnCallKind::ClassCtor { is_abstract };
            let updated_ctor_ty = self.build_ctor_ty(&static_props, updated_ctor_sig);
            self.class_ctors.insert(b, updated_ctor_ty);
            method_env.set_binding(b, updated_ctor_ty);
        }

        for method in class.methods.iter().filter(|m| m.is_static) {
            let m_jsdoc = method.jsdoc.as_ref();
            self.current_class_nominal.push(nom);
            let m_fn_ty = self.infer_method(&method.func, &method_env, m_jsdoc);
            self.current_class_nominal.pop();
            let prop_ty = match method.kind {
                ClassMethodKind::Get => match self.store.get(m_fn_ty) {
                    Ty::Function(sig) => sig.ret,
                    _ => TypeStore::UNKNOWN,
                },
                ClassMethodKind::Set => {
                    continue;
                }
                ClassMethodKind::Method => m_fn_ty,
            };
            static_props.insert(
                method.name.clone(),
                PropEntry {
                    ty: prop_ty,
                    optional: false,
                    readonly: m_jsdoc.is_some_and(|j| j.readonly)
                        || method.kind == ClassMethodKind::Get,
                    visibility: prop_visibility(&method.name, m_jsdoc),
                },
            );
        }

        let mut ctor_sig = FnSig::simple(ctor_params, ctor_rest, final_inst);
        ctor_sig.arity = ArityMode::PlainJs;
        ctor_sig.call_kind = FnCallKind::ClassCtor { is_abstract };
        let ctor_ty = self.build_ctor_ty(&static_props, ctor_sig);

        if let Some(b) = class.name {
            self.class_instances.insert(b, final_inst);
            self.class_ctors.insert(b, ctor_ty);
        }
        ctor_ty
    }

    fn resolve_superclass(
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
            Ty::Function(sig) => {
                let nom = match self.store.get(sig.ret) {
                    Ty::Object(obj) => obj.nominal,
                    _ => None,
                };
                (nom, Some(sc_ty))
            }
            Ty::Object(obj) => {
                let nom = obj
                    .ctor_sig
                    .as_deref()
                    .and_then(|sig| match self.store.get(sig.ret) {
                        Ty::Object(ret_obj) => ret_obj.nominal,
                        _ => None,
                    })
                    .or(obj.nominal);
                (nom, Some(sc_ty))
            }
            _ => (None, None),
        }
    }

    fn build_ctor_ty(
        &mut self,
        static_props: &BTreeMap<Box<str>, PropEntry>,
        ctor_sig: FnSig,
    ) -> TypeId {
        if static_props.is_empty() {
            self.store.intern(Ty::Function(ctor_sig))
        } else {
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
            self.store
                .object_with_ctor(props_vec, None, None, Some(Box::new(ctor_sig)))
        }
    }

    fn harvest_this_props_in_stmts(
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
                    && matches!(self.hir.exprs[arg0.0 as usize], Expr::This)
                {
                    if prop.as_ref() == "defineProperty"
                        && let Some(&arg1) = args.get(1)
                        && let Expr::Str(k) = &self.hir.exprs[arg1.0 as usize]
                    {
                        out.entry(k.clone())
                            .or_insert_with(|| PropEntry::plain(TypeStore::UNKNOWN));
                    } else if prop.as_ref() == "defineProperties"
                        && let Some(&arg1) = args.get(1)
                        && let Expr::Object(props) = &self.hir.exprs[arg1.0 as usize]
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

    fn collect_this_writes_in_stmts(
        &self,
        stmts: &[StmtId],
        out: &mut BTreeMap<Box<str>, Vec<TypeId>>,
    ) {
        for &sid in stmts {
            self.collect_this_writes_in_stmt(sid, out);
        }
    }

    fn collect_this_writes_in_stmt(
        &self,
        sid: StmtId,
        out: &mut BTreeMap<Box<str>, Vec<TypeId>>,
    ) {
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

    pub(super) fn harvest_fn_this_props(&self, func: &FunctionData) -> Vec<Box<str>> {
        let mut map = BTreeMap::new();
        self.harvest_this_props_in_stmts(&func.body, &mut map);
        map.into_keys().collect()
    }

    pub(super) fn ensure_fn_prototype_nominal(&mut self, fn_b: lyze_hir::BindingId) -> NominalId {
        if let Some(&nom) = self.fn_prototypes.get(&fn_b) {
            return nom;
        }
        let name = self.hir.bindings[fn_b.0 as usize].name.clone();
        let nom = self.store.new_nominal(name, None);
        let inst = self.store.open_object(Vec::new(), None, Some(nom));
        self.store.set_nominal_instance_ty(nom, inst);
        self.fn_prototypes.insert(fn_b, nom);
        nom
    }

    pub(super) fn mark_object_readonly(&mut self, ty: TypeId) -> TypeId {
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
