mod harvest;

use std::collections::{BTreeMap, HashSet};

use lyze_hir::{AssignTarget, ClassData, ClassMethodKind, Expr, JsDocInfo, Stmt};

use crate::ty::{
    ArityMode, FnCallKind, FnSig, NominalId, ParamTy, PropTy, PropVisibility, Ty, TypeId, TypeStore,
};

use super::{FlowEnv, InferCtx};

#[derive(Clone, Debug)]
pub(super) struct PropEntry {
    pub(super) ty: TypeId,
    pub(super) optional: bool,
    pub(super) readonly: bool,
    pub(super) visibility: PropVisibility,
}

impl PropEntry {
    pub(super) fn plain(ty: TypeId) -> Self {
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

pub(super) fn prop_visibility(name: &str, jsdoc: Option<&JsDocInfo>) -> PropVisibility {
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
            self.alloc_module_nominal(name, parent_nom)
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
        let mut annotated_nullable_fields: HashSet<Box<str>> = HashSet::new();
        let mut placeholder_null_fields: HashSet<Box<str>> = HashSet::new();
        for field in &class.fields {
            let f_jsdoc = field.jsdoc.as_ref();
            let ann_ty = f_jsdoc
                .and_then(|j| j.type_ann.as_ref())
                .map(|expr| self.eval_type(expr));
            if let Some(a) = ann_ty
                && !field.is_static
            {
                annotated_fields.insert(field.name.clone());
                if self.store.is_nullable(a) {
                    annotated_nullable_fields.insert(field.name.clone());
                }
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

        let instance_setter_names: HashSet<Box<str>> = class
            .methods
            .iter()
            .filter(|m| !m.is_static && m.kind == ClassMethodKind::Set)
            .map(|m| m.name.clone())
            .collect();
        let static_setter_names: HashSet<Box<str>> = class
            .methods
            .iter()
            .filter(|m| m.is_static && m.kind == ClassMethodKind::Set)
            .map(|m| m.name.clone())
            .collect();
        let parent_writable_names: HashSet<Box<str>> = instance_props
            .iter()
            .filter(|(_, entry)| !entry.readonly)
            .map(|(name, _)| name.clone())
            .collect();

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
                ClassMethodKind::Method => self.store.function(stub_sig),
            };
            let has_setter_in_chain = instance_setter_names.contains(&method.name)
                || parent_writable_names.contains(&method.name);
            instance_props.insert(
                method.name.clone(),
                PropEntry {
                    ty: stub_ty,
                    optional: false,
                    readonly: m_jsdoc.is_some_and(|j| j.readonly)
                        || (method.kind == ClassMethodKind::Get && !has_setter_in_chain),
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
            self.lifecycle_frames
                .push(super::lifecycle::LifecycleFrame::default());
            self.collect_frame_fn_decls(&ctor.body);
            let prev_branch_depth = self.branch_depth;
            self.branch_depth = 0;

            for &sid in &ctor.body {
                if let Stmt::FunctionDecl(f) = &self.hir.stmts[sid.0 as usize]
                    && f.name.is_some()
                {
                    continue;
                }
                if let Stmt::Expr(eid) = self.hir.stmts[sid.0 as usize]
                    && self.try_apply_object_define_props_on_this(
                        eid,
                        &mut ctor_env,
                        &mut instance_props,
                    )
                {
                    let updated_inst = build_object_from_entries(
                        &mut self.store,
                        &instance_props,
                        Some(nom),
                        true,
                    );
                    if let Some(slot) = self.this_stack.last_mut() {
                        *slot = updated_inst;
                    }
                    self.record_expr(eid, updated_inst);
                    self.store.set_nominal_instance_ty(nom, updated_inst);
                    continue;
                }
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
                    if let Some(a) = ann_ty {
                        annotated_fields.insert(prop.clone());
                        placeholder_null_fields.remove(&prop);
                        if self.store.is_nullable(a) {
                            annotated_nullable_fields.insert(prop.clone());
                        }
                    }
                    let cur_this = self.this_stack.last().copied().unwrap_or(phase1_inst);
                    self.record_expr(object, cur_this);
                    let val_ty = self.infer_expr(value, &mut ctor_env, ann_ty);
                    self.record_expr(eid, val_ty);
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
                    if !self.options.interface_only {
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
                    }
                    continue;
                }
                if !self.options.interface_only {
                    self.infer_stmt(sid, &mut ctor_env);
                }
            }

            if !self.options.interface_only {
                self.drain_lifecycle_frame(Some(&mut ctor_env));
            } else {
                let _ = self.lifecycle_frames.pop();
            }
            self.branch_depth = prev_branch_depth;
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
            let mut prelim_ctor_sig = FnSig::simple(ctor_params.clone(), ctor_rest, current_inst);
            prelim_ctor_sig.arity = ArityMode::PlainJs;
            prelim_ctor_sig.call_kind = FnCallKind::ClassCtor { is_abstract };
            let prelim_ctor_ty = self.build_ctor_ty(&static_props, prelim_ctor_sig);
            self.class_ctors.insert(b, prelim_ctor_ty);
            method_env.set_binding(b, prelim_ctor_ty);
        }

        let instance_methods: Vec<&lyze_hir::ClassMethod> =
            class.methods.iter().filter(|m| !m.is_static).collect();
        let method_order: Vec<usize> = if self.options.interface_only {
            (0..instance_methods.len()).collect()
        } else {
            super::lifecycle::topo::sort_class_methods(self.hir, &instance_methods)
        };
        let init_narrowed_fields = if self.options.interface_only {
            HashSet::new()
        } else {
            super::lifecycle::init_view::compute_monotonic_init_fields(
                self.hir,
                &self.store,
                class,
                &annotated_nullable_fields,
                &self.expr_types,
                self.options.strict,
            )
        };
        let narrowed_this_ty = if !init_narrowed_fields.is_empty() {
            let mut narrowed_props = instance_props.clone();
            for fname in &init_narrowed_fields {
                if let Some(entry) = narrowed_props.get_mut(fname) {
                    let non_null = self.store.remove_nullish(entry.ty);
                    if !matches!(self.store.get(non_null), Ty::Never) {
                        entry.ty = non_null;
                    }
                }
            }
            Some(build_object_from_entries(
                &mut self.store,
                &narrowed_props,
                Some(nom),
                true,
            ))
        } else {
            None
        };

        for &m_idx in &method_order {
            let method = instance_methods[m_idx];
            let m_jsdoc = method.jsdoc.as_ref();
            if self.options.interface_only
                && method.kind == ClassMethodKind::Method
                && m_jsdoc.is_some_and(|j| j.returns.is_some())
            {
                continue;
            }
            let this_ty = if let Some(n_ty) = narrowed_this_ty
                && !super::lifecycle::init_view::is_init_excluded_method(&method.name)
            {
                n_ty
            } else {
                build_object_from_entries(&mut self.store, &instance_props, Some(nom), true)
            };
            self.this_stack.push(this_ty);
            self.current_class_nominal.push(nom);
            self.super_parent_stack.push(parent_nom);
            let m_fn_ty = self.infer_method(&method.func, &method_env, m_jsdoc);
            let m_fn_ty = if method.kind == ClassMethodKind::Method {
                self.inherit_parent_method_optionality(parent_nom, &method.name, m_fn_ty)
            } else {
                m_fn_ty
            };
            self.super_parent_stack.pop();
            self.current_class_nominal.pop();
            self.this_stack.pop();
            if method.kind == ClassMethodKind::Set {
                continue;
            }
            let prop_ty = match method.kind {
                ClassMethodKind::Get => match self.store.get(m_fn_ty) {
                    Ty::Callable(c) => c
                        .call_sigs
                        .first()
                        .map(|s| s.ret)
                        .unwrap_or_else(|| self.placeholder_ty()),
                    _ => self.placeholder_ty(),
                },
                ClassMethodKind::Set => unreachable!(),
                ClassMethodKind::Method => m_fn_ty,
            };
            let has_setter_in_chain = instance_setter_names.contains(&method.name)
                || parent_writable_names.contains(&method.name);
            instance_props.insert(
                method.name.clone(),
                PropEntry {
                    ty: prop_ty,
                    optional: false,
                    readonly: m_jsdoc.is_some_and(|j| j.readonly)
                        || (method.kind == ClassMethodKind::Get && !has_setter_in_chain),
                    visibility: prop_visibility(&method.name, m_jsdoc),
                },
            );
            if !self.options.interface_only
                && !placeholder_null_fields.is_empty()
                && !self.options.strict
            {
                let mut method_writes: BTreeMap<Box<str>, Vec<TypeId>> = BTreeMap::new();
                self.collect_this_writes_in_stmts(&method.func.body, &mut method_writes);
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
                    if let Some(entry) = instance_props.get_mut(prop_name)
                        && matches!(self.store.get(entry.ty), Ty::Null | Ty::Undefined)
                    {
                        entry.ty = merged_non_null;
                    }
                }
            }
        }

        if !self.options.interface_only && !placeholder_null_fields.is_empty() {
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
            if self.options.interface_only
                && method.kind == ClassMethodKind::Method
                && m_jsdoc.is_some_and(|j| j.returns.is_some())
            {
                let stub_sig = self.make_placeholder_fn_sig(&method.func, m_jsdoc);
                let stub_ty = self.store.function(stub_sig);
                static_props.insert(
                    method.name.clone(),
                    PropEntry {
                        ty: stub_ty,
                        optional: false,
                        readonly: m_jsdoc.is_some_and(|j| j.readonly),
                        visibility: prop_visibility(&method.name, m_jsdoc),
                    },
                );
                continue;
            }
            self.current_class_nominal.push(nom);
            let m_fn_ty = self.infer_method(&method.func, &method_env, m_jsdoc);
            let m_fn_ty = if method.kind == ClassMethodKind::Method {
                self.inherit_parent_method_optionality(parent_nom, &method.name, m_fn_ty)
            } else {
                m_fn_ty
            };
            self.current_class_nominal.pop();
            let prop_ty = match method.kind {
                ClassMethodKind::Get => match self.store.get(m_fn_ty) {
                    Ty::Callable(c) => c
                        .call_sigs
                        .first()
                        .map(|s| s.ret)
                        .unwrap_or_else(|| self.placeholder_ty()),
                    _ => self.placeholder_ty(),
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
                        || (method.kind == ClassMethodKind::Get
                            && !static_setter_names.contains(&method.name)),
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
            self.record_lexical_type_for_binding(b, ctor_ty);
        }
        ctor_ty
    }
}
