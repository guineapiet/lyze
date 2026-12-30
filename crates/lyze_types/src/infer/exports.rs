use std::collections::{BTreeMap, HashMap, HashSet};

use lyze_hir::{AssignTarget, BindingId, Expr, HirUnit, Pattern, Stmt};

use crate::ty::{
    ExportedObjectTy, ExportedPropTy, ExportedTy, PropVisibility, Ty, TypeId, TypeStore, export_ty,
};

use super::FlowEnv;

pub(super) fn contains_unsupported_dts(store: &TypeStore, id: TypeId) -> bool {
    match store.get(id) {
        Ty::Dynamic(crate::ty::DynamicReason::UnsupportedDts) => true,
        Ty::Union(members) => members.iter().any(|&m| contains_unsupported_dts(store, m)),
        _ => false,
    }
}

pub(super) fn collect_reassigned_bindings(hir: &HirUnit) -> HashSet<BindingId> {
    let mut reassigned = HashSet::new();
    for expr in &hir.exprs {
        match expr {
            Expr::Assign {
                target:
                    AssignTarget::Binding {
                        binding: Some(b), ..
                    },
                ..
            } => {
                reassigned.insert(*b);
            }
            Expr::Update {
                target: Some(b), ..
            } => {
                reassigned.insert(*b);
            }
            _ => {}
        }
    }
    reassigned
}

pub(super) fn collect_loop_thresholds(hir: &HirUnit) -> Vec<f64> {
    let mut ts = vec![-1.0, 0.0, 1.0];
    for expr in &hir.exprs {
        if let Expr::Number(bits) = expr {
            let v = f64::from_bits(*bits);
            if v.is_finite() {
                ts.push(v);
            }
        }
    }
    ts.sort_by(|a, b| a.total_cmp(b));
    ts.dedup_by(|a, b| a.to_bits() == b.to_bits());
    ts
}

fn collect_pattern_exports(
    hir: &HirUnit,
    pattern: &Pattern,
    env: &FlowEnv,
    store: &TypeStore,
    out: &mut BTreeMap<Box<str>, ExportedTy>,
) {
    match pattern {
        Pattern::Ident(binding_id) => {
            if let Some(binding) = hir.bindings.get(binding_id.0 as usize) {
                let ty = env.get_binding(*binding_id);
                out.insert(binding.name.clone(), export_ty(store, ty));
            }
        }
        Pattern::Object { props, rest } => {
            for (_, sub, _) in props {
                collect_pattern_exports(hir, sub, env, store, out);
            }
            if let Some(rest_pat) = rest {
                collect_pattern_exports(hir, rest_pat, env, store, out);
            }
        }
        Pattern::Array { elements, rest } => {
            for (sub_opt, _) in elements {
                if let Some(sub) = sub_opt {
                    collect_pattern_exports(hir, sub, env, store, out);
                }
            }
            if let Some(rest_pat) = rest {
                collect_pattern_exports(hir, rest_pat, env, store, out);
            }
        }
        Pattern::Other => {}
    }
}

#[derive(Default)]
pub(super) struct CjsExports {
    pub(super) default_ty: Option<TypeId>,
    pub(super) default_binding: Option<BindingId>,
    pub(super) named_tys: HashMap<Box<str>, TypeId>,
    pub(super) named_bindings: HashMap<Box<str>, BindingId>,
}

pub(super) fn collect_unit_exports(
    hir: &HirUnit,
    env: &FlowEnv,
    expr_types: &[TypeId],
    store: &TypeStore,
    default_export_ty: Option<TypeId>,
    cjs: &CjsExports,
) -> Vec<(Box<str>, ExportedTy)> {
    let mut map: BTreeMap<Box<str>, ExportedTy> = BTreeMap::new();
    for &stmt_id in &hir.root_stmts {
        match &hir.stmts[stmt_id.0 as usize] {
            Stmt::ExportNamed {
                source: None,
                specifiers,
                decl,
            } => {
                if let Some(d) = decl {
                    match &hir.stmts[d.0 as usize] {
                        Stmt::VarDecl { declarators, .. } => {
                            for declarator in declarators {
                                collect_pattern_exports(
                                    hir,
                                    &declarator.pattern,
                                    env,
                                    store,
                                    &mut map,
                                );
                            }
                        }
                        Stmt::FunctionDecl(func) => {
                            if let Some(b) = func.name
                                && let Some(binding) = hir.bindings.get(b.0 as usize)
                            {
                                map.insert(
                                    binding.name.clone(),
                                    export_ty(store, env.get_binding(b)),
                                );
                            }
                        }
                        Stmt::ClassDecl(class) => {
                            if let Some(b) = class.name
                                && let Some(binding) = hir.bindings.get(b.0 as usize)
                            {
                                map.insert(
                                    binding.name.clone(),
                                    export_ty(store, env.get_binding(b)),
                                );
                            }
                        }
                        _ => {}
                    }
                }
                for (_, exported, binding_opt) in specifiers {
                    if let Some(b) = binding_opt {
                        map.insert(exported.clone(), export_ty(store, env.get_binding(*b)));
                    }
                }
            }
            Stmt::ExportDefault { expr, decl } => {
                if let Some(e) = expr {
                    let ty = expr_types
                        .get(e.0 as usize)
                        .copied()
                        .unwrap_or(TypeStore::UNKNOWN);
                    map.insert("default".into(), export_ty(store, ty));
                } else if let Some(d) = decl {
                    match &hir.stmts[d.0 as usize] {
                        Stmt::FunctionDecl(func) => {
                            let ty = func
                                .name
                                .map(|b| env.get_binding(b))
                                .or(default_export_ty)
                                .unwrap_or(TypeStore::UNKNOWN);
                            map.insert("default".into(), export_ty(store, ty));
                        }
                        Stmt::ClassDecl(class) => {
                            let ty = class
                                .name
                                .map(|b| env.get_binding(b))
                                .or(default_export_ty)
                                .unwrap_or(TypeStore::UNKNOWN);
                            map.insert("default".into(), export_ty(store, ty));
                        }
                        _ => {}
                    }
                }
            }
            _ => {}
        }
    }
    let resolve_named_ty = |name: &str, fallback_ty: TypeId| -> ExportedTy {
        if let Some(&b) = cjs.named_bindings.get(name) {
            export_ty(store, env.get_binding(b))
        } else {
            export_ty(store, fallback_ty)
        }
    };
    if let Some(def_b) = cjs.default_binding {
        if !map.contains_key("default") {
            map.insert("default".into(), export_ty(store, env.get_binding(def_b)));
        }
        if let Ty::Object(obj) = store.get(env.get_binding(def_b)).clone() {
            for prop in obj.properties {
                map.entry(prop.name)
                    .or_insert_with(|| export_ty(store, prop.ty));
            }
        }
    } else if let Some(cjs_def) = cjs.default_ty {
        let mut def_exp = export_ty(store, cjs_def);
        if let ExportedTy::Object(ref mut obj) = def_exp {
            for prop in &mut obj.properties {
                if let Some(&b) = cjs.named_bindings.get(prop.name.as_ref()) {
                    prop.ty = export_ty(store, env.get_binding(b));
                }
            }
        }
        if !map.contains_key("default") {
            map.insert("default".into(), def_exp);
        }
        if let Ty::Object(obj) = store.get(cjs_def).clone() {
            for prop in obj.properties {
                let name = prop.name;
                map.entry(name.clone())
                    .or_insert_with(|| resolve_named_ty(&name, prop.ty));
            }
        }
    }
    for (name, &ty) in &cjs.named_tys {
        map.entry(name.clone())
            .or_insert_with(|| resolve_named_ty(name, ty));
    }
    for (name, &b) in &cjs.named_bindings {
        map.entry(name.clone())
            .or_insert_with(|| export_ty(store, env.get_binding(b)));
    }
    if (!cjs.named_tys.is_empty() || !cjs.named_bindings.is_empty()) && !map.contains_key("default")
    {
        let mut prop_map: BTreeMap<Box<str>, ExportedTy> = BTreeMap::new();
        for (name, &ty) in &cjs.named_tys {
            prop_map.insert(name.clone(), resolve_named_ty(name, ty));
        }
        for (name, &b) in &cjs.named_bindings {
            prop_map.insert(name.clone(), export_ty(store, env.get_binding(b)));
        }
        let props: Vec<ExportedPropTy> = prop_map
            .into_iter()
            .map(|(name, ty)| ExportedPropTy {
                name,
                ty,
                optional: false,
                readonly: false,
                visibility: PropVisibility::Public,
            })
            .collect();
        map.insert(
            "default".into(),
            ExportedTy::Object(ExportedObjectTy {
                properties: props,
                index_signature: None,
                nominal_name: None,
                parent_nominal: None,
                call_sig: None,
                ctor_sig: None,
                init_fields: Vec::new(),
                open: false,
            }),
        );
    }
    map.into_iter().collect()
}
