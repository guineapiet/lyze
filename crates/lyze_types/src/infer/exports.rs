use std::collections::BTreeMap;

use rustc_hash::{FxHashMap, FxHashSet};

use lyze_hir::{AssignTarget, BindingId, Expr, HirUnit, Pattern, Stmt};

use crate::ty::{
    ExportArena, ExportedObjectTy, ExportedPropTy, ExportedTy, PropVisibility, Ty, TypeId,
    TypeStore, export_ty_with_arena,
};

use super::FlowEnv;

pub(super) fn contains_unsupported_dts(store: &TypeStore, id: TypeId) -> bool {
    match store.get(id) {
        Ty::Dynamic(crate::ty::DynamicReason::UnsupportedDts) => true,
        Ty::Union(members) => members.iter().any(|&m| contains_unsupported_dts(store, m)),
        _ => false,
    }
}

pub(super) fn collect_reassigned_bindings(hir: &HirUnit) -> FxHashSet<BindingId> {
    let mut reassigned = FxHashSet::default();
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
    for stmt in &hir.stmts {
        if let Stmt::VarDecl {
            declarators,
            kind: lyze_hir::BindingKind::Const,
        } = stmt
        {
            for d in declarators {
                if let Some(init) = d.init
                    && let Expr::Number(bits) = hir.exprs[init.0 as usize]
                {
                    let v = f64::from_bits(bits);
                    if v.is_finite() {
                        ts.push(v - 1.0);
                        ts.push(v);
                        ts.push(v + 1.0);
                    }
                }
            }
        }
    }
    ts.sort_by(|a, b| a.total_cmp(b));
    ts.dedup_by(|a, b| lyze_hir::CanonF64::from_f64(*a) == lyze_hir::CanonF64::from_f64(*b));
    ts
}

fn collect_pattern_exports(
    hir: &HirUnit,
    pattern: &Pattern,
    env: &FlowEnv,
    store: &TypeStore,
    arena: &mut ExportArena,
    out: &mut BTreeMap<Box<str>, ExportedTy>,
) {
    match pattern {
        Pattern::Ident(binding_id) => {
            if let Some(binding) = hir.bindings.get(binding_id.0 as usize) {
                let ty = env.get_binding(*binding_id);
                out.insert(binding.name.clone(), export_ty_with_arena(store, ty, arena));
            }
        }
        Pattern::Object { props, rest } => {
            for (_, sub, _) in props {
                collect_pattern_exports(hir, sub, env, store, arena, out);
            }
            if let Some(rest_pat) = rest {
                collect_pattern_exports(hir, rest_pat, env, store, arena, out);
            }
        }
        Pattern::Array { elements, rest } => {
            for (sub_opt, _) in elements {
                if let Some(sub) = sub_opt {
                    collect_pattern_exports(hir, sub, env, store, arena, out);
                }
            }
            if let Some(rest_pat) = rest {
                collect_pattern_exports(hir, rest_pat, env, store, arena, out);
            }
        }
        Pattern::Other => {}
    }
}

#[derive(Default)]
pub(super) struct CjsExports {
    pub(super) default_ty: Option<TypeId>,
    pub(super) default_binding: Option<BindingId>,
    pub(super) named_tys: FxHashMap<Box<str>, TypeId>,
    pub(super) named_bindings: FxHashMap<Box<str>, BindingId>,
}

pub(super) fn collect_unit_exports(
    hir: &HirUnit,
    env: &FlowEnv,
    expr_types: &[TypeId],
    store: &TypeStore,
    default_export_ty: Option<TypeId>,
    cjs: &CjsExports,
    arena: &mut ExportArena,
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
                                    arena,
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
                                    export_ty_with_arena(store, env.get_binding(b), arena),
                                );
                            }
                        }
                        Stmt::ClassDecl(class) => {
                            if let Some(b) = class.name
                                && let Some(binding) = hir.bindings.get(b.0 as usize)
                            {
                                map.insert(
                                    binding.name.clone(),
                                    export_ty_with_arena(store, env.get_binding(b), arena),
                                );
                            }
                        }
                        _ => {}
                    }
                }
                for (_, exported, binding_opt) in specifiers {
                    if let Some(b) = binding_opt {
                        map.insert(
                            exported.clone(),
                            export_ty_with_arena(store, env.get_binding(*b), arena),
                        );
                    }
                }
            }
            Stmt::ExportDefault { expr, decl } => {
                if let Some(e) = expr {
                    let ty = expr_types
                        .get(e.0 as usize)
                        .copied()
                        .unwrap_or(TypeStore::DYNAMIC_UNRESOLVED);
                    map.insert("default".into(), export_ty_with_arena(store, ty, arena));
                } else if let Some(d) = decl {
                    match &hir.stmts[d.0 as usize] {
                        Stmt::FunctionDecl(func) => {
                            let ty = func
                                .name
                                .map(|b| env.get_binding(b))
                                .or(default_export_ty)
                                .unwrap_or(TypeStore::DYNAMIC_UNRESOLVED);
                            map.insert("default".into(), export_ty_with_arena(store, ty, arena));
                        }
                        Stmt::ClassDecl(class) => {
                            let ty = class
                                .name
                                .map(|b| env.get_binding(b))
                                .or(default_export_ty)
                                .unwrap_or(TypeStore::DYNAMIC_UNRESOLVED);
                            map.insert("default".into(), export_ty_with_arena(store, ty, arena));
                        }
                        _ => {}
                    }
                }
            }
            _ => {}
        }
    }
    if let Some(def_b) = cjs.default_binding {
        if !map.contains_key("default") {
            map.insert(
                "default".into(),
                export_ty_with_arena(store, env.get_binding(def_b), arena),
            );
        }
        if let Ty::Object(obj) = store.get(env.get_binding(def_b)).clone() {
            for prop in obj.properties {
                map.entry(prop.name)
                    .or_insert_with(|| export_ty_with_arena(store, prop.ty, arena));
            }
        }
    } else if let Some(cjs_def) = cjs.default_ty {
        let mut def_exp = export_ty_with_arena(store, cjs_def, arena);
        if let ExportedTy::Object(ref mut obj) = def_exp {
            for prop in &mut obj.properties {
                if let Some(&b) = cjs.named_bindings.get(prop.name.as_ref()) {
                    prop.ty = export_ty_with_arena(store, env.get_binding(b), arena);
                }
            }
        }
        if !map.contains_key("default") {
            map.insert("default".into(), def_exp);
        }
        if let Ty::Object(obj) = store.get(cjs_def).clone() {
            for prop in obj.properties {
                let name = prop.name;
                map.entry(name.clone()).or_insert_with(|| {
                    if let Some(&b) = cjs.named_bindings.get(name.as_ref()) {
                        export_ty_with_arena(store, env.get_binding(b), arena)
                    } else {
                        export_ty_with_arena(store, prop.ty, arena)
                    }
                });
            }
        }
    }
    for (name, &ty) in &cjs.named_tys {
        map.entry(name.clone()).or_insert_with(|| {
            if let Some(&b) = cjs.named_bindings.get(name.as_ref()) {
                export_ty_with_arena(store, env.get_binding(b), arena)
            } else {
                export_ty_with_arena(store, ty, arena)
            }
        });
    }
    for (name, &b) in &cjs.named_bindings {
        map.entry(name.clone())
            .or_insert_with(|| export_ty_with_arena(store, env.get_binding(b), arena));
    }
    if (!cjs.named_tys.is_empty() || !cjs.named_bindings.is_empty()) && !map.contains_key("default")
    {
        let mut prop_map: BTreeMap<Box<str>, ExportedTy> = BTreeMap::new();
        for (name, &ty) in &cjs.named_tys {
            let exp = if let Some(&b) = cjs.named_bindings.get(name.as_ref()) {
                export_ty_with_arena(store, env.get_binding(b), arena)
            } else {
                export_ty_with_arena(store, ty, arena)
            };
            prop_map.insert(name.clone(), exp);
        }
        for (name, &b) in &cjs.named_bindings {
            prop_map.insert(
                name.clone(),
                export_ty_with_arena(store, env.get_binding(b), arena),
            );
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
                string_index: None,
                number_index: None,
                nominal: None,
                init_fields: Vec::new(),
                open: false,
                frozen: false,
                null_proto: false,
            }),
        );
    }
    map.into_iter().collect()
}

pub(super) fn collect_regex_exports(
    hir: &HirUnit,
    binding_regex: &FxHashMap<BindingId, (Box<str>, Box<str>)>,
) -> Vec<(Box<str>, Box<str>, Box<str>)> {
    if binding_regex.is_empty() {
        return Vec::new();
    }
    let mut map: BTreeMap<Box<str>, (Box<str>, Box<str>)> = BTreeMap::new();
    for &stmt_id in &hir.root_stmts {
        if let Stmt::ExportNamed {
            source: None,
            specifiers,
            decl,
        } = &hir.stmts[stmt_id.0 as usize]
        {
            if let Some(d) = decl
                && let Stmt::VarDecl { declarators, .. } = &hir.stmts[d.0 as usize]
            {
                for declarator in declarators {
                    if let Pattern::Ident(b) = declarator.pattern
                        && let Some((pat, flags)) = binding_regex.get(&b)
                        && let Some(binding) = hir.bindings.get(b.0 as usize)
                    {
                        map.insert(binding.name.clone(), (pat.clone(), flags.clone()));
                    }
                }
            }
            for (_, exported, binding_opt) in specifiers {
                if let Some(b) = binding_opt
                    && let Some((pat, flags)) = binding_regex.get(b)
                {
                    map.insert(exported.clone(), (pat.clone(), flags.clone()));
                }
            }
        }
    }
    map.into_iter()
        .map(|(name, (pat, flags))| (name, pat, flags))
        .collect()
}

pub(super) fn merge_props_onto_type(
    store: &mut TypeStore,
    base_ty: crate::ty::TypeId,
    extra: Vec<crate::ty::PropTy>,
) -> crate::ty::TypeId {
    if extra.is_empty() {
        return base_ty;
    }
    match store.get(base_ty).clone() {
        Ty::Object(mut obj) => {
            for ep in extra {
                if let Some(existing) = obj.properties.iter_mut().find(|p| p.name == ep.name) {
                    existing.ty = ep.ty;
                } else {
                    obj.properties.push(ep);
                }
            }
            store.intern(Ty::Object(obj))
        }
        _ => store.open_object(extra, None, None),
    }
}

pub(super) fn collect_window_globals(
    hir: &HirUnit,
    store: &TypeStore,
    expr_types: &[TypeId],
) -> Vec<(Box<str>, ExportedTy)> {
    let mut wg = Vec::new();
    for &stmt_id in &hir.root_stmts {
        let Stmt::Expr(eid) = hir.stmts[stmt_id.0 as usize] else {
            continue;
        };
        match &hir.exprs[eid.0 as usize] {
            lyze_hir::Expr::Assign {
                target: lyze_hir::AssignTarget::Member { object, prop },
                ..
            } => {
                if let lyze_hir::Expr::Ident { ref_id } = hir.exprs[object.0 as usize]
                    && hir.references[ref_id.0 as usize].resolved.is_none()
                    && matches!(
                        hir.references[ref_id.0 as usize].name.as_ref(),
                        "window" | "globalThis" | "self"
                    )
                {
                    let ty = expr_types[eid.0 as usize];
                    if !matches!(store.get(ty), Ty::Unknown) {
                        wg.push((prop.clone(), crate::ty::export_ty(store, ty)));
                    }
                }
            }
            lyze_hir::Expr::Call { callee, args, .. } => {
                let lyze_hir::Expr::Function(func) = &hir.exprs[callee.0 as usize] else {
                    continue;
                };
                for (idx, arg) in args.iter().enumerate() {
                    let is_window_arg = match &hir.exprs[arg.expr_id().0 as usize] {
                        lyze_hir::Expr::Ident { ref_id } => {
                            hir.references[ref_id.0 as usize].resolved.is_none()
                                && matches!(
                                    hir.references[ref_id.0 as usize].name.as_ref(),
                                    "window" | "globalThis" | "self"
                                )
                        }
                        _ => false,
                    };
                    if !is_window_arg {
                        continue;
                    }
                    let Some(param_b) = func.params.get(idx).and_then(|p| p.binding) else {
                        continue;
                    };
                    for &body_sid in &func.body {
                        if let Stmt::Expr(beid) = hir.stmts[body_sid.0 as usize]
                            && let lyze_hir::Expr::Assign {
                                target: lyze_hir::AssignTarget::Member { object, prop },
                                ..
                            } = &hir.exprs[beid.0 as usize]
                            && let lyze_hir::Expr::Ident { ref_id } = hir.exprs[object.0 as usize]
                            && hir.references[ref_id.0 as usize].resolved == Some(param_b)
                        {
                            let ty = expr_types[beid.0 as usize];
                            if !matches!(store.get(ty), Ty::Unknown) {
                                wg.push((prop.clone(), crate::ty::export_ty(store, ty)));
                            }
                        }
                    }
                }
            }
            _ => {}
        }
    }
    wg
}
