use std::collections::{BTreeMap, HashSet};

use lyze_hir::{AssignTarget, BindingId, Expr, HirUnit, Pattern, Stmt};

use crate::ty::{ExportedTy, Ty, TypeId, TypeStore, export_ty};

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

pub(super) fn collect_unit_exports(
    hir: &HirUnit,
    env: &FlowEnv,
    expr_types: &[TypeId],
    store: &TypeStore,
    default_export_ty: Option<TypeId>,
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
    map.into_iter().collect()
}
