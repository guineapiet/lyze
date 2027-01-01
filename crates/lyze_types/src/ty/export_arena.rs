use std::sync::Arc;

use rustc_hash::FxHashMap;

use super::export::{
    ExportedFnSig, ExportedNominalDef, ExportedObjectTy, ExportedParamTy, ExportedPropTy,
    ExportedTy, export_ty, export_ty_inline,
};
use super::{DynamicReason, FnSig, NominalId, NominalKey, NominalOrigin, Ty, TypeId, TypeStore};

#[derive(Clone, Debug, Default)]
pub struct ExportArena {
    pub nominals: Vec<Arc<ExportedNominalDef>>,
    pub(super) seen: FxHashMap<NominalKey, usize>,
}

pub(super) fn export_nominal_into_arena(
    store: &TypeStore,
    nom: NominalId,
    max_depth: usize,
    arena: &mut ExportArena,
) {
    let key = store.nominal_key(nom).clone();
    if matches!(key.origin, NominalOrigin::Stdlib) || arena.seen.contains_key(&key) {
        return;
    }
    if let Some(pending) = store.take_pending_nominal(nom) {
        let slot = arena.nominals.len();
        arena.seen.insert(key, slot);
        arena.nominals.push(Arc::clone(pending));
        return;
    }
    let slot = arena.nominals.len();
    arena.seen.insert(key.clone(), slot);
    arena.nominals.push(Arc::new(ExportedNominalDef {
        key: key.clone(),
        parent: None,
        properties: Vec::new(),
        string_index: None,
        number_index: None,
        open: false,
        strict_closed: false,
        init_fields: Vec::new(),
        param_truthy_non_null_fields: Vec::new(),
        super_type_args: Vec::new(),
        alias_ty: None,
        abstract_methods: Vec::new(),
        explicit_void_methods: Vec::new(),
    }));
    let parent_nom = store.nominal_parent(nom);
    let parent_key = parent_nom.map(|p| {
        export_nominal_into_arena(store, p, max_depth, arena);
        store.nominal_key(p).clone()
    });
    let mut properties = Vec::new();
    let mut string_index = None;
    let mut number_index = None;
    let mut open = false;
    let mut init_fields = Vec::new();
    let mut alias_ty = None;
    if let Some(inst) = store.nominal_instance_ty(nom) {
        let mut seen = vec![nom];
        if let Ty::Object(obj) = store.get(inst) {
            properties = obj
                .properties
                .iter()
                .map(|p| ExportedPropTy {
                    name: p.name.clone(),
                    ty: export_ty_inline(store, p.ty, 1, max_depth, &mut seen, Some(arena)),
                    optional: p.optional,
                    readonly: p.readonly,
                    visibility: p.visibility,
                })
                .collect();
            string_index = obj.string_index.map(|i| {
                Box::new(export_ty_inline(
                    store,
                    i,
                    1,
                    max_depth,
                    &mut seen,
                    Some(arena),
                ))
            });
            number_index = obj.number_index.map(|i| {
                Box::new(export_ty_inline(
                    store,
                    i,
                    1,
                    max_depth,
                    &mut seen,
                    Some(arena),
                ))
            });
            open = obj.open;
            init_fields = obj
                .init_fields
                .iter()
                .map(|(k, v)| {
                    (
                        k.clone(),
                        export_ty_inline(store, *v, 1, max_depth, &mut seen, Some(arena)),
                    )
                })
                .collect();
        } else {
            alias_ty = Some(Box::new(export_ty_inline(
                store,
                inst,
                1,
                max_depth,
                &mut seen,
                Some(arena),
            )));
        }
    }
    arena.nominals[slot] = Arc::new(ExportedNominalDef {
        key,
        parent: parent_key,
        properties,
        string_index,
        number_index,
        open,
        strict_closed: store.is_nominal_strict_closed(nom),
        init_fields,
        param_truthy_non_null_fields: store
            .nominal_param_truthy_non_null_fields(nom)
            .map(|s| s.to_vec())
            .unwrap_or_default(),
        super_type_args: store
            .nominal_super_type_args(nom)
            .map(|args| {
                let mut seen = Vec::new();
                args.iter()
                    .map(|opt| match opt {
                        Some(ty) => {
                            export_ty_inline(store, *ty, 1, max_depth, &mut seen, Some(arena))
                        }
                        None => ExportedTy::Unknown,
                    })
                    .collect()
            })
            .unwrap_or_default(),
        alias_ty,
        abstract_methods: store
            .nominal_contracts(nom)
            .map(|c| c.abstract_methods.clone())
            .unwrap_or_default(),
        explicit_void_methods: store
            .nominal_contracts(nom)
            .map(|c| c.explicit_void_methods.clone())
            .unwrap_or_default(),
    });
}

#[allow(clippy::too_many_arguments)]
pub(super) fn export_specialized_nominal_into_arena(
    store: &TypeStore,
    nom: NominalId,
    id: TypeId,
    base_key: &NominalKey,
    spec_key: &NominalKey,
    depth: usize,
    max_depth: usize,
    arena: &mut ExportArena,
) {
    if matches!(base_key.origin, NominalOrigin::Stdlib) || arena.seen.contains_key(spec_key) {
        return;
    }
    export_nominal_into_arena(store, nom, max_depth, arena);
    let slot = arena.nominals.len();
    arena.seen.insert(spec_key.clone(), slot);
    arena.nominals.push(Arc::new(ExportedNominalDef {
        key: spec_key.clone(),
        parent: Some(base_key.clone()),
        properties: Vec::new(),
        string_index: None,
        number_index: None,
        open: false,
        strict_closed: false,
        init_fields: Vec::new(),
        param_truthy_non_null_fields: Vec::new(),
        super_type_args: Vec::new(),
        alias_ty: None,
        abstract_methods: Vec::new(),
        explicit_void_methods: Vec::new(),
    }));
    let mut properties = Vec::new();
    let mut string_index = None;
    let mut number_index = None;
    let mut open = false;
    let mut init_fields = Vec::new();
    let mut seen = vec![nom];
    if let Ty::Object(obj) = store.get(id) {
        properties = obj
            .properties
            .iter()
            .map(|p| ExportedPropTy {
                name: p.name.clone(),
                ty: export_ty_inline(store, p.ty, depth + 1, max_depth, &mut seen, Some(arena)),
                optional: p.optional,
                readonly: p.readonly,
                visibility: p.visibility,
            })
            .collect();
        string_index = obj.string_index.map(|i| {
            Box::new(export_ty_inline(
                store,
                i,
                depth + 1,
                max_depth,
                &mut seen,
                Some(arena),
            ))
        });
        number_index = obj.number_index.map(|i| {
            Box::new(export_ty_inline(
                store,
                i,
                depth + 1,
                max_depth,
                &mut seen,
                Some(arena),
            ))
        });
        open = obj.open;
        init_fields = obj
            .init_fields
            .iter()
            .map(|(k, v)| {
                (
                    k.clone(),
                    export_ty_inline(store, *v, depth + 1, max_depth, &mut seen, Some(arena)),
                )
            })
            .collect();
    }
    arena.nominals[slot] = Arc::new(ExportedNominalDef {
        key: spec_key.clone(),
        parent: Some(base_key.clone()),
        properties,
        string_index,
        number_index,
        open,
        strict_closed: store.is_nominal_strict_closed(nom),
        init_fields,
        param_truthy_non_null_fields: store
            .nominal_param_truthy_non_null_fields(nom)
            .map(|s| s.to_vec())
            .unwrap_or_default(),
        super_type_args: Vec::new(),
        alias_ty: None,
        abstract_methods: store
            .nominal_contracts(nom)
            .map(|c| c.abstract_methods.clone())
            .unwrap_or_default(),
        explicit_void_methods: store
            .nominal_contracts(nom)
            .map(|c| c.explicit_void_methods.clone())
            .unwrap_or_default(),
    });
}

pub(super) fn export_ty_shallow(store: &TypeStore, id: TypeId, depth: usize) -> ExportedTy {
    if depth >= 3 {
        return ExportedTy::Dynamic(DynamicReason::Unresolved);
    }
    match store.get(id) {
        Ty::Object(obj) => {
            if let Some(nom) = obj.nominal {
                if let Some(ns_exports) = store.lazy_namespace_exports(nom) {
                    return ExportedTy::Namespace(Arc::clone(ns_exports));
                }
                return ExportedTy::Nominal(store.nominal_key(nom).clone());
            }
            if obj.properties.len() > 24 {
                return ExportedTy::Dynamic(DynamicReason::OpenProperty);
            }
            ExportedTy::Object(ExportedObjectTy {
                properties: obj
                    .properties
                    .iter()
                    .map(|p| ExportedPropTy {
                        name: p.name.clone(),
                        ty: export_ty_shallow(store, p.ty, depth + 1),
                        optional: p.optional,
                        readonly: p.readonly,
                        visibility: p.visibility,
                    })
                    .collect(),
                string_index: obj
                    .string_index
                    .map(|i| Box::new(export_ty_shallow(store, i, depth + 1))),
                number_index: obj
                    .number_index
                    .map(|i| Box::new(export_ty_shallow(store, i, depth + 1))),
                nominal: None,
                init_fields: Vec::new(),
                open: obj.open,
                frozen: obj.frozen,
                null_proto: obj.null_proto,
            })
        }
        Ty::Union(members) => ExportedTy::Union(
            members
                .iter()
                .map(|&m| export_ty_shallow(store, m, depth + 1))
                .collect(),
        ),
        Ty::Array(elem) => ExportedTy::Array(Box::new(export_ty_shallow(store, *elem, depth + 1))),
        Ty::Promise(inner) => {
            ExportedTy::Promise(Box::new(export_ty_shallow(store, *inner, depth + 1)))
        }
        Ty::Map(k, v) => ExportedTy::Map(
            Box::new(export_ty_shallow(store, *k, depth + 1)),
            Box::new(export_ty_shallow(store, *v, depth + 1)),
        ),
        Ty::Set(elem) => ExportedTy::Set(Box::new(export_ty_shallow(store, *elem, depth + 1))),
        Ty::Callable(c) => {
            if let Some(nom) = c.nominal {
                ExportedTy::Nominal(store.nominal_key(nom).clone())
            } else {
                ExportedTy::Dynamic(DynamicReason::Unresolved)
            }
        }
        _ => export_ty(store, id),
    }
}

pub(super) fn export_fn_sig(
    store: &TypeStore,
    sig: &FnSig,
    depth: usize,
    max_depth: usize,
    seen_nominals: &mut Vec<NominalId>,
    mut arena: Option<&mut ExportArena>,
) -> ExportedFnSig {
    ExportedFnSig {
        params: sig
            .params
            .iter()
            .map(|p| ExportedParamTy {
                name: p.name.clone(),
                ty: export_ty_inline(
                    store,
                    p.ty,
                    depth,
                    max_depth,
                    seen_nominals,
                    arena.as_deref_mut(),
                ),
                optional: p.optional,
            })
            .collect(),
        rest_param: sig.rest_param.map(|r| {
            Box::new(export_ty_inline(
                store,
                r,
                depth,
                max_depth,
                seen_nominals,
                arena.as_deref_mut(),
            ))
        }),
        ret: Box::new(export_ty_inline(
            store,
            sig.ret,
            depth,
            max_depth,
            seen_nominals,
            arena.as_deref_mut(),
        )),
        throws: sig
            .throws
            .iter()
            .map(|&t| {
                export_ty_inline(
                    store,
                    t,
                    depth,
                    max_depth,
                    seen_nominals,
                    arena.as_deref_mut(),
                )
            })
            .collect(),
        ambient_throws: sig
            .ambient_throws
            .iter()
            .map(|&t| {
                export_ty_inline(
                    store,
                    t,
                    depth,
                    max_depth,
                    seen_nominals,
                    arena.as_deref_mut(),
                )
            })
            .collect(),
        rejects: sig
            .rejects
            .iter()
            .map(|&t| {
                export_ty_inline(
                    store,
                    t,
                    depth,
                    max_depth,
                    seen_nominals,
                    arena.as_deref_mut(),
                )
            })
            .collect(),
        summary: sig.summary.clone(),
        arity: sig.arity,
        call_kind: sig.call_kind,
        this_ty: sig.this_ty.map(|t| {
            Box::new(export_ty_inline(
                store,
                t,
                depth,
                max_depth,
                seen_nominals,
                arena.as_deref_mut(),
            ))
        }),
        returns_this: sig.returns_this,
        type_predicate: sig.type_predicate.map(|(idx, ty, asserts)| {
            (
                idx,
                ty.map(|t| {
                    Box::new(export_ty_inline(
                        store,
                        t,
                        depth,
                        max_depth,
                        seen_nominals,
                        arena,
                    ))
                }),
                asserts,
            )
        }),
        tp_base: sig.tp_base,
        tp_count: sig.tp_count,
    }
}
