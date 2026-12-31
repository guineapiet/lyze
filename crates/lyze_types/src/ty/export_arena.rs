use std::sync::Arc;

use rustc_hash::FxHashMap;

use super::export::{ExportedNominalDef, ExportedPropTy, ExportedTy, export_ty_inline};
use super::{NominalId, NominalKey, NominalOrigin, Ty, TypeId, TypeStore};

#[derive(Clone, Debug, Default)]
pub struct ExportArena {
    pub nominals: Vec<Arc<ExportedNominalDef>>,
    pub(super) seen: FxHashMap<NominalKey, usize>,
}

pub(super) fn export_nominal_into_arena(
    store: &TypeStore,
    nom: NominalId,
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
        export_nominal_into_arena(store, p, arena);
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
                    ty: export_ty_inline(store, p.ty, 1, &mut seen, Some(arena)),
                    optional: p.optional,
                    readonly: p.readonly,
                    visibility: p.visibility,
                })
                .collect();
            string_index = obj
                .string_index
                .map(|i| Box::new(export_ty_inline(store, i, 1, &mut seen, Some(arena))));
            number_index = obj
                .number_index
                .map(|i| Box::new(export_ty_inline(store, i, 1, &mut seen, Some(arena))));
            open = obj.open;
            init_fields = obj
                .init_fields
                .iter()
                .map(|(k, v)| {
                    (
                        k.clone(),
                        export_ty_inline(store, *v, 1, &mut seen, Some(arena)),
                    )
                })
                .collect();
        } else {
            alias_ty = Some(Box::new(export_ty_inline(
                store,
                inst,
                1,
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
                        Some(ty) => export_ty_inline(store, *ty, 1, &mut seen, Some(arena)),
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

pub(super) fn export_specialized_nominal_into_arena(
    store: &TypeStore,
    nom: NominalId,
    id: TypeId,
    base_key: &NominalKey,
    spec_key: &NominalKey,
    depth: usize,
    arena: &mut ExportArena,
) {
    if matches!(base_key.origin, NominalOrigin::Stdlib) || arena.seen.contains_key(spec_key) {
        return;
    }
    export_nominal_into_arena(store, nom, arena);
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
                ty: export_ty_inline(store, p.ty, depth + 1, &mut seen, Some(arena)),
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
                &mut seen,
                Some(arena),
            ))
        });
        number_index = obj.number_index.map(|i| {
            Box::new(export_ty_inline(
                store,
                i,
                depth + 1,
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
                    export_ty_inline(store, *v, depth + 1, &mut seen, Some(arena)),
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
