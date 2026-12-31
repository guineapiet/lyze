use std::sync::{Arc, OnceLock};

use rustc_hash::{FxHashMap, FxHashSet};

use lyze_hir::HirUnit;

use crate::builtins::{Builtins, EnvKind, populate_builtins};

fn cached_universal_env() -> (TypeStore, Builtins) {
    static CACHE: OnceLock<(TypeStore, Builtins)> = OnceLock::new();
    CACHE
        .get_or_init(|| {
            let mut store = TypeStore::new();
            let builtins = populate_builtins(&mut store, EnvKind::Universal);
            (store, builtins)
        })
        .clone()
}
use crate::ty::{
    ExportArena, ExportedNominalDef, ExportedTy, NominalId, TypeId, TypeStore,
    export_dts_ty_with_arena, export_ty_with_arena, import_nominal_arena, import_ty,
};

use super::{TypeDefEntry, TypeDefMap, eval_type_expr_cached};

pub(crate) const MAX_TYPE_EVAL_STEPS: u32 = 50_000;

pub(crate) type TypeCacheKey = (Box<str>, Vec<TypeId>);

#[derive(Default)]
pub(crate) struct TypeEvalCache {
    pub(crate) memo: FxHashMap<TypeCacheKey, TypeId>,
    pub(crate) in_progress: FxHashMap<TypeCacheKey, NominalId>,
    pub(crate) referenced_cycles: FxHashSet<NominalId>,
    pub(crate) steps: u32,
    pub(crate) file_hash: u64,
    pub(crate) is_dts: bool,
}

impl TypeEvalCache {
    pub(crate) fn new_dts(file_hash: u64) -> Self {
        Self {
            file_hash,
            is_dts: true,
            ..Self::default()
        }
    }
}

pub fn infer_dts_exports(hir: &HirUnit) -> Vec<(Box<str>, ExportedTy)> {
    infer_dts_exports_with_imports(hir, &[])
}

pub fn infer_dts_exports_with_imports(
    hir: &HirUnit,
    imports: &[(Box<str>, ExportedTy)],
) -> Vec<(Box<str>, ExportedTy)> {
    infer_dts_exports_with_imports_and_nominals(hir, imports, &[], 0).0
}

pub type DtsExportsOutput = (Vec<(Box<str>, ExportedTy)>, Vec<Arc<ExportedNominalDef>>);

pub fn infer_dts_exports_with_imports_and_nominals(
    hir: &HirUnit,
    imports: &[(Box<str>, ExportedTy)],
    imported_nominals: &[Arc<ExportedNominalDef>],
    file_hash: u64,
) -> DtsExportsOutput {
    let (mut store, builtins) = cached_universal_env();
    if !imported_nominals.is_empty() {
        import_nominal_arena(&mut store, imported_nominals);
    }
    let typedefs: TypeDefMap = hir
        .typedefs
        .iter()
        .map(|td| {
            (
                td.name.clone(),
                TypeDefEntry {
                    ty: td.ty.clone(),
                    templates: td.templates.clone(),
                },
            )
        })
        .collect();
    let local_types: FxHashMap<Box<str>, TypeId> = imports
        .iter()
        .map(|(name, exp)| (name.clone(), import_ty(&mut store, exp)))
        .collect();
    let local_ref = (!local_types.is_empty()).then_some(&local_types);
    let mut unsupported_count = 0u32;
    let mut cache = TypeEvalCache::new_dts(file_hash);
    let mut arena = ExportArena::default();

    let exports: Vec<(Box<str>, ExportedTy)> = hir
        .dts_exports
        .iter()
        .map(|exp| {
            let id = eval_type_expr_cached(
                &mut store,
                &exp.ty,
                &typedefs,
                &builtins,
                local_ref,
                None,
                false,
                0,
                &mut unsupported_count,
                &mut cache,
            );
            (
                exp.name.clone(),
                export_dts_ty_with_arena(&store, id, &mut arena),
            )
        })
        .collect();

    (exports, arena.nominals)
}

pub type JsDocImportSlice<'a> = &'a [(Box<str>, Option<Box<str>>, ExportedTy)];

pub fn infer_typedef_exports_with_nominals(
    hir: &HirUnit,
    imported_nominals: &[Arc<ExportedNominalDef>],
    jsdoc_imports: JsDocImportSlice<'_>,
    file_hash: u64,
) -> DtsExportsOutput {
    if hir.typedefs.is_empty() {
        return (Vec::new(), Vec::new());
    }
    let (mut store, builtins) = cached_universal_env();
    if !imported_nominals.is_empty() {
        import_nominal_arena(&mut store, imported_nominals);
    }
    let typedefs: TypeDefMap = hir
        .typedefs
        .iter()
        .map(|td| {
            (
                td.name.clone(),
                TypeDefEntry {
                    ty: td.ty.clone(),
                    templates: td.templates.clone(),
                },
            )
        })
        .collect();
    let jsdoc_vec = jsdoc_imports.to_vec();
    let jsdoc_ref = (!jsdoc_vec.is_empty()).then_some(&jsdoc_vec);
    let mut unsupported_count = 0u32;
    let mut cache = TypeEvalCache {
        file_hash,
        is_dts: false,
        ..TypeEvalCache::default()
    };
    let mut arena = ExportArena::default();

    let exports: Vec<(Box<str>, ExportedTy)> = hir
        .typedefs
        .iter()
        .map(|td| {
            let id = if td.templates.is_empty() {
                eval_type_expr_cached(
                    &mut store,
                    &lyze_hir::TypeExpr::Named {
                        name: td.name.clone(),
                        args: Vec::new(),
                    },
                    &typedefs,
                    &builtins,
                    None,
                    jsdoc_ref,
                    false,
                    0,
                    &mut unsupported_count,
                    &mut cache,
                )
            } else {
                let mut scoped = FxHashMap::default();
                for (i, tname) in td.templates.iter().enumerate() {
                    scoped.insert(
                        tname.clone(),
                        store.intern(crate::ty::Ty::TypeParam(i as u8)),
                    );
                }
                eval_type_expr_cached(
                    &mut store,
                    &td.ty,
                    &typedefs,
                    &builtins,
                    Some(&scoped),
                    jsdoc_ref,
                    false,
                    0,
                    &mut unsupported_count,
                    &mut cache,
                )
            };
            (
                td.name.clone(),
                export_ty_with_arena(&store, id, &mut arena),
            )
        })
        .collect();

    (exports, arena.nominals)
}
