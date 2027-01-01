use std::collections::{BTreeMap, HashMap};
use std::sync::{Arc, OnceLock, RwLock};

use lyze_stdlib::StdlibRegistry;

use crate::stdlib_bridge::{convert_stdlib_type, ensure_stdlib_nominal};
use crate::ty::{
    ExportedNamespace, ExportedTy, FnSig, ParamTy, PropTy, TypeId, TypeStore, export_ty,
};

pub fn is_node_builtin_specifier(spec: &str) -> bool {
    StdlibRegistry::global()
        .has_node_module_spec(spec)
        .is_some()
}

pub fn node_builtin_exports(spec: &str) -> Option<ExportedNamespace> {
    let reg = StdlibRegistry::global();
    let canonical = reg.has_node_module_spec(spec)?;
    static CACHE: OnceLock<RwLock<HashMap<Box<str>, Option<ExportedNamespace>>>> = OnceLock::new();
    let cache = CACHE.get_or_init(|| RwLock::new(HashMap::new()));
    if let Ok(guard) = cache.read()
        && let Some(cached) = guard.get(canonical)
    {
        return cached.clone();
    }
    let built = build_node_module_exports(canonical);
    if let Ok(mut guard) = cache.write() {
        guard.insert(canonical.into(), built.clone());
    }
    built
}

fn build_node_module_exports(canonical: &str) -> Option<ExportedNamespace> {
    let reg = StdlibRegistry::global();
    let module = reg.lookup_module(canonical)?;
    let mut store = TypeStore::new();
    let mut map: BTreeMap<Box<str>, Arc<ExportedTy>> = BTreeMap::new();
    let mut props = Vec::with_capacity(module.exports.len());
    for exp in &module.exports {
        let name = reg.str_at(exp.name);
        let ty = convert_stdlib_type(&mut store, &exp.ty, 0);
        let ty = if exp.optional {
            store.union([ty, TypeStore::UNDEFINED])
        } else {
            ty
        };
        props.push(PropTy {
            name: name.into(),
            ty,
            optional: exp.optional,
            readonly: exp.readonly,
            visibility: crate::ty::PropVisibility::Public,
        });
        map.insert(name.into(), Arc::new(export_ty(&store, ty)));
    }
    let default_ty = match &module.default_ty {
        Some(dt) => convert_stdlib_type(&mut store, dt, 0),
        None => {
            if props.is_empty() {
                TypeStore::DYNAMIC_UNRESOLVED
            } else {
                store.object(props)
            }
        }
    };
    let exported_default: ExportedTy = export_ty(&store, default_ty);
    map.entry("default".into())
        .or_insert_with(|| Arc::new(exported_default));
    Some(map.into_iter().collect::<Vec<_>>().into())
}

pub(crate) fn build_buffer_instance_ty(store: &mut TypeStore) -> TypeId {
    if let Some(inst) = ensure_stdlib_nominal_opt(store, "Buffer") {
        return inst;
    }
    let uint8_ty = ensure_stdlib_nominal(store, "Uint8Array");
    let num = TypeStore::NUMBER;
    let str_ = TypeStore::STRING;
    let bool_ = TypeStore::BOOLEAN;
    let p = |name: &str, ty: TypeId, optional: bool| ParamTy {
        name: name.into(),
        ty,
        optional,
    };
    let pr = |name: &str, ty: TypeId| PropTy {
        name: name.into(),
        ty,
        optional: false,
        readonly: false,
        visibility: crate::ty::PropVisibility::Public,
    };
    let to_str_fn = store.function(FnSig::simple(
        vec![
            p("encoding", str_, true),
            p("start", num, true),
            p("end", num, true),
        ],
        None,
        str_,
    ));
    let equals_fn = store.function(FnSig::simple(
        vec![p("other", uint8_ty, false)],
        None,
        bool_,
    ));
    store.object(vec![
        pr("length", num),
        pr("toString", to_str_fn),
        pr("equals", equals_fn),
    ])
}

fn ensure_stdlib_nominal_opt(store: &mut TypeStore, name: &str) -> Option<TypeId> {
    if StdlibRegistry::global().lookup_interface(name).is_some() {
        Some(ensure_stdlib_nominal(store, name))
    } else {
        None
    }
}
