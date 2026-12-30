use rustc_hash::FxHashMap;

use lyze_hir::{TypeExpr, TypeExprFnSig, TypeExprProp};

use crate::builtins::Builtins;
use crate::ty::{FnSig, ParamTy, PropTy, Ty, TypeId, TypeStore};

use super::{JsDocImportTable, eval_type_expr_full};

#[allow(clippy::too_many_arguments)]
pub(super) fn resolve_named_type(
    store: &mut TypeStore,
    name: &str,
    typedefs: &FxHashMap<Box<str>, TypeExpr>,
    builtins: &Builtins,
    local_types: Option<&FxHashMap<Box<str>, TypeId>>,
    jsdoc_imports: Option<&JsDocImportTable>,
    prefer_open_dom_collision: bool,
    depth: u8,
    unsupported_count: &mut u32,
) -> TypeId {
    if name == "Function" {
        return crate::stdlib_bridge::ensure_stdlib_nominal(store, "Function");
    }
    if let Some(locals) = local_types
        && let Some(&local_ty) = locals.get(name)
    {
        return local_ty;
    }
    if let Some(def) = typedefs.get(name) {
        let id = eval_type_expr_full(
            store,
            def,
            typedefs,
            builtins,
            local_types,
            jsdoc_imports,
            prefer_open_dom_collision,
            depth + 1,
            unsupported_count,
        );
        store.set_type_alias(id, name.into());
        return id;
    }
    if let Some(inst) = store.module_nominal_instance_by_name(name) {
        return inst;
    }
    if prefer_open_dom_collision && name == "Node" {
        return store.open_object(Vec::new(), None, None);
    }
    if let Some(&inst) = builtins.ctor_instances.get(name) {
        return inst;
    }
    if let Some(inst) = crate::stdlib_bridge::resolve_stdlib_type_name(store, name) {
        return inst;
    }
    TypeStore::DYNAMIC_DTS
}

#[allow(clippy::too_many_arguments)]
pub(super) fn eval_prop(
    store: &mut TypeStore,
    prop: &TypeExprProp,
    typedefs: &FxHashMap<Box<str>, TypeExpr>,
    builtins: &Builtins,
    local_types: Option<&FxHashMap<Box<str>, TypeId>>,
    jsdoc_imports: Option<&JsDocImportTable>,
    prefer_open_dom_collision: bool,
    depth: u8,
    unsupported_count: &mut u32,
) -> PropTy {
    let raw_ty = eval_type_expr_full(
        store,
        &prop.ty,
        typedefs,
        builtins,
        local_types,
        jsdoc_imports,
        prefer_open_dom_collision,
        depth,
        unsupported_count,
    );
    let ty = if prop.optional {
        store.union([raw_ty, TypeStore::UNDEFINED])
    } else {
        raw_ty
    };
    PropTy {
        name: prop.name.clone(),
        ty,
        optional: prop.optional,
        readonly: prop.readonly,
        visibility: crate::ty::PropVisibility::Public,
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn eval_fn_sig(
    store: &mut TypeStore,
    sig: &TypeExprFnSig,
    typedefs: &FxHashMap<Box<str>, TypeExpr>,
    builtins: &Builtins,
    local_types: Option<&FxHashMap<Box<str>, TypeId>>,
    jsdoc_imports: Option<&JsDocImportTable>,
    prefer_open_dom_collision: bool,
    depth: u8,
    unsupported_count: &mut u32,
) -> FnSig {
    let mut params = Vec::new();
    let mut rest_param = None;
    for p in &sig.params {
        let ty = eval_type_expr_full(
            store,
            &p.ty,
            typedefs,
            builtins,
            local_types,
            jsdoc_imports,
            prefer_open_dom_collision,
            depth,
            unsupported_count,
        );
        if p.is_rest {
            let elem = match store.get(ty) {
                Ty::Array(e) => *e,
                _ => ty,
            };
            rest_param = Some(elem);
        } else {
            params.push(ParamTy {
                name: p.name.clone(),
                ty,
                optional: p.optional,
            });
        }
    }
    let ret = eval_type_expr_full(
        store,
        &sig.ret,
        typedefs,
        builtins,
        local_types,
        jsdoc_imports,
        prefer_open_dom_collision,
        depth,
        unsupported_count,
    );
    let this_ty = sig.this_ty.as_deref().map(|t| {
        eval_type_expr_full(
            store,
            t,
            typedefs,
            builtins,
            local_types,
            jsdoc_imports,
            prefer_open_dom_collision,
            depth,
            unsupported_count,
        )
    });
    let mut fn_sig = FnSig::simple(params, rest_param, ret);
    fn_sig.this_ty = this_ty;
    fn_sig
}

pub(super) fn eval_keyof(store: &mut TypeStore, target: TypeId) -> TypeId {
    match store.get(target).clone() {
        Ty::Object(obj) => {
            if obj.properties.is_empty() {
                return if obj.string_index.is_some() {
                    TypeStore::STRING
                } else {
                    TypeStore::NEVER
                };
            }
            let keys: Vec<TypeId> = obj
                .properties
                .iter()
                .map(|p| store.string_lit(p.name.clone()))
                .collect();
            store.union(keys)
        }
        Ty::Any | Ty::Dynamic(_) => TypeStore::STRING,
        _ => TypeStore::NEVER,
    }
}

pub(super) fn eval_indexed_access(
    store: &mut TypeStore,
    obj_ty: TypeId,
    key_ty: TypeId,
    unsupported_count: &mut u32,
) -> TypeId {
    match (store.get(obj_ty).clone(), store.get(key_ty).clone()) {
        (Ty::Array(elem), Ty::Number | Ty::NumberLiteral(_)) => elem,
        (Ty::Object(obj), Ty::StringLiteral(key)) => {
            if let Some(prop) = obj.properties.iter().find(|p| p.name == key) {
                prop.ty
            } else if let Some(idx) = obj.string_index {
                idx
            } else {
                *unsupported_count = unsupported_count.saturating_add(1);
                TypeStore::DYNAMIC_DTS
            }
        }
        (Ty::Object(obj), Ty::Union(members)) => {
            let mut results = Vec::new();
            for m in members {
                results.push(eval_indexed_access(store, obj_ty, m, unsupported_count));
            }
            let _ = obj;
            store.union(results)
        }
        (Ty::Object(obj), Ty::String) => obj.string_index.unwrap_or_else(|| {
            *unsupported_count = unsupported_count.saturating_add(1);
            TypeStore::DYNAMIC_DTS
        }),
        _ => {
            *unsupported_count = unsupported_count.saturating_add(1);
            TypeStore::DYNAMIC_DTS
        }
    }
}

pub(super) fn transform_object_props(
    store: &mut TypeStore,
    ty: TypeId,
    f: impl Fn(PropTy) -> PropTy,
) -> TypeId {
    if let Ty::Object(obj) = store.get(ty).clone() {
        let props = obj.properties.into_iter().map(f).collect();
        store.object_full(props, obj.string_index, None)
    } else {
        ty
    }
}

pub(super) fn collect_string_keys(store: &TypeStore, ty: TypeId) -> Option<Vec<Box<str>>> {
    match store.get(ty) {
        Ty::StringLiteral(s) => Some(vec![s.clone()]),
        Ty::Union(members) => {
            let mut out = Vec::with_capacity(members.len());
            for &m in members {
                if let Ty::StringLiteral(s) = store.get(m) {
                    out.push(s.clone());
                } else {
                    return None;
                }
            }
            Some(out)
        }
        _ => None,
    }
}
