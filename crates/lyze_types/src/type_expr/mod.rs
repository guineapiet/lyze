use rustc_hash::FxHashMap;

use lyze_hir::TypeExpr;

use crate::builtins::Builtins;
use crate::ty::{ExportedTy, PropTy, Ty, TypeId, TypeStore, import_ty};

mod dts_eval;
mod nominal;

use dts_eval::TypeEvalCache;
pub use dts_eval::{
    DtsExportsOutput, JsDocImportSlice, infer_dts_exports, infer_dts_exports_with_imports,
    infer_dts_exports_with_imports_and_nominals, infer_typedef_exports_with_nominals,
};
use nominal::{
    collect_string_keys, eval_fn_sig, eval_indexed_access, eval_keyof, eval_prop,
    resolve_named_type, transform_object_props,
};

const MAX_TYPE_EVAL_DEPTH: u8 = 16;

#[derive(Clone, Debug)]
pub(crate) struct TypeDefEntry {
    pub(crate) ty: TypeExpr,
    pub(crate) templates: Vec<Box<str>>,
}

pub(crate) type TypeDefMap = FxHashMap<Box<str>, TypeDefEntry>;

pub(crate) type JsDocImportTable = Vec<(Box<str>, Option<Box<str>>, ExportedTy)>;

#[allow(clippy::too_many_arguments)]
pub(crate) fn eval_type_expr_full(
    store: &mut TypeStore,
    expr: &TypeExpr,
    typedefs: &TypeDefMap,
    builtins: &Builtins,
    local_types: Option<&FxHashMap<Box<str>, TypeId>>,
    jsdoc_imports: Option<&JsDocImportTable>,
    prefer_open_dom_collision: bool,
    depth: u8,
    unsupported_count: &mut u32,
) -> TypeId {
    let mut cache = TypeEvalCache::default();
    eval_type_expr_cached(
        store,
        expr,
        typedefs,
        builtins,
        local_types,
        jsdoc_imports,
        prefer_open_dom_collision,
        depth,
        unsupported_count,
        &mut cache,
    )
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn eval_type_expr_cached(
    store: &mut TypeStore,
    expr: &TypeExpr,
    typedefs: &TypeDefMap,
    builtins: &Builtins,
    local_types: Option<&FxHashMap<Box<str>, TypeId>>,
    jsdoc_imports: Option<&JsDocImportTable>,
    prefer_open_dom_collision: bool,
    depth: u8,
    unsupported_count: &mut u32,
    cache: &mut TypeEvalCache,
) -> TypeId {
    cache.steps = cache.steps.saturating_add(1);
    if cache.steps > dts_eval::MAX_TYPE_EVAL_STEPS {
        *unsupported_count = unsupported_count.saturating_add(1);
        return TypeStore::DYNAMIC_DTS;
    }
    if depth >= MAX_TYPE_EVAL_DEPTH {
        *unsupported_count = unsupported_count.saturating_add(1);
        return TypeStore::DYNAMIC_DTS;
    }

    let mode = prefer_open_dom_collision;
    let rec = |store: &mut TypeStore,
               sub: &TypeExpr,
               unsupported_count: &mut u32,
               cache: &mut TypeEvalCache| {
        eval_type_expr_cached(
            store,
            sub,
            typedefs,
            builtins,
            local_types,
            jsdoc_imports,
            mode,
            depth + 1,
            unsupported_count,
            cache,
        )
    };
    match expr {
        TypeExpr::Number => TypeStore::NUMBER,
        TypeExpr::String => TypeStore::STRING,
        TypeExpr::Boolean => TypeStore::BOOLEAN,
        TypeExpr::BigInt => TypeStore::BIGINT,
        TypeExpr::Symbol => TypeStore::SYMBOL,
        TypeExpr::Null => TypeStore::NULL,
        TypeExpr::Undefined => TypeStore::UNDEFINED,
        TypeExpr::Void => TypeStore::VOID,
        TypeExpr::Never => TypeStore::NEVER,
        TypeExpr::Unknown => TypeStore::UNKNOWN,
        TypeExpr::Any => TypeStore::ANY,
        TypeExpr::ObjectKind => store.open_object(Vec::new(), None, None),
        TypeExpr::StringLit(s) => store.string_lit(s.clone()),
        TypeExpr::NumberLit(bits) => store.number_lit(*bits),
        TypeExpr::BoolLit(b) => store.bool_lit(*b),
        TypeExpr::Array(elem) => {
            let e = rec(store, elem, unsupported_count, cache);
            store.array(e)
        }
        TypeExpr::Tuple(items) => {
            let ids = items
                .iter()
                .map(|i| rec(store, i, unsupported_count, cache))
                .collect();
            store.intern(Ty::Tuple(ids))
        }
        TypeExpr::Promise(inner) => {
            let i = rec(store, inner, unsupported_count, cache);
            store.promise(i)
        }
        TypeExpr::Map(k, v) => {
            let ki = rec(store, k, unsupported_count, cache);
            let vi = rec(store, v, unsupported_count, cache);
            store.intern(Ty::Map(ki, vi))
        }
        TypeExpr::Set(v) => {
            let vi = rec(store, v, unsupported_count, cache);
            store.intern(Ty::Set(vi))
        }
        TypeExpr::Record(_, v) => {
            let vi = rec(store, v, unsupported_count, cache);
            store.object_full(Vec::new(), Some(vi), None)
        }
        TypeExpr::Partial(inner) => {
            let t = rec(store, inner, unsupported_count, cache);
            transform_object_props(store, t, |p| PropTy {
                optional: true,
                ..p
            })
        }
        TypeExpr::Required(inner) => {
            let t = rec(store, inner, unsupported_count, cache);
            transform_object_props(store, t, |p| PropTy {
                optional: false,
                ..p
            })
        }
        TypeExpr::Readonly(inner) => {
            let t = rec(store, inner, unsupported_count, cache);
            if let Ty::Array(elem) = store.get(t).clone() {
                store.readonly_array(elem)
            } else {
                transform_object_props(store, t, |p| PropTy {
                    readonly: true,
                    ..p
                })
            }
        }
        TypeExpr::Pick(target, keys) => {
            let t = rec(store, target, unsupported_count, cache);
            let k = rec(store, keys, unsupported_count, cache);
            let names = collect_string_keys(store, k);
            if let Some(names) = names
                && let Ty::Object(obj) = store.get(t).clone()
            {
                let props = obj
                    .properties
                    .into_iter()
                    .filter(|p| names.iter().any(|n| n == &p.name))
                    .collect();
                store.object_full(props, None, None)
            } else {
                *unsupported_count = unsupported_count.saturating_add(1);
                TypeStore::DYNAMIC_DTS
            }
        }
        TypeExpr::Omit(target, keys) => {
            let t = rec(store, target, unsupported_count, cache);
            let k = rec(store, keys, unsupported_count, cache);
            let names = collect_string_keys(store, k);
            if let Some(names) = names
                && let Ty::Object(obj) = store.get(t).clone()
            {
                let props = obj
                    .properties
                    .into_iter()
                    .filter(|p| !names.iter().any(|n| n == &p.name))
                    .collect();
                store.object_full(props, obj.string_index, None)
            } else {
                *unsupported_count = unsupported_count.saturating_add(1);
                TypeStore::DYNAMIC_DTS
            }
        }
        TypeExpr::Union(items) => {
            let ids: Vec<TypeId> = items
                .iter()
                .map(|i| rec(store, i, unsupported_count, cache))
                .collect();
            store.union(ids)
        }
        TypeExpr::Intersection(items) => {
            let mut props: Vec<PropTy> = Vec::new();
            let mut index_sig: Option<TypeId> = None;
            let mut call_sigs = Vec::new();
            let mut ctor_sigs = Vec::new();
            let mut has_callable = false;
            let mut is_abstract_ctor = false;
            let mut prototype_ty: Option<TypeId> = None;
            let mut nominal = None;
            let mut all_obj_or_callable = true;
            let mut primitive: Option<TypeId> = None;
            let mut last = TypeStore::ANY;
            for item in items {
                let id = rec(store, item, unsupported_count, cache);
                last = id;
                match store.get(id).clone() {
                    Ty::Object(obj) => {
                        for p in obj.properties {
                            if let Some(existing) = props.iter_mut().find(|ep| ep.name == p.name) {
                                *existing = p;
                            } else {
                                props.push(p);
                            }
                        }
                        if obj.string_index.is_some() {
                            index_sig = obj.string_index;
                        }
                        if nominal.is_none() {
                            nominal = obj.nominal;
                        }
                    }
                    Ty::Callable(c) => {
                        has_callable = true;
                        for s in c.call_sigs {
                            if !call_sigs.contains(&s) {
                                call_sigs.push(s);
                            }
                        }
                        for s in c.ctor_sigs {
                            if !ctor_sigs.contains(&s) {
                                ctor_sigs.push(s);
                            }
                        }
                        is_abstract_ctor = is_abstract_ctor || c.is_abstract_ctor;
                        for p in c.static_props {
                            if let Some(existing) = props.iter_mut().find(|ep| ep.name == p.name) {
                                *existing = p;
                            } else {
                                props.push(p);
                            }
                        }
                        if prototype_ty.is_none() {
                            prototype_ty = c.prototype_ty;
                        }
                        if nominal.is_none() {
                            nominal = c.nominal;
                        }
                    }
                    _ => {
                        all_obj_or_callable = false;
                        if matches!(
                            store.get(id),
                            Ty::String
                                | Ty::Number
                                | Ty::Boolean
                                | Ty::BigInt
                                | Ty::Symbol
                                | Ty::StringLiteral(_)
                                | Ty::NumberLiteral(_)
                                | Ty::BoolLiteral(_)
                        ) && primitive.is_none()
                        {
                            primitive = Some(id);
                        }
                    }
                }
            }
            if has_callable && all_obj_or_callable {
                store.callable(crate::ty::CallableTy {
                    call_sigs,
                    ctor_sigs,
                    is_abstract_ctor,
                    static_props: props,
                    prototype_ty,
                    nominal,
                    open: false,
                })
            } else if all_obj_or_callable {
                store.object_full(props, index_sig, None)
            } else if let Some(prim) = primitive {
                prim
            } else {
                last
            }
        }
        TypeExpr::Object {
            props,
            index_sig,
            ctor_sig,
        } => {
            let evaluated: Vec<PropTy> = props
                .iter()
                .map(|p| {
                    eval_prop(
                        store,
                        p,
                        typedefs,
                        builtins,
                        local_types,
                        jsdoc_imports,
                        mode,
                        depth + 1,
                        unsupported_count,
                        cache,
                    )
                })
                .collect();
            let idx = index_sig
                .as_deref()
                .map(|i| rec(store, i, unsupported_count, cache));
            if let Some(s) = ctor_sig.as_deref() {
                let ctor = eval_fn_sig(
                    store,
                    s,
                    typedefs,
                    builtins,
                    local_types,
                    jsdoc_imports,
                    mode,
                    depth + 1,
                    unsupported_count,
                    cache,
                );
                let proto = idx.map(|i| store.object_full(Vec::new(), Some(i), None));
                store.callable(crate::ty::CallableTy {
                    call_sigs: Vec::new(),
                    ctor_sigs: vec![ctor],
                    is_abstract_ctor: false,
                    static_props: evaluated,
                    prototype_ty: proto,
                    nominal: None,
                    open: false,
                })
            } else {
                store.object_full(evaluated, idx, None)
            }
        }
        TypeExpr::Function(sig) => {
            let fn_sig = eval_fn_sig(
                store,
                sig,
                typedefs,
                builtins,
                local_types,
                jsdoc_imports,
                mode,
                depth + 1,
                unsupported_count,
                cache,
            );
            store.function(fn_sig)
        }
        TypeExpr::Overloaded(sigs) => {
            let fn_sigs = sigs
                .iter()
                .map(|s| {
                    eval_fn_sig(
                        store,
                        s,
                        typedefs,
                        builtins,
                        local_types,
                        jsdoc_imports,
                        mode,
                        depth + 1,
                        unsupported_count,
                        cache,
                    )
                })
                .collect();
            store.overloaded(fn_sigs)
        }
        TypeExpr::KeyOf(inner) => {
            let t = rec(store, inner, unsupported_count, cache);
            eval_keyof(store, t)
        }
        TypeExpr::IndexedAccess(obj_expr, key_expr) => {
            let obj_ty = rec(store, obj_expr, unsupported_count, cache);
            let key_ty = rec(store, key_expr, unsupported_count, cache);
            eval_indexed_access(store, obj_ty, key_ty, unsupported_count)
        }
        TypeExpr::Named { name, args } => {
            let elem_or_unknown = |store: &mut TypeStore,
                                   args: &[TypeExpr],
                                   unsupported_count: &mut u32,
                                   cache: &mut TypeEvalCache| {
                args.first().map_or(TypeStore::UNKNOWN, |a| {
                    rec(store, a, unsupported_count, cache)
                })
            };
            match name.as_ref() {
                "NoInfer" => return elem_or_unknown(store, args, unsupported_count, cache),
                "ReadonlyArray" => {
                    let elem = elem_or_unknown(store, args, unsupported_count, cache);
                    return store.readonly_array(elem);
                }
                "ReadonlyMap" => {
                    let k = args.first().map_or(TypeStore::UNKNOWN, |a| {
                        rec(store, a, unsupported_count, cache)
                    });
                    let v = args.get(1).map_or(TypeStore::UNKNOWN, |a| {
                        rec(store, a, unsupported_count, cache)
                    });
                    return store.intern(Ty::Map(k, v));
                }
                "ReadonlySet" => {
                    let elem = elem_or_unknown(store, args, unsupported_count, cache);
                    return store.intern(Ty::Set(elem));
                }
                "ReturnType" => {
                    let f = elem_or_unknown(store, args, unsupported_count, cache);
                    return match store.get(f) {
                        Ty::Callable(c) => c
                            .call_sigs
                            .last()
                            .map(|s| s.ret)
                            .unwrap_or(TypeStore::UNKNOWN),
                        Ty::Any | Ty::Dynamic(_) => f,
                        _ => TypeStore::UNKNOWN,
                    };
                }
                "Parameters" => {
                    let f = elem_or_unknown(store, args, unsupported_count, cache);
                    return match store.get(f).clone() {
                        Ty::Callable(c) => {
                            if let Some(s) = c.call_sigs.last() {
                                let params: Vec<TypeId> = s.params.iter().map(|p| p.ty).collect();
                                store.intern(Ty::Tuple(params))
                            } else {
                                store.intern(Ty::Tuple(Vec::new()))
                            }
                        }
                        Ty::Any | Ty::Dynamic(_) => store.array(f),
                        _ => store.array(TypeStore::UNKNOWN),
                    };
                }
                "Awaited" => {
                    let t = elem_or_unknown(store, args, unsupported_count, cache);
                    return store.awaited(t);
                }
                "NonNullable" => {
                    let t = elem_or_unknown(store, args, unsupported_count, cache);
                    return store.remove_nullish(t);
                }
                "Iterable" => {
                    let elem = elem_or_unknown(store, args, unsupported_count, cache);
                    return store.make_iterable(elem);
                }
                "Iterator" => {
                    let elem = elem_or_unknown(store, args, unsupported_count, cache);
                    return store.make_iterator(elem);
                }
                "IterableIterator" | "Generator" => {
                    let elem = elem_or_unknown(store, args, unsupported_count, cache);
                    return store.make_iterable_iterator(elem);
                }
                "AsyncIterable" => {
                    let elem = elem_or_unknown(store, args, unsupported_count, cache);
                    return store.make_async_iterable(elem);
                }
                "AsyncIterableIterator" | "AsyncGenerator" => {
                    let elem = elem_or_unknown(store, args, unsupported_count, cache);
                    return store.make_async_iterable_iterator(elem);
                }
                _ => {}
            }
            resolve_named_type(
                store,
                name,
                args,
                typedefs,
                builtins,
                local_types,
                jsdoc_imports,
                mode,
                depth,
                unsupported_count,
                cache,
            )
        }
        TypeExpr::TypePredicate { asserts, .. } => {
            if *asserts {
                TypeStore::VOID
            } else {
                TypeStore::BOOLEAN
            }
        }
        TypeExpr::Import {
            specifier,
            qualifier,
            args,
        } => {
            if let Some(imports) = jsdoc_imports
                && let Some((_, _, exp)) = imports
                    .iter()
                    .find(|(s, q, _)| s == specifier && q == qualifier)
            {
                let base = import_ty(store, exp);
                if !args.is_empty() {
                    let hydrated = match store.get(base) {
                        Ty::Object(o) => o
                            .nominal
                            .and_then(|n| {
                                store
                                    .hydrate_nominal(n)
                                    .or_else(|| store.nominal_instance_ty(n))
                            })
                            .unwrap_or(base),
                        _ => base,
                    };
                    if store.contains_type_param(hydrated) {
                        let subst: Vec<Option<TypeId>> = args
                            .iter()
                            .map(|a| Some(rec(store, a, unsupported_count, cache)))
                            .collect();
                        return store.substitute_type_params(hydrated, &subst);
                    }
                }
                return base;
            }
            *unsupported_count = unsupported_count.saturating_add(1);
            TypeStore::DYNAMIC_DTS
        }
        TypeExpr::UnsupportedDts => {
            *unsupported_count = unsupported_count.saturating_add(1);
            TypeStore::DYNAMIC_DTS
        }
    }
}
