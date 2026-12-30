use rustc_hash::FxHashMap;

use lyze_hir::{HirUnit, TypeExpr};

use crate::builtins::{Builtins, EnvKind, populate_builtins};
use crate::ty::{ExportedTy, PropTy, Ty, TypeId, TypeStore, export_ty, import_ty};

mod nominal;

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

#[allow(clippy::too_many_arguments)]
pub(crate) fn eval_type_expr(
    store: &mut TypeStore,
    expr: &TypeExpr,
    typedefs: &TypeDefMap,
    builtins: &Builtins,
    local_types: Option<&FxHashMap<Box<str>, TypeId>>,
    depth: u8,
    unsupported_count: &mut u32,
) -> TypeId {
    eval_type_expr_with_mode(
        store,
        expr,
        typedefs,
        builtins,
        local_types,
        false,
        depth,
        unsupported_count,
    )
}

pub(crate) type JsDocImportTable = Vec<(Box<str>, Option<Box<str>>, ExportedTy)>;

#[allow(clippy::too_many_arguments)]
pub(crate) fn eval_type_expr_with_mode(
    store: &mut TypeStore,
    expr: &TypeExpr,
    typedefs: &TypeDefMap,
    builtins: &Builtins,
    local_types: Option<&FxHashMap<Box<str>, TypeId>>,
    prefer_open_dom_collision: bool,
    depth: u8,
    unsupported_count: &mut u32,
) -> TypeId {
    eval_type_expr_full(
        store,
        expr,
        typedefs,
        builtins,
        local_types,
        None,
        prefer_open_dom_collision,
        depth,
        unsupported_count,
    )
}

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
    if depth >= MAX_TYPE_EVAL_DEPTH {
        *unsupported_count = unsupported_count.saturating_add(1);
        return TypeStore::DYNAMIC_DTS;
    }

    let mode = prefer_open_dom_collision;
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
            let e = eval_type_expr_full(
                store,
                elem,
                typedefs,
                builtins,
                local_types,
                jsdoc_imports,
                mode,
                depth + 1,
                unsupported_count,
            );
            store.array(e)
        }
        TypeExpr::Tuple(items) => {
            let ids = items
                .iter()
                .map(|i| {
                    eval_type_expr_full(
                        store,
                        i,
                        typedefs,
                        builtins,
                        local_types,
                        jsdoc_imports,
                        mode,
                        depth + 1,
                        unsupported_count,
                    )
                })
                .collect();
            store.intern(Ty::Tuple(ids))
        }
        TypeExpr::Promise(inner) => {
            let i = eval_type_expr_full(
                store,
                inner,
                typedefs,
                builtins,
                local_types,
                jsdoc_imports,
                mode,
                depth + 1,
                unsupported_count,
            );
            store.promise(i)
        }
        TypeExpr::Map(k, v) => {
            let ki = eval_type_expr_with_mode(
                store,
                k,
                typedefs,
                builtins,
                local_types,
                mode,
                depth + 1,
                unsupported_count,
            );
            let vi = eval_type_expr_with_mode(
                store,
                v,
                typedefs,
                builtins,
                local_types,
                mode,
                depth + 1,
                unsupported_count,
            );
            store.intern(Ty::Map(ki, vi))
        }
        TypeExpr::Set(v) => {
            let vi = eval_type_expr_with_mode(
                store,
                v,
                typedefs,
                builtins,
                local_types,
                mode,
                depth + 1,
                unsupported_count,
            );
            store.intern(Ty::Set(vi))
        }
        TypeExpr::Record(_, v) => {
            let vi = eval_type_expr_with_mode(
                store,
                v,
                typedefs,
                builtins,
                local_types,
                mode,
                depth + 1,
                unsupported_count,
            );
            store.object_full(Vec::new(), Some(vi), None)
        }
        TypeExpr::Partial(inner) => {
            let t = eval_type_expr_with_mode(
                store,
                inner,
                typedefs,
                builtins,
                local_types,
                mode,
                depth + 1,
                unsupported_count,
            );
            transform_object_props(store, t, |p| PropTy {
                optional: true,
                ..p
            })
        }
        TypeExpr::Required(inner) => {
            let t = eval_type_expr_with_mode(
                store,
                inner,
                typedefs,
                builtins,
                local_types,
                mode,
                depth + 1,
                unsupported_count,
            );
            transform_object_props(store, t, |p| PropTy {
                optional: false,
                ..p
            })
        }
        TypeExpr::Readonly(inner) => {
            let t = eval_type_expr_with_mode(
                store,
                inner,
                typedefs,
                builtins,
                local_types,
                mode,
                depth + 1,
                unsupported_count,
            );
            transform_object_props(store, t, |p| PropTy {
                readonly: true,
                ..p
            })
        }
        TypeExpr::Pick(target, keys) => {
            let t = eval_type_expr_with_mode(
                store,
                target,
                typedefs,
                builtins,
                local_types,
                mode,
                depth + 1,
                unsupported_count,
            );
            let k = eval_type_expr_with_mode(
                store,
                keys,
                typedefs,
                builtins,
                local_types,
                mode,
                depth + 1,
                unsupported_count,
            );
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
            let t = eval_type_expr_with_mode(
                store,
                target,
                typedefs,
                builtins,
                local_types,
                mode,
                depth + 1,
                unsupported_count,
            );
            let k = eval_type_expr_with_mode(
                store,
                keys,
                typedefs,
                builtins,
                local_types,
                mode,
                depth + 1,
                unsupported_count,
            );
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
                .map(|i| {
                    eval_type_expr_full(
                        store,
                        i,
                        typedefs,
                        builtins,
                        local_types,
                        jsdoc_imports,
                        mode,
                        depth + 1,
                        unsupported_count,
                    )
                })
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
                let id = eval_type_expr_full(
                    store,
                    item,
                    typedefs,
                    builtins,
                    local_types,
                    jsdoc_imports,
                    mode,
                    depth + 1,
                    unsupported_count,
                );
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
                    )
                })
                .collect();
            let idx = index_sig.as_deref().map(|i| {
                eval_type_expr_full(
                    store,
                    i,
                    typedefs,
                    builtins,
                    local_types,
                    jsdoc_imports,
                    mode,
                    depth + 1,
                    unsupported_count,
                )
            });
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
                    )
                })
                .collect();
            store.overloaded(fn_sigs)
        }
        TypeExpr::KeyOf(inner) => {
            let t = eval_type_expr_with_mode(
                store,
                inner,
                typedefs,
                builtins,
                local_types,
                mode,
                depth + 1,
                unsupported_count,
            );
            eval_keyof(store, t)
        }
        TypeExpr::IndexedAccess(obj_expr, key_expr) => {
            let obj_ty = eval_type_expr_with_mode(
                store,
                obj_expr,
                typedefs,
                builtins,
                local_types,
                mode,
                depth + 1,
                unsupported_count,
            );
            let key_ty = eval_type_expr_with_mode(
                store,
                key_expr,
                typedefs,
                builtins,
                local_types,
                mode,
                depth + 1,
                unsupported_count,
            );
            eval_indexed_access(store, obj_ty, key_ty, unsupported_count)
        }
        TypeExpr::Named { name, args } => {
            match name.as_ref() {
                "NoInfer" => {
                    if let Some(first) = args.first() {
                        return eval_type_expr_full(
                            store,
                            first,
                            typedefs,
                            builtins,
                            local_types,
                            jsdoc_imports,
                            mode,
                            depth + 1,
                            unsupported_count,
                        );
                    }
                    return TypeStore::UNKNOWN;
                }
                "Iterable" => {
                    let elem = args.first().map_or(TypeStore::UNKNOWN, |a| {
                        eval_type_expr_full(
                            store,
                            a,
                            typedefs,
                            builtins,
                            local_types,
                            jsdoc_imports,
                            mode,
                            depth + 1,
                            unsupported_count,
                        )
                    });
                    return store.make_iterable(elem);
                }
                "Iterator" => {
                    let elem = args.first().map_or(TypeStore::UNKNOWN, |a| {
                        eval_type_expr_full(
                            store,
                            a,
                            typedefs,
                            builtins,
                            local_types,
                            jsdoc_imports,
                            mode,
                            depth + 1,
                            unsupported_count,
                        )
                    });
                    return store.make_iterator(elem);
                }
                "IterableIterator" | "Generator" => {
                    let elem = args.first().map_or(TypeStore::UNKNOWN, |a| {
                        eval_type_expr_full(
                            store,
                            a,
                            typedefs,
                            builtins,
                            local_types,
                            jsdoc_imports,
                            mode,
                            depth + 1,
                            unsupported_count,
                        )
                    });
                    return store.make_iterable_iterator(elem);
                }
                "AsyncIterable" => {
                    let elem = args.first().map_or(TypeStore::UNKNOWN, |a| {
                        eval_type_expr_full(
                            store,
                            a,
                            typedefs,
                            builtins,
                            local_types,
                            jsdoc_imports,
                            mode,
                            depth + 1,
                            unsupported_count,
                        )
                    });
                    return store.make_async_iterable(elem);
                }
                "AsyncIterableIterator" | "AsyncGenerator" => {
                    let elem = args.first().map_or(TypeStore::UNKNOWN, |a| {
                        eval_type_expr_full(
                            store,
                            a,
                            typedefs,
                            builtins,
                            local_types,
                            jsdoc_imports,
                            mode,
                            depth + 1,
                            unsupported_count,
                        )
                    });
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
            ..
        } => {
            if let Some(imports) = jsdoc_imports
                && let Some((_, _, exp)) = imports
                    .iter()
                    .find(|(s, q, _)| s == specifier && q == qualifier)
            {
                return import_ty(store, exp);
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

pub fn infer_dts_exports(hir: &HirUnit) -> Vec<(Box<str>, ExportedTy)> {
    infer_dts_exports_with_imports(hir, &[])
}

pub fn infer_dts_exports_with_imports(
    hir: &HirUnit,
    imports: &[(Box<str>, ExportedTy)],
) -> Vec<(Box<str>, ExportedTy)> {
    let mut store = TypeStore::new();
    let builtins = populate_builtins(&mut store, EnvKind::Universal);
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

    hir.dts_exports
        .iter()
        .map(|exp| {
            let id = eval_type_expr(
                &mut store,
                &exp.ty,
                &typedefs,
                &builtins,
                local_ref,
                0,
                &mut unsupported_count,
            );
            (exp.name.clone(), export_ty(&store, id))
        })
        .collect()
}
