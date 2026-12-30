use std::collections::HashMap;

use lyze_hir::{HirUnit, TypeExpr, TypeExprFnSig, TypeExprProp};

use crate::builtins::{Builtins, EnvKind, populate_builtins};
use crate::ty::{ExportedTy, FnSig, ParamTy, PropTy, Ty, TypeId, TypeStore, export_ty};

const MAX_TYPE_EVAL_DEPTH: u8 = 16;

pub(crate) fn eval_type_expr(
    store: &mut TypeStore,
    expr: &TypeExpr,
    typedefs: &HashMap<Box<str>, TypeExpr>,
    builtins: &Builtins,
    depth: u8,
    unsupported_count: &mut u32,
) -> TypeId {
    if depth >= MAX_TYPE_EVAL_DEPTH {
        *unsupported_count = unsupported_count.saturating_add(1);
        return TypeStore::DYNAMIC_DTS;
    }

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
            let e = eval_type_expr(
                store,
                elem,
                typedefs,
                builtins,
                depth + 1,
                unsupported_count,
            );
            store.array(e)
        }
        TypeExpr::Tuple(items) => {
            let ids = items
                .iter()
                .map(|i| eval_type_expr(store, i, typedefs, builtins, depth + 1, unsupported_count))
                .collect();
            store.intern(Ty::Tuple(ids))
        }
        TypeExpr::Promise(inner) => {
            let i = eval_type_expr(
                store,
                inner,
                typedefs,
                builtins,
                depth + 1,
                unsupported_count,
            );
            store.promise(i)
        }
        TypeExpr::Map(k, v) => {
            let ki = eval_type_expr(store, k, typedefs, builtins, depth + 1, unsupported_count);
            let vi = eval_type_expr(store, v, typedefs, builtins, depth + 1, unsupported_count);
            store.intern(Ty::Map(ki, vi))
        }
        TypeExpr::Set(v) => {
            let vi = eval_type_expr(store, v, typedefs, builtins, depth + 1, unsupported_count);
            store.intern(Ty::Set(vi))
        }
        TypeExpr::Record(_, v) => {
            let vi = eval_type_expr(store, v, typedefs, builtins, depth + 1, unsupported_count);
            store.object_full(Vec::new(), Some(vi), None)
        }
        TypeExpr::Partial(inner) => {
            let t = eval_type_expr(
                store,
                inner,
                typedefs,
                builtins,
                depth + 1,
                unsupported_count,
            );
            transform_object_props(store, t, |p| PropTy {
                optional: true,
                ..p
            })
        }
        TypeExpr::Required(inner) => {
            let t = eval_type_expr(
                store,
                inner,
                typedefs,
                builtins,
                depth + 1,
                unsupported_count,
            );
            transform_object_props(store, t, |p| PropTy {
                optional: false,
                ..p
            })
        }
        TypeExpr::Readonly(inner) => {
            let t = eval_type_expr(
                store,
                inner,
                typedefs,
                builtins,
                depth + 1,
                unsupported_count,
            );
            transform_object_props(store, t, |p| PropTy {
                readonly: true,
                ..p
            })
        }
        TypeExpr::Pick(target, keys) => {
            let t = eval_type_expr(
                store,
                target,
                typedefs,
                builtins,
                depth + 1,
                unsupported_count,
            );
            let k = eval_type_expr(
                store,
                keys,
                typedefs,
                builtins,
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
            let t = eval_type_expr(
                store,
                target,
                typedefs,
                builtins,
                depth + 1,
                unsupported_count,
            );
            let k = eval_type_expr(
                store,
                keys,
                typedefs,
                builtins,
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
                store.object_full(props, obj.index_signature, None)
            } else {
                *unsupported_count = unsupported_count.saturating_add(1);
                TypeStore::DYNAMIC_DTS
            }
        }
        TypeExpr::Union(items) => {
            let ids: Vec<TypeId> = items
                .iter()
                .map(|i| eval_type_expr(store, i, typedefs, builtins, depth + 1, unsupported_count))
                .collect();
            store.union(ids)
        }
        TypeExpr::Intersection(items) => {
            let mut props: Vec<PropTy> = Vec::new();
            let mut index_sig: Option<TypeId> = None;
            let mut all_objects = true;
            let mut primitive: Option<TypeId> = None;
            let mut last = TypeStore::ANY;
            for item in items {
                let id = eval_type_expr(
                    store,
                    item,
                    typedefs,
                    builtins,
                    depth + 1,
                    unsupported_count,
                );
                last = id;
                if let Ty::Object(obj) = store.get(id).clone() {
                    for p in obj.properties {
                        if let Some(existing) = props.iter_mut().find(|ep| ep.name == p.name) {
                            *existing = p;
                        } else {
                            props.push(p);
                        }
                    }
                    if obj.index_signature.is_some() {
                        index_sig = obj.index_signature;
                    }
                } else {
                    all_objects = false;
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
            if all_objects {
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
            let evaluated = props
                .iter()
                .map(|p| eval_prop(store, p, typedefs, builtins, depth + 1, unsupported_count))
                .collect();
            let idx = index_sig.as_deref().map(|i| {
                eval_type_expr(store, i, typedefs, builtins, depth + 1, unsupported_count)
            });
            let ctor = ctor_sig.as_deref().map(|s| {
                Box::new(eval_fn_sig(
                    store,
                    s,
                    typedefs,
                    builtins,
                    depth + 1,
                    unsupported_count,
                ))
            });
            store.object_with_ctor(evaluated, idx, None, ctor)
        }
        TypeExpr::Function(sig) => {
            let fn_sig = eval_fn_sig(store, sig, typedefs, builtins, depth + 1, unsupported_count);
            store.intern(Ty::Function(fn_sig))
        }
        TypeExpr::Overloaded(sigs) => {
            let fn_sigs = sigs
                .iter()
                .map(|s| eval_fn_sig(store, s, typedefs, builtins, depth + 1, unsupported_count))
                .collect();
            store.intern(Ty::Overloaded(fn_sigs))
        }
        TypeExpr::KeyOf(inner) => {
            let t = eval_type_expr(
                store,
                inner,
                typedefs,
                builtins,
                depth + 1,
                unsupported_count,
            );
            eval_keyof(store, t)
        }
        TypeExpr::IndexedAccess(obj_expr, key_expr) => {
            let obj_ty = eval_type_expr(
                store,
                obj_expr,
                typedefs,
                builtins,
                depth + 1,
                unsupported_count,
            );
            let key_ty = eval_type_expr(
                store,
                key_expr,
                typedefs,
                builtins,
                depth + 1,
                unsupported_count,
            );
            eval_indexed_access(store, obj_ty, key_ty, unsupported_count)
        }
        TypeExpr::Named { name, args: _ } => {
            if &**name == "Function" {
                return store.intern(Ty::Function(FnSig::simple(
                    vec![],
                    Some(TypeStore::ANY),
                    TypeStore::ANY,
                )));
            }
            if let Some(def) = typedefs.get(name) {
                return eval_type_expr(
                    store,
                    def,
                    typedefs,
                    builtins,
                    depth + 1,
                    unsupported_count,
                );
            }
            if let Some(nom) = store.nominal_by_name(name)
                && let Some(inst) = store.nominal_instance_ty(nom)
            {
                return inst;
            }
            if let Some(&global_ty) = builtins.globals.get(name) {
                return global_ty;
            }
            TypeStore::DYNAMIC_DTS
        }
        TypeExpr::UnsupportedDts => {
            *unsupported_count = unsupported_count.saturating_add(1);
            TypeStore::DYNAMIC_DTS
        }
    }
}

fn eval_prop(
    store: &mut TypeStore,
    prop: &TypeExprProp,
    typedefs: &HashMap<Box<str>, TypeExpr>,
    builtins: &Builtins,
    depth: u8,
    unsupported_count: &mut u32,
) -> PropTy {
    let raw_ty = eval_type_expr(
        store,
        &prop.ty,
        typedefs,
        builtins,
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

fn eval_fn_sig(
    store: &mut TypeStore,
    sig: &TypeExprFnSig,
    typedefs: &HashMap<Box<str>, TypeExpr>,
    builtins: &Builtins,
    depth: u8,
    unsupported_count: &mut u32,
) -> FnSig {
    let mut params = Vec::new();
    let mut rest_param = None;
    for p in &sig.params {
        let ty = eval_type_expr(store, &p.ty, typedefs, builtins, depth, unsupported_count);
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
    let ret = eval_type_expr(
        store,
        &sig.ret,
        typedefs,
        builtins,
        depth,
        unsupported_count,
    );
    FnSig::simple(params, rest_param, ret)
}

fn eval_keyof(store: &mut TypeStore, target: TypeId) -> TypeId {
    match store.get(target).clone() {
        Ty::Object(obj) => {
            if obj.properties.is_empty() {
                return if obj.index_signature.is_some() {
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

fn eval_indexed_access(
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
            } else if let Some(idx) = obj.index_signature {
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
        (Ty::Object(obj), Ty::String) => obj.index_signature.unwrap_or_else(|| {
            *unsupported_count = unsupported_count.saturating_add(1);
            TypeStore::DYNAMIC_DTS
        }),
        _ => {
            *unsupported_count = unsupported_count.saturating_add(1);
            TypeStore::DYNAMIC_DTS
        }
    }
}

fn transform_object_props(
    store: &mut TypeStore,
    ty: TypeId,
    f: impl Fn(PropTy) -> PropTy,
) -> TypeId {
    if let Ty::Object(obj) = store.get(ty).clone() {
        let props = obj.properties.into_iter().map(f).collect();
        store.object_full(props, obj.index_signature, None)
    } else {
        ty
    }
}

fn collect_string_keys(store: &TypeStore, ty: TypeId) -> Option<Vec<Box<str>>> {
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

pub fn infer_dts_exports(hir: &HirUnit) -> Vec<(Box<str>, ExportedTy)> {
    let mut store = TypeStore::new();
    let builtins = populate_builtins(&mut store, EnvKind::Universal);
    let typedefs: HashMap<Box<str>, TypeExpr> = hir
        .typedefs
        .iter()
        .map(|td| (td.name.clone(), td.ty.clone()))
        .collect();
    let mut unsupported_count = 0u32;

    hir.dts_exports
        .iter()
        .map(|exp| {
            let id = eval_type_expr(
                &mut store,
                &exp.ty,
                &typedefs,
                &builtins,
                0,
                &mut unsupported_count,
            );
            (exp.name.clone(), export_ty(&store, id))
        })
        .collect()
}
