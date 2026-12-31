use std::sync::Arc;

use rustc_hash::FxHashMap;

use crate::domain::{BigIntDomain, NumDomain, StrDomain, SymbolDomain};
use crate::summary::ExportedFnSummary;

pub type ExportedNamespace = Arc<[(Box<str>, Arc<ExportedTy>)]>;

use super::{
    ArityMode, DynamicReason, FnCallKind, FnSig, NominalId, NominalKey, NominalOrigin, PropTy,
    PropVisibility, Ty, TypeId, TypeStore,
};

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ExportedParamTy {
    pub name: Box<str>,
    pub ty: ExportedTy,
    pub optional: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ExportedFnSig {
    pub params: Vec<ExportedParamTy>,
    pub rest_param: Option<Box<ExportedTy>>,
    pub ret: Box<ExportedTy>,
    pub throws: Vec<ExportedTy>,
    pub rejects: Vec<ExportedTy>,
    pub summary: Option<Arc<ExportedFnSummary>>,
    pub arity: ArityMode,
    pub call_kind: FnCallKind,
    pub this_ty: Option<Box<ExportedTy>>,
    pub returns_this: bool,
    pub type_predicate: Option<(u8, Option<Box<ExportedTy>>, bool)>,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ExportedPropTy {
    pub name: Box<str>,
    pub ty: ExportedTy,
    pub optional: bool,
    pub readonly: bool,
    pub visibility: PropVisibility,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ExportedNominalDef {
    pub key: NominalKey,
    pub parent: Option<NominalKey>,
    pub properties: Vec<ExportedPropTy>,
    pub string_index: Option<Box<ExportedTy>>,
    pub number_index: Option<Box<ExportedTy>>,
    pub open: bool,
    pub strict_closed: bool,
    pub init_fields: Vec<(Box<str>, ExportedTy)>,
    pub param_truthy_non_null_fields: Vec<(u8, Box<str>)>,
    pub super_type_args: Vec<ExportedTy>,
    pub alias_ty: Option<Box<ExportedTy>>,
    pub abstract_methods: Vec<Box<str>>,
    pub explicit_void_methods: Vec<Box<str>>,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ExportedObjectTy {
    pub properties: Vec<ExportedPropTy>,
    pub string_index: Option<Box<ExportedTy>>,
    pub number_index: Option<Box<ExportedTy>>,
    pub nominal: Option<NominalKey>,
    pub init_fields: Vec<(Box<str>, ExportedTy)>,
    pub open: bool,
    pub frozen: bool,
    pub null_proto: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ExportedCallableTy {
    pub call_sigs: Vec<ExportedFnSig>,
    pub ctor_sigs: Vec<ExportedFnSig>,
    pub is_abstract_ctor: bool,
    pub static_props: Vec<ExportedPropTy>,
    pub prototype_ty: Option<Box<ExportedTy>>,
    pub nominal: Option<NominalKey>,
    pub open: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum ExportedTy {
    Number,
    String,
    Boolean,
    BigInt,
    Symbol,
    Null,
    Undefined,
    Void,
    Never,
    Unknown,
    Any,
    Error,
    Dynamic(DynamicReason),
    NumberLiteral(u64),
    StringLiteral(Box<str>),
    BoolLiteral(bool),
    RefinedNumber(NumDomain),
    RefinedString(StrDomain),
    RefinedBigInt(BigIntDomain),
    RefinedSymbol(SymbolDomain),
    Union(Vec<ExportedTy>),
    Object(ExportedObjectTy),
    Callable(ExportedCallableTy),
    Nominal(NominalKey),
    Array(Box<ExportedTy>),
    Tuple(Vec<ExportedTy>),
    Promise(Box<ExportedTy>),
    Map(Box<ExportedTy>, Box<ExportedTy>),
    Set(Box<ExportedTy>),
    TypeParam(u8),
    Namespace(ExportedNamespace),
}

#[derive(Clone, Debug, Default)]
pub struct ExportArena {
    pub nominals: Vec<std::sync::Arc<ExportedNominalDef>>,
    seen: FxHashMap<NominalKey, usize>,
}

const EXPORT_MAX_DEPTH: usize = 6;

pub fn export_ty(store: &TypeStore, id: TypeId) -> ExportedTy {
    let mut seen_nominals = Vec::new();
    export_ty_inline(store, id, 0, &mut seen_nominals, None)
}

pub fn export_ty_with_arena(store: &TypeStore, id: TypeId, arena: &mut ExportArena) -> ExportedTy {
    let mut seen_nominals = Vec::new();
    export_ty_inline(store, id, 0, &mut seen_nominals, Some(arena))
}

pub(crate) fn export_ty_nominal_ref(store: &TypeStore, id: TypeId) -> ExportedTy {
    export_ty_shallow(store, id, 0)
}

fn export_ty_shallow(store: &TypeStore, id: TypeId, depth: usize) -> ExportedTy {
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

fn export_nominal_into_arena(store: &TypeStore, nom: NominalId, arena: &mut ExportArena) {
    let key = store.nominal_key(nom).clone();
    if matches!(key.origin, NominalOrigin::Stdlib) || arena.seen.contains_key(&key) {
        return;
    }
    if let Some(pending) = store.take_pending_nominal(nom) {
        let slot = arena.nominals.len();
        arena.seen.insert(key, slot);
        arena.nominals.push(std::sync::Arc::clone(pending));
        return;
    }
    let slot = arena.nominals.len();
    arena.seen.insert(key.clone(), slot);
    arena.nominals.push(std::sync::Arc::new(ExportedNominalDef {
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
    arena.nominals[slot] = std::sync::Arc::new(ExportedNominalDef {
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

fn export_ty_inline(
    store: &TypeStore,
    id: TypeId,
    depth: usize,
    seen_nominals: &mut Vec<NominalId>,
    mut arena: Option<&mut ExportArena>,
) -> ExportedTy {
    if depth >= EXPORT_MAX_DEPTH {
        return ExportedTy::Dynamic(DynamicReason::Unresolved);
    }
    match store.get(id) {
        Ty::Number => ExportedTy::Number,
        Ty::String => ExportedTy::String,
        Ty::Boolean => ExportedTy::Boolean,
        Ty::BigInt => ExportedTy::BigInt,
        Ty::Symbol => ExportedTy::Symbol,
        Ty::Null => ExportedTy::Null,
        Ty::Undefined => ExportedTy::Undefined,
        Ty::Void => ExportedTy::Void,
        Ty::Never => ExportedTy::Never,
        Ty::Unknown => ExportedTy::Unknown,
        Ty::Any => ExportedTy::Any,
        Ty::Error => ExportedTy::Error,
        Ty::Dynamic(r) => ExportedTy::Dynamic(*r),
        Ty::NumberLiteral(bits) => ExportedTy::NumberLiteral(*bits),
        Ty::StringLiteral(s) => ExportedTy::StringLiteral(s.clone()),
        Ty::BoolLiteral(b) => ExportedTy::BoolLiteral(*b),
        Ty::RefinedNumber(nd) => ExportedTy::RefinedNumber(nd.clone()),
        Ty::RefinedString(sd) => ExportedTy::RefinedString(sd.clone()),
        Ty::RefinedBigInt(bd) => ExportedTy::RefinedBigInt(bd.clone()),
        Ty::RefinedSymbol(sd) => ExportedTy::RefinedSymbol(sd.clone()),
        Ty::Union(members) => ExportedTy::Union(
            members
                .iter()
                .map(|&m| {
                    export_ty_inline(store, m, depth + 1, seen_nominals, arena.as_deref_mut())
                })
                .collect(),
        ),
        Ty::Object(obj) => {
            if let Some(nom) = obj.nominal {
                if let Some(ns_exports) = store.lazy_namespace_exports(nom) {
                    return ExportedTy::Namespace(Arc::clone(ns_exports));
                }
                let key = store.nominal_key(nom).clone();
                if matches!(key.origin, NominalOrigin::Stdlib) {
                    if !obj.properties.is_empty()
                        && let Some(canon_ty) = store.nominal_instance_ty(nom)
                        && let Ty::Object(canon_obj) = store.get(canon_ty)
                        && obj.properties.len() > canon_obj.properties.len()
                    {
                        let mut extra_props = Vec::new();
                        for p in &obj.properties {
                            let is_canon = canon_obj.properties.iter().any(|cp| cp.name == p.name);
                            if !is_canon {
                                extra_props.push(p);
                            }
                        }
                        if !extra_props.is_empty() && extra_props.len() <= 16 {
                            return ExportedTy::Object(ExportedObjectTy {
                                properties: extra_props
                                    .into_iter()
                                    .map(|p| ExportedPropTy {
                                        name: p.name.clone(),
                                        ty: export_ty_shallow(store, p.ty, depth + 1),
                                        optional: p.optional,
                                        readonly: p.readonly,
                                        visibility: p.visibility,
                                    })
                                    .collect(),
                                string_index: None,
                                number_index: None,
                                nominal: Some(key),
                                init_fields: Vec::new(),
                                open: obj.open,
                                frozen: obj.frozen,
                                null_proto: obj.null_proto,
                            });
                        }
                    }
                    return ExportedTy::Nominal(key);
                }
                let canon_ty_opt = store.nominal_instance_ty(nom);
                let canon_has_tparams =
                    canon_ty_opt.is_some_and(|ct| store.contains_type_param(ct));
                let is_canon_inst = canon_ty_opt.is_some_and(|ct| {
                    ct == id
                        || !canon_has_tparams
                        || matches!(
                            store.get(ct),
                            Ty::Object(co)
                                if co.properties == obj.properties
                                    && co.string_index == obj.string_index
                                    && co.number_index == obj.number_index
                        )
                });
                if (is_canon_inst || depth >= 2)
                    && let Some(a) = arena.as_deref_mut()
                {
                    export_nominal_into_arena(store, nom, a);
                    if !canon_has_tparams
                        && let Some(canon_ty) = canon_ty_opt
                        && let Ty::Object(canon_obj) = store.get(canon_ty)
                    {
                        let mut extra_props = Vec::new();
                        for p in &obj.properties {
                            let same_as_canon = canon_obj
                                .properties
                                .iter()
                                .any(|cp| cp.name == p.name && cp.ty == p.ty);
                            if !same_as_canon {
                                extra_props.push(p);
                            }
                        }
                        if !extra_props.is_empty() {
                            let slot = a.seen[&key];
                            for p in extra_props {
                                if !a.nominals[slot]
                                    .properties
                                    .iter()
                                    .any(|ep| ep.name == p.name)
                                {
                                    let ty = export_ty_inline(
                                        store,
                                        p.ty,
                                        depth + 1,
                                        seen_nominals,
                                        Some(a),
                                    );
                                    std::sync::Arc::make_mut(&mut a.nominals[slot])
                                        .properties
                                        .push(ExportedPropTy {
                                            name: p.name.clone(),
                                            ty,
                                            optional: p.optional,
                                            readonly: p.readonly,
                                            visibility: p.visibility,
                                        });
                                }
                            }
                        }
                    }
                    return ExportedTy::Nominal(key);
                }
                if seen_nominals.contains(&nom) {
                    return ExportedTy::Object(ExportedObjectTy {
                        properties: Vec::new(),
                        string_index: None,
                        number_index: None,
                        nominal: Some(key),
                        init_fields: Vec::new(),
                        open: obj.open,
                        frozen: obj.frozen,
                        null_proto: obj.null_proto,
                    });
                }
            }
            let mut merged_props: Vec<PropTy> = obj.properties.clone();
            if let Some(nom) = obj.nominal {
                if let Some(canon_ty) = store.nominal_instance_ty(nom)
                    && let Ty::Object(canon_obj) = store.get(canon_ty)
                    && canon_obj.properties.len() > merged_props.len()
                {
                    for cp in &canon_obj.properties {
                        if !merged_props.iter().any(|p| p.name == cp.name) {
                            merged_props.push(cp.clone());
                        }
                    }
                }
                seen_nominals.push(nom);
                let out = ExportedTy::Object(ExportedObjectTy {
                    properties: merged_props
                        .iter()
                        .map(|p| ExportedPropTy {
                            name: p.name.clone(),
                            ty: export_ty_inline(
                                store,
                                p.ty,
                                depth + 1,
                                seen_nominals,
                                arena.as_deref_mut(),
                            ),
                            optional: p.optional,
                            readonly: p.readonly,
                            visibility: p.visibility,
                        })
                        .collect(),
                    string_index: obj.string_index.map(|idx| {
                        Box::new(export_ty_inline(
                            store,
                            idx,
                            depth + 1,
                            seen_nominals,
                            arena.as_deref_mut(),
                        ))
                    }),
                    number_index: obj.number_index.map(|idx| {
                        Box::new(export_ty_inline(
                            store,
                            idx,
                            depth + 1,
                            seen_nominals,
                            arena.as_deref_mut(),
                        ))
                    }),
                    nominal: obj.nominal.map(|nom| store.nominal_key(nom).clone()),
                    init_fields: obj
                        .init_fields
                        .iter()
                        .map(|(k, v)| {
                            (
                                k.clone(),
                                export_ty_inline(
                                    store,
                                    *v,
                                    depth + 1,
                                    seen_nominals,
                                    arena.as_deref_mut(),
                                ),
                            )
                        })
                        .collect(),
                    open: obj.open,
                    frozen: obj.frozen,
                    null_proto: obj.null_proto,
                });
                seen_nominals.pop();
                return out;
            }
            ExportedTy::Object(ExportedObjectTy {
                properties: merged_props
                    .iter()
                    .map(|p| ExportedPropTy {
                        name: p.name.clone(),
                        ty: export_ty_inline(
                            store,
                            p.ty,
                            depth + 1,
                            seen_nominals,
                            arena.as_deref_mut(),
                        ),
                        optional: p.optional,
                        readonly: p.readonly,
                        visibility: p.visibility,
                    })
                    .collect(),
                string_index: obj.string_index.map(|idx| {
                    Box::new(export_ty_inline(
                        store,
                        idx,
                        depth + 1,
                        seen_nominals,
                        arena.as_deref_mut(),
                    ))
                }),
                number_index: obj.number_index.map(|idx| {
                    Box::new(export_ty_inline(
                        store,
                        idx,
                        depth + 1,
                        seen_nominals,
                        arena.as_deref_mut(),
                    ))
                }),
                nominal: obj.nominal.map(|nom| store.nominal_key(nom).clone()),
                init_fields: obj
                    .init_fields
                    .iter()
                    .map(|(k, v)| {
                        (
                            k.clone(),
                            export_ty_inline(
                                store,
                                *v,
                                depth + 1,
                                seen_nominals,
                                arena.as_deref_mut(),
                            ),
                        )
                    })
                    .collect(),
                open: obj.open,
                frozen: obj.frozen,
                null_proto: obj.null_proto,
            })
        }
        Ty::Callable(c) => {
            let mut pushed = false;
            if let Some(nom) = c.nominal
                && let Some(a) = arena.as_deref_mut()
            {
                export_nominal_into_arena(store, nom, a);
                if seen_nominals.contains(&nom) {
                    return ExportedTy::Nominal(store.nominal_key(nom).clone());
                }
                seen_nominals.push(nom);
                pushed = true;
            }
            let out = ExportedTy::Callable(ExportedCallableTy {
                call_sigs: c
                    .call_sigs
                    .iter()
                    .map(|s| {
                        export_fn_sig(store, s, depth + 1, seen_nominals, arena.as_deref_mut())
                    })
                    .collect(),
                ctor_sigs: c
                    .ctor_sigs
                    .iter()
                    .map(|s| {
                        export_fn_sig(store, s, depth + 1, seen_nominals, arena.as_deref_mut())
                    })
                    .collect(),
                is_abstract_ctor: c.is_abstract_ctor,
                static_props: c
                    .static_props
                    .iter()
                    .map(|p| ExportedPropTy {
                        name: p.name.clone(),
                        ty: export_ty_inline(
                            store,
                            p.ty,
                            depth + 1,
                            seen_nominals,
                            arena.as_deref_mut(),
                        ),
                        optional: p.optional,
                        readonly: p.readonly,
                        visibility: p.visibility,
                    })
                    .collect(),
                prototype_ty: c.prototype_ty.map(|t| {
                    Box::new(export_ty_inline(
                        store,
                        t,
                        depth + 1,
                        seen_nominals,
                        arena.as_deref_mut(),
                    ))
                }),
                nominal: c.nominal.map(|nom| store.nominal_key(nom).clone()),
                open: c.open,
            });
            if pushed {
                seen_nominals.pop();
            }
            out
        }
        Ty::Array(e) => ExportedTy::Array(Box::new(export_ty_inline(
            store,
            *e,
            depth + 1,
            seen_nominals,
            arena,
        ))),
        Ty::Tuple(items) => ExportedTy::Tuple(
            items
                .iter()
                .map(|&i| {
                    export_ty_inline(store, i, depth + 1, seen_nominals, arena.as_deref_mut())
                })
                .collect(),
        ),
        Ty::Promise(inner) => ExportedTy::Promise(Box::new(export_ty_inline(
            store,
            *inner,
            depth + 1,
            seen_nominals,
            arena,
        ))),
        Ty::Map(k, v) => ExportedTy::Map(
            Box::new(export_ty_inline(
                store,
                *k,
                depth + 1,
                seen_nominals,
                arena.as_deref_mut(),
            )),
            Box::new(export_ty_inline(store, *v, depth + 1, seen_nominals, arena)),
        ),
        Ty::Set(v) => ExportedTy::Set(Box::new(export_ty_inline(
            store,
            *v,
            depth + 1,
            seen_nominals,
            arena,
        ))),
        Ty::TypeParam(i) => ExportedTy::TypeParam(*i),
    }
}

fn export_fn_sig(
    store: &TypeStore,
    sig: &FnSig,
    depth: usize,
    seen_nominals: &mut Vec<NominalId>,
    mut arena: Option<&mut ExportArena>,
) -> ExportedFnSig {
    ExportedFnSig {
        params: sig
            .params
            .iter()
            .map(|p| ExportedParamTy {
                name: p.name.clone(),
                ty: export_ty_inline(store, p.ty, depth, seen_nominals, arena.as_deref_mut()),
                optional: p.optional,
            })
            .collect(),
        rest_param: sig.rest_param.map(|r| {
            Box::new(export_ty_inline(
                store,
                r,
                depth,
                seen_nominals,
                arena.as_deref_mut(),
            ))
        }),
        ret: Box::new(export_ty_inline(
            store,
            sig.ret,
            depth,
            seen_nominals,
            arena.as_deref_mut(),
        )),
        throws: sig
            .throws
            .iter()
            .map(|&t| export_ty_inline(store, t, depth, seen_nominals, arena.as_deref_mut()))
            .collect(),
        rejects: sig
            .rejects
            .iter()
            .map(|&t| export_ty_inline(store, t, depth, seen_nominals, arena.as_deref_mut()))
            .collect(),
        summary: sig.summary.clone(),
        arity: sig.arity,
        call_kind: sig.call_kind,
        this_ty: sig.this_ty.map(|t| {
            Box::new(export_ty_inline(
                store,
                t,
                depth,
                seen_nominals,
                arena.as_deref_mut(),
            ))
        }),
        returns_this: sig.returns_this,
        type_predicate: sig.type_predicate.map(|(idx, ty, asserts)| {
            (
                idx,
                ty.map(|t| Box::new(export_ty_inline(store, t, depth, seen_nominals, arena))),
                asserts,
            )
        }),
    }
}
