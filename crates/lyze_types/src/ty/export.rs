use crate::domain::{BigIntDomain, NumDomain, StrDomain, SymbolDomain};
use crate::summary::ExportedFnSummary;

use super::{DynamicReason, FnSig, ParamTy, PropTy, Ty, TypeId, TypeStore};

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
    pub summary: Option<Box<ExportedFnSummary>>,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ExportedPropTy {
    pub name: Box<str>,
    pub ty: ExportedTy,
    pub optional: bool,
    pub readonly: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ExportedObjectTy {
    pub properties: Vec<ExportedPropTy>,
    pub index_signature: Option<Box<ExportedTy>>,
    pub nominal_name: Option<Box<str>>,
    pub ctor_sig: Option<Box<ExportedFnSig>>,
    pub init_fields: Vec<(Box<str>, ExportedTy)>,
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
    Function(ExportedFnSig),
    Overloaded(Vec<ExportedFnSig>),
    Array(Box<ExportedTy>),
    Tuple(Vec<ExportedTy>),
    Promise(Box<ExportedTy>),
    Map(Box<ExportedTy>, Box<ExportedTy>),
    Set(Box<ExportedTy>),
}

const EXPORT_MAX_DEPTH: usize = 12;

pub fn export_ty(store: &TypeStore, id: TypeId) -> ExportedTy {
    export_ty_inner(store, id, 0)
}

fn export_ty_inner(store: &TypeStore, id: TypeId, depth: usize) -> ExportedTy {
    if depth >= EXPORT_MAX_DEPTH {
        return ExportedTy::Unknown;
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
                .map(|&m| export_ty_inner(store, m, depth + 1))
                .collect(),
        ),
        Ty::Object(obj) => ExportedTy::Object(ExportedObjectTy {
            properties: obj
                .properties
                .iter()
                .map(|p| ExportedPropTy {
                    name: p.name.clone(),
                    ty: export_ty_inner(store, p.ty, depth + 1),
                    optional: p.optional,
                    readonly: p.readonly,
                })
                .collect(),
            index_signature: obj
                .index_signature
                .map(|idx| Box::new(export_ty_inner(store, idx, depth + 1))),
            nominal_name: obj.nominal.map(|nom| Box::from(store.nominal_name(nom))),
            ctor_sig: obj
                .ctor_sig
                .as_deref()
                .map(|s| Box::new(export_fn_sig(store, s, depth + 1))),
            init_fields: obj
                .init_fields
                .iter()
                .map(|(k, v)| (k.clone(), export_ty_inner(store, *v, depth + 1)))
                .collect(),
            open: obj.open,
        }),
        Ty::Function(sig) => ExportedTy::Function(export_fn_sig(store, sig, depth + 1)),
        Ty::Overloaded(sigs) => ExportedTy::Overloaded(
            sigs.iter()
                .map(|s| export_fn_sig(store, s, depth + 1))
                .collect(),
        ),
        Ty::Array(e) => ExportedTy::Array(Box::new(export_ty_inner(store, *e, depth + 1))),
        Ty::Tuple(items) => ExportedTy::Tuple(
            items
                .iter()
                .map(|&i| export_ty_inner(store, i, depth + 1))
                .collect(),
        ),
        Ty::Promise(inner) => {
            ExportedTy::Promise(Box::new(export_ty_inner(store, *inner, depth + 1)))
        }
        Ty::Map(k, v) => ExportedTy::Map(
            Box::new(export_ty_inner(store, *k, depth + 1)),
            Box::new(export_ty_inner(store, *v, depth + 1)),
        ),
        Ty::Set(v) => ExportedTy::Set(Box::new(export_ty_inner(store, *v, depth + 1))),
        Ty::TypeParam(_) => ExportedTy::Dynamic(DynamicReason::Unresolved),
    }
}

fn export_fn_sig(store: &TypeStore, sig: &FnSig, depth: usize) -> ExportedFnSig {
    ExportedFnSig {
        params: sig
            .params
            .iter()
            .map(|p| ExportedParamTy {
                name: p.name.clone(),
                ty: export_ty_inner(store, p.ty, depth),
                optional: p.optional,
            })
            .collect(),
        rest_param: sig
            .rest_param
            .map(|r| Box::new(export_ty_inner(store, r, depth))),
        ret: Box::new(export_ty_inner(store, sig.ret, depth)),
        throws: sig
            .throws
            .iter()
            .map(|&t| export_ty_inner(store, t, depth))
            .collect(),
        rejects: sig
            .rejects
            .iter()
            .map(|&t| export_ty_inner(store, t, depth))
            .collect(),
        summary: sig.summary.clone(),
    }
}

pub fn import_ty(store: &mut TypeStore, ty: &ExportedTy) -> TypeId {
    match ty {
        ExportedTy::Number => TypeStore::NUMBER,
        ExportedTy::String => TypeStore::STRING,
        ExportedTy::Boolean => TypeStore::BOOLEAN,
        ExportedTy::BigInt => TypeStore::BIGINT,
        ExportedTy::Symbol => TypeStore::SYMBOL,
        ExportedTy::Null => TypeStore::NULL,
        ExportedTy::Undefined => TypeStore::UNDEFINED,
        ExportedTy::Void => TypeStore::VOID,
        ExportedTy::Never => TypeStore::NEVER,
        ExportedTy::Unknown => TypeStore::UNKNOWN,
        ExportedTy::Any => TypeStore::ANY,
        ExportedTy::Error => TypeStore::ERROR,
        ExportedTy::Dynamic(DynamicReason::UnannotatedParam) => TypeStore::DYNAMIC_PARAM,
        ExportedTy::Dynamic(DynamicReason::UnsupportedDts) => TypeStore::DYNAMIC_DTS,
        ExportedTy::Dynamic(DynamicReason::ExternalUrl) => TypeStore::DYNAMIC_EXTERNAL_URL,
        ExportedTy::Dynamic(DynamicReason::OpenProperty) => TypeStore::DYNAMIC_OPEN_PROP,
        ExportedTy::Dynamic(DynamicReason::Unresolved) => TypeStore::DYNAMIC_UNRESOLVED,
        ExportedTy::NumberLiteral(bits) => store.number_lit(*bits),
        ExportedTy::StringLiteral(s) => store.string_lit(s.clone()),
        ExportedTy::BoolLiteral(b) => store.bool_lit(*b),
        ExportedTy::RefinedNumber(nd) => store.refined_number(nd.clone()),
        ExportedTy::RefinedString(sd) => store.refined_string(sd.clone()),
        ExportedTy::RefinedBigInt(bd) => store.refined_bigint(bd.clone()),
        ExportedTy::RefinedSymbol(sd) => store.refined_symbol(sd.clone()),
        ExportedTy::Union(members) => {
            let ids: Vec<TypeId> = members.iter().map(|m| import_ty(store, m)).collect();
            store.union(ids)
        }
        ExportedTy::Object(obj) => {
            let properties = obj
                .properties
                .iter()
                .map(|p| PropTy {
                    name: p.name.clone(),
                    ty: import_ty(store, &p.ty),
                    optional: p.optional,
                    readonly: p.readonly,
                })
                .collect();
            let index_signature = obj.index_signature.as_deref().map(|i| import_ty(store, i));
            let nominal = obj.nominal_name.as_deref().map(|name| {
                store
                    .nominal_by_name(name)
                    .unwrap_or_else(|| store.new_nominal(name, None))
            });
            let ctor_sig = obj
                .ctor_sig
                .as_deref()
                .map(|s| Box::new(import_fn_sig(store, s)));
            let init_fields = obj
                .init_fields
                .iter()
                .map(|(k, v)| (k.clone(), import_ty(store, v)))
                .collect();
            let id = store.object_with_ctor_and_init(
                properties,
                index_signature,
                nominal,
                ctor_sig,
                init_fields,
            );
            if obj.open {
                store.set_object_open(id, true)
            } else {
                id
            }
        }
        ExportedTy::Function(sig) => {
            let imported = import_fn_sig(store, sig);
            store.intern(Ty::Function(imported))
        }
        ExportedTy::Overloaded(sigs) => {
            let imported: Vec<FnSig> = sigs.iter().map(|s| import_fn_sig(store, s)).collect();
            store.intern(Ty::Overloaded(imported))
        }
        ExportedTy::Array(e) => {
            let elem = import_ty(store, e);
            store.array(elem)
        }
        ExportedTy::Tuple(items) => {
            let ids: Vec<TypeId> = items.iter().map(|i| import_ty(store, i)).collect();
            store.intern(Ty::Tuple(ids))
        }
        ExportedTy::Promise(inner) => {
            let i = import_ty(store, inner);
            store.promise(i)
        }
        ExportedTy::Map(k, v) => {
            let ki = import_ty(store, k);
            let vi = import_ty(store, v);
            store.intern(Ty::Map(ki, vi))
        }
        ExportedTy::Set(v) => {
            let vi = import_ty(store, v);
            store.intern(Ty::Set(vi))
        }
    }
}

fn import_fn_sig(store: &mut TypeStore, sig: &ExportedFnSig) -> FnSig {
    FnSig {
        params: sig
            .params
            .iter()
            .map(|p| ParamTy {
                name: p.name.clone(),
                ty: import_ty(store, &p.ty),
                optional: p.optional,
            })
            .collect(),
        rest_param: sig.rest_param.as_deref().map(|r| import_ty(store, r)),
        ret: import_ty(store, &sig.ret),
        throws: sig.throws.iter().map(|t| import_ty(store, t)).collect(),
        rejects: sig.rejects.iter().map(|t| import_ty(store, t)).collect(),
        summary: sig.summary.clone(),
    }
}
