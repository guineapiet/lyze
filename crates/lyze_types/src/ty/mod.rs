mod assign;
mod assign_fn;
mod assign_obj;
mod assign_structural;
mod disjoint;
mod export;
mod export_arena;
mod format;
mod import;
mod iter;
mod meet;
mod member;
mod nominal;
mod store;
mod subst;
mod taint;

pub(crate) use iter::{is_numeric_typed_array_name, typed_array_elem_ty_for_name};

pub use export::{
    ExportedCallableTy, ExportedFnSig, ExportedNamespace, ExportedNominalDef, ExportedObjectTy,
    ExportedParamTy, ExportedPropTy, ExportedTy, export_ty, export_ty_with_arena,
};
pub(crate) use export::{export_dts_ty_with_arena, export_ty_nominal_ref};
pub use export_arena::ExportArena;
pub use import::{import_nominal_arena, import_ty};
pub use member::MemberResolution;
pub(crate) use nominal::NominalContractMeta;
pub use store::TypeStore;

use std::sync::Arc;

use crate::domain::{BigIntDomain, NumDomain, StrDomain, SymbolDomain};
use crate::summary::ExportedFnSummary;

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct TypeId(pub u32);

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct NominalId(pub u32);

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum NominalOrigin {
    Stdlib,
    Module { file_hash: u64, def_idx: u32 },
    Namespace(u32),
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct NominalKey {
    pub origin: NominalOrigin,
    pub name: Box<str>,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum DynamicReason {
    UnannotatedParam,
    UnsupportedDts,
    ExternalUrl,
    OpenProperty,
    Unresolved,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ParamTy {
    pub name: Box<str>,
    pub ty: TypeId,
    pub optional: bool,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash, Default)]
pub enum ArityMode {
    #[default]
    Declared,
    PlainJs,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash, Default)]
pub enum FnCallKind {
    #[default]
    Function,
    NonConstructible,
    ClassCtor {
        is_abstract: bool,
    },
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct FnSig {
    pub params: Vec<ParamTy>,
    pub rest_param: Option<TypeId>,
    pub ret: TypeId,
    pub throws: Vec<TypeId>,
    pub ambient_throws: Vec<TypeId>,
    pub rejects: Vec<TypeId>,
    pub summary: Option<Arc<ExportedFnSummary>>,
    pub arity: ArityMode,
    pub call_kind: FnCallKind,
    pub this_ty: Option<TypeId>,
    pub returns_this: bool,
    pub type_predicate: Option<(u8, Option<TypeId>, bool)>,
    pub tp_base: u8,
    pub tp_count: u8,
}

impl FnSig {
    pub fn simple(params: Vec<ParamTy>, rest_param: Option<TypeId>, ret: TypeId) -> Self {
        Self {
            params,
            rest_param,
            ret,
            throws: Vec::new(),
            ambient_throws: Vec::new(),
            rejects: Vec::new(),
            summary: None,
            arity: ArityMode::Declared,
            call_kind: FnCallKind::Function,
            this_ty: None,
            returns_this: false,
            type_predicate: None,
            tp_base: 0,
            tp_count: 0,
        }
    }
}

#[derive(Copy, Clone, Debug, Default, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum PropVisibility {
    #[default]
    Public,
    JsDocPrivate,
    HardPrivate,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct PropTy {
    pub name: Box<str>,
    pub ty: TypeId,
    pub optional: bool,
    pub readonly: bool,
    pub visibility: PropVisibility,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ObjectTy {
    pub properties: Vec<PropTy>,
    pub string_index: Option<TypeId>,
    pub number_index: Option<TypeId>,
    pub nominal: Option<NominalId>,
    pub init_fields: Vec<(Box<str>, TypeId)>,
    pub open: bool,
    pub frozen: bool,
    pub null_proto: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct CallableTy {
    pub call_sigs: Vec<FnSig>,
    pub ctor_sigs: Vec<FnSig>,
    pub is_abstract_ctor: bool,
    pub static_props: Vec<PropTy>,
    pub prototype_ty: Option<TypeId>,
    pub nominal: Option<NominalId>,
    pub open: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Ty {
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
    Union(Vec<TypeId>),
    Object(ObjectTy),
    Callable(CallableTy),
    Array(TypeId),
    Tuple(Vec<TypeId>),
    Promise(TypeId),
    Map(TypeId, TypeId),
    Set(TypeId),
    TypeParam(u8),
}
