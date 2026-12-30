mod assign;
mod export;
mod format;
mod store;
mod subst;

pub use export::{
    ExportedFnSig, ExportedObjectTy, ExportedParamTy, ExportedPropTy, ExportedTy, export_ty,
    import_ty,
};
pub use store::TypeStore;

use crate::domain::{BigIntDomain, NumDomain, StrDomain, SymbolDomain};
use crate::summary::ExportedFnSummary;

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct TypeId(pub u32);

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct NominalId(pub u32);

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
    pub rejects: Vec<TypeId>,
    pub summary: Option<Box<ExportedFnSummary>>,
    pub arity: ArityMode,
    pub call_kind: FnCallKind,
    pub this_ty: Option<TypeId>,
}

impl FnSig {
    pub fn simple(params: Vec<ParamTy>, rest_param: Option<TypeId>, ret: TypeId) -> Self {
        Self {
            params,
            rest_param,
            ret,
            throws: Vec::new(),
            rejects: Vec::new(),
            summary: None,
            arity: ArityMode::Declared,
            call_kind: FnCallKind::Function,
            this_ty: None,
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
    pub index_signature: Option<TypeId>,
    pub nominal: Option<NominalId>,
    pub call_sig: Option<Box<FnSig>>,
    pub ctor_sig: Option<Box<FnSig>>,
    pub init_fields: Vec<(Box<str>, TypeId)>,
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
    Function(FnSig),
    Overloaded(Vec<FnSig>),
    Array(TypeId),
    Tuple(Vec<TypeId>),
    Promise(TypeId),
    Map(TypeId, TypeId),
    Set(TypeId),
    TypeParam(u8),
}
