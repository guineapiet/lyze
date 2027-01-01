#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum StdlibPack {
    Es = 0,
    Dom = 1,
    Node = 2,
    NodeCjs = 3,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub struct DefLoc {
    pub file_idx: u16,
    pub start: u32,
    pub end: u32,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StdlibType {
    String,
    Number,
    Boolean,
    BigInt,
    Symbol,
    Any,
    Unknown,
    Void,
    Never,
    Null,
    Undefined,
    This,
    StringLit(u32),
    NumberLit(u64),
    BoolLit(bool),
    Named(u32),
    NamedArgs(u32, Vec<StdlibType>),
    Array(Box<StdlibType>),
    Tuple(Vec<StdlibType>),
    Promise(Box<StdlibType>),
    Map(Box<StdlibType>, Box<StdlibType>),
    Set(Box<StdlibType>),
    Union(Vec<StdlibType>),
    Fn(StdlibFnSig),
    Overloaded(Vec<StdlibFnSig>),
    Object(Vec<StdlibProp>),
    CtorObject {
        props: Vec<StdlibProp>,
        call_sigs: Vec<StdlibFnSig>,
        ctor_sigs: Vec<StdlibFnSig>,
    },
    IndexRecord(Box<StdlibType>),
    KeyOf(Box<StdlibType>),
    TypeParam(u8),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StdlibProp {
    pub name: u32,
    pub ty: StdlibType,
    pub optional: bool,
    pub readonly: bool,
    pub doc: Option<u32>,
    pub def: Option<DefLoc>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StdlibParam {
    pub name: u32,
    pub ty: StdlibType,
    pub optional: bool,
    pub is_rest: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StdlibFnSig {
    pub params: Vec<StdlibParam>,
    pub ret: Box<StdlibType>,
    pub type_predicate: Option<(u8, Option<Box<StdlibType>>, bool)>,
    pub throws: Vec<u32>,
    pub ambient_throws: Vec<u32>,
    pub rejects: Vec<u32>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StdlibMember {
    pub name: u32,
    pub ty: StdlibType,
    pub optional: bool,
    pub readonly: bool,
    pub doc: Option<u32>,
    pub def: Option<DefLoc>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StdlibInterface {
    pub name: u32,
    pub pack: StdlibPack,
    pub type_param_count: u8,
    pub type_param_defaults: Vec<StdlibType>,
    pub extends: Vec<u32>,
    pub members: Vec<StdlibMember>,
    pub call_sigs: Vec<StdlibFnSig>,
    pub ctor_sigs: Vec<StdlibFnSig>,
    pub string_index_sig: Option<StdlibType>,
    pub number_index_sig: Option<StdlibType>,
    pub doc: Option<u32>,
    pub def: Option<DefLoc>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StdlibGlobal {
    pub name: u32,
    pub pack: StdlibPack,
    pub ty: StdlibType,
    pub ctor_instance: Option<u32>,
    pub doc: Option<u32>,
    pub def: Option<DefLoc>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StdlibAlias {
    pub name: u32,
    pub pack: StdlibPack,
    pub type_param_count: u8,
    pub ty: StdlibType,
    pub doc: Option<u32>,
    pub def: Option<DefLoc>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StdlibModule {
    pub name: u32,
    pub bare_allowed: bool,
    pub exports: Vec<StdlibProp>,
    pub default_ty: Option<StdlibType>,
    pub doc: Option<u32>,
    pub def: Option<DefLoc>,
}

#[derive(Clone, Debug, Default)]
pub struct StdlibIndex {
    pub version_hash: u64,
    pub strings: Vec<Box<str>>,
    pub files: Vec<Box<str>>,
    pub interfaces: Vec<StdlibInterface>,
    pub globals: Vec<StdlibGlobal>,
    pub aliases: Vec<StdlibAlias>,
    pub modules: Vec<StdlibModule>,
}

#[derive(Clone, Debug, Default)]
pub struct StdlibSourceFile {
    pub name: Box<str>,
    pub bytes: Vec<u8>,
}

#[derive(Clone, Debug, Default)]
pub struct StdlibSourceBundle {
    pub version_hash: u64,
    pub files: Vec<StdlibSourceFile>,
}
