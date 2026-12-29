use lyze_syntax::TextSpan;

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct ScopeId(pub u32);

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct BindingId(pub u32);

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct RefId(pub u32);

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum ScopeKind {
    Root,
    Function,
    Block,
    Catch,
    For,
    Switch,
    Class,
    StaticBlock,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ScopeData {
    pub parent: Option<ScopeId>,
    pub kind: ScopeKind,
    pub is_strict: bool,
    pub fn_scope: ScopeId,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum BindingKind {
    Var,
    Let,
    Const,
    Function,
    Class,
    Param,
    Import,
    CatchParam,
}

impl BindingKind {
    #[inline]
    pub const fn is_lexical(self) -> bool {
        matches!(self, Self::Let | Self::Const | Self::Class | Self::Import)
    }

    #[inline]
    pub const fn has_tdz(self) -> bool {
        matches!(self, Self::Let | Self::Const | Self::Class)
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct BindingData {
    pub name: Box<str>,
    pub scope: ScopeId,
    pub kind: BindingKind,
    pub decl_order: u32,
    pub init_end_order: u32,
    pub exported: bool,
    pub is_read: bool,
    pub is_written: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ReferenceData {
    pub name: Box<str>,
    pub scope: ScopeId,
    pub resolved: Option<BindingId>,
    pub use_order: u32,
    pub in_typeof: bool,
    pub is_tdz: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Redeclaration {
    pub binding: BindingId,
    pub duplicate_index: u32,
    pub name: Box<str>,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct TopLevelDecl {
    pub name: Box<str>,
    pub kind: BindingKind,
    pub binding: BindingId,
}

#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct HirUnit {
    pub scopes: Vec<ScopeData>,
    pub bindings: Vec<BindingData>,
    pub references: Vec<ReferenceData>,
    pub redeclarations: Vec<Redeclaration>,
    pub top_level_decls: Vec<TopLevelDecl>,
    pub param_groups: Vec<Vec<BindingId>>,
    pub unreachable_count: u32,
    pub has_syntax_errors: bool,
    pub is_module: bool,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub struct RedeclarationSpan {
    pub duplicate: TextSpan,
    pub original: TextSpan,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct HirSourceMap {
    pub binding_spans: Vec<TextSpan>,
    pub reference_spans: Vec<TextSpan>,
    pub redeclaration_spans: Vec<RedeclarationSpan>,
    pub unreachable_spans: Vec<TextSpan>,
}
