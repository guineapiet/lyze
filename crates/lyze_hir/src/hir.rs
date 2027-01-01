use lyze_syntax::{DtsExport, JsDocInfo, TextSpan, TypeDefDecl};

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct ScopeId(pub u32);

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct BindingId(pub u32);

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct RefId(pub u32);

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct ExprId(pub u32);

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct StmtId(pub u32);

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

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum UnaryOp {
    Typeof,
    Not,
    Neg,
    Plus,
    BitNot,
    Void,
    Delete,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum BinaryOp {
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    Pow,
    Eq,
    Neq,
    StrictEq,
    StrictNeq,
    Lt,
    Lte,
    Gt,
    Gte,
    In,
    Instanceof,
    BitAnd,
    BitOr,
    BitXor,
    Shl,
    Shr,
    Ushr,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum LogicalOp {
    And,
    Or,
    NullishCoalesce,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum AssignOp {
    Assign,
    AddAssign,
    OtherAssign,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum ArrayItem {
    Expr(ExprId),
    Spread(ExprId),
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum CallArg {
    Expr(ExprId),
    Spread(ExprId),
}

impl CallArg {
    #[inline]
    pub const fn expr_id(self) -> ExprId {
        match self {
            Self::Expr(id) | Self::Spread(id) => id,
        }
    }

    #[inline]
    pub const fn is_spread(self) -> bool {
        matches!(self, Self::Spread(_))
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum ObjectProp {
    Prop { key: Box<str>, value: ExprId },
    Computed { key: ExprId, value: ExprId },
    Spread(ExprId),
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum AssignTarget {
    Binding {
        binding: Option<BindingId>,
        ref_id: RefId,
    },
    Member {
        object: ExprId,
        prop: Box<str>,
    },
    Index {
        object: ExprId,
        index: ExprId,
    },
    Pattern {
        bindings: Vec<BindingId>,
    },
    Other,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ParamData {
    pub binding: Option<BindingId>,
    pub pattern: Option<Pattern>,
    pub default: Option<ExprId>,
    pub is_rest: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct FunctionData {
    pub name: Option<BindingId>,
    pub params: Vec<ParamData>,
    pub body: Vec<StmtId>,
    pub expr_body: Option<ExprId>,
    pub is_async: bool,
    pub is_generator: bool,
    pub is_arrow: bool,
    pub is_concise_method: bool,
    pub is_getter: bool,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum ClassMethodKind {
    Method,
    Get,
    Set,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ClassMethod {
    pub name: Box<str>,
    pub kind: ClassMethodKind,
    pub func: FunctionData,
    pub is_static: bool,
    pub jsdoc: Option<JsDocInfo>,
    pub span_id: u32,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ClassField {
    pub name: Box<str>,
    pub init: Option<ExprId>,
    pub is_static: bool,
    pub jsdoc: Option<JsDocInfo>,
    pub span_id: u32,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ClassData {
    pub name: Option<BindingId>,
    pub super_class: Option<ExprId>,
    pub constructor: Option<FunctionData>,
    pub constructor_jsdoc: Option<Box<JsDocInfo>>,
    pub methods: Vec<ClassMethod>,
    pub fields: Vec<ClassField>,
    pub static_blocks: Vec<Vec<StmtId>>,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct SwitchCase {
    pub test: Option<ExprId>,
    pub stmts: Vec<StmtId>,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ImportSpec {
    pub imported: Box<str>,
    pub local: BindingId,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Pattern {
    Ident(BindingId),
    Object {
        props: Vec<(Box<str>, Pattern, Option<ExprId>)>,
        rest: Option<Box<Pattern>>,
    },
    Array {
        elements: Vec<(Option<Pattern>, Option<ExprId>)>,
        rest: Option<Box<Pattern>>,
    },
    Other,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct VarDeclarator {
    pub pattern: Pattern,
    pub init: Option<ExprId>,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Expr {
    Null,
    Undefined,
    Bool(bool),
    Number(u64),
    Str(Box<str>),
    BigInt(Option<i128>),
    RegExp {
        pattern: Box<str>,
        flags: Box<str>,
    },
    Template {
        quasis: Vec<Box<str>>,
        exprs: Vec<ExprId>,
    },
    Ident {
        ref_id: RefId,
    },
    This,
    Super,
    Array(Vec<ArrayItem>),
    Object(Vec<ObjectProp>),
    Member {
        object: ExprId,
        prop: Box<str>,
        optional: bool,
    },
    Index {
        object: ExprId,
        index: ExprId,
        optional: bool,
    },
    Call {
        callee: ExprId,
        args: Vec<CallArg>,
        optional: bool,
    },
    New {
        callee: ExprId,
        args: Vec<CallArg>,
    },
    Sequence(Vec<ExprId>),
    Unary {
        op: UnaryOp,
        arg: ExprId,
    },
    Binary {
        op: BinaryOp,
        left: ExprId,
        right: ExprId,
    },
    Logical {
        op: LogicalOp,
        left: ExprId,
        right: ExprId,
    },
    Conditional {
        test: ExprId,
        consequent: ExprId,
        alternate: ExprId,
    },
    Assign {
        target: AssignTarget,
        op: AssignOp,
        value: ExprId,
    },
    Update {
        target: Option<BindingId>,
        member: Option<(ExprId, Box<str>)>,
        is_inc: bool,
        is_prefix: bool,
    },
    Await(ExprId),
    Yield {
        arg: Option<ExprId>,
        delegate: bool,
    },
    Function(FunctionData),
    Class(ClassData),
    JsxElement,
    ImportMeta,
    Other,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Stmt {
    Expr(ExprId),
    VarDecl {
        declarators: Vec<VarDeclarator>,
        kind: BindingKind,
    },
    Block(Vec<StmtId>),
    If {
        test: ExprId,
        consequent: StmtId,
        alternate: Option<StmtId>,
    },
    Switch {
        discriminant: ExprId,
        cases: Vec<SwitchCase>,
    },
    While {
        test: ExprId,
        body: StmtId,
    },
    DoWhile {
        body: StmtId,
        test: ExprId,
    },
    For {
        init: Option<StmtId>,
        test: Option<ExprId>,
        update: Option<ExprId>,
        body: StmtId,
    },
    ForIn {
        binding: Option<BindingId>,
        pattern: Option<Pattern>,
        is_decl: bool,
        right: ExprId,
        body: StmtId,
    },
    ForOf {
        binding: Option<BindingId>,
        pattern: Option<Pattern>,
        is_decl: bool,
        right: ExprId,
        is_await: bool,
        body: StmtId,
    },
    Return(Option<ExprId>),
    Throw(ExprId),
    Labeled {
        label: Box<str>,
        body: StmtId,
    },
    Break(Option<Box<str>>),
    Continue(Option<Box<str>>),
    Try {
        block: Vec<StmtId>,
        catch_param: Option<BindingId>,
        catch_body: Option<Vec<StmtId>>,
        finally_body: Option<Vec<StmtId>>,
    },
    FunctionDecl(FunctionData),
    ClassDecl(ClassData),
    ImportDecl {
        source: Box<str>,
        specifiers: Vec<ImportSpec>,
    },
    ExportNamed {
        source: Option<Box<str>>,
        specifiers: Vec<(Box<str>, Box<str>, Option<BindingId>)>,
        decl: Option<StmtId>,
    },
    ExportDefault {
        expr: Option<ExprId>,
        decl: Option<StmtId>,
    },
    ExportAll {
        source: Box<str>,
        exported: Option<Box<str>>,
    },
    Empty,
}

#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct HirUnit {
    pub scopes: Vec<ScopeData>,
    pub bindings: Vec<BindingData>,
    pub references: Vec<ReferenceData>,
    pub redeclarations: Vec<Redeclaration>,
    pub top_level_decls: Vec<TopLevelDecl>,
    pub param_groups: Vec<Vec<BindingId>>,
    pub exprs: Vec<Expr>,
    pub stmts: Vec<Stmt>,
    pub root_stmts: Vec<StmtId>,
    pub binding_jsdoc: Vec<(BindingId, JsDocInfo)>,
    pub expr_jsdoc: Vec<(ExprId, JsDocInfo)>,
    pub typedefs: Vec<TypeDefDecl>,
    pub dts_exports: Vec<DtsExport>,
    pub unreachable_count: u32,
    pub has_syntax_errors: bool,
    pub is_module: bool,
    pub with_stmt_exprs: Vec<ExprId>,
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
    pub expr_spans: Vec<TextSpan>,
    pub stmt_spans: Vec<TextSpan>,
    pub class_member_spans: Vec<TextSpan>,
}
