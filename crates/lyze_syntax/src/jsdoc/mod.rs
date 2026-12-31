mod tags;
#[cfg(test)]
mod tests;
mod type_parser;

pub use tags::{extract_all_typedefs, extract_leading_jsdoc, parse_jsdoc_block};
pub use type_parser::parse_type_expr;

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct TypeExprProp {
    pub name: Box<str>,
    pub ty: TypeExpr,
    pub optional: bool,
    pub readonly: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct TypeExprParam {
    pub name: Box<str>,
    pub ty: TypeExpr,
    pub optional: bool,
    pub is_rest: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct TypeExprFnSig {
    pub params: Vec<TypeExprParam>,
    pub ret: Box<TypeExpr>,
    pub this_ty: Option<Box<TypeExpr>>,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum TypeExpr {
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
    ObjectKind,
    StringLit(Box<str>),
    NumberLit(u64),
    BoolLit(bool),
    Array(Box<TypeExpr>),
    Tuple(Vec<TypeExpr>),
    Promise(Box<TypeExpr>),
    Map(Box<TypeExpr>, Box<TypeExpr>),
    Set(Box<TypeExpr>),
    Record(Box<TypeExpr>, Box<TypeExpr>),
    Partial(Box<TypeExpr>),
    Required(Box<TypeExpr>),
    Readonly(Box<TypeExpr>),
    Pick(Box<TypeExpr>, Box<TypeExpr>),
    Omit(Box<TypeExpr>, Box<TypeExpr>),
    Union(Vec<TypeExpr>),
    Intersection(Vec<TypeExpr>),
    Object {
        props: Vec<TypeExprProp>,
        index_sig: Option<Box<TypeExpr>>,
        ctor_sig: Option<Box<TypeExprFnSig>>,
    },
    Function(TypeExprFnSig),
    Overloaded(Vec<TypeExprFnSig>),
    KeyOf(Box<TypeExpr>),
    IndexedAccess(Box<TypeExpr>, Box<TypeExpr>),
    Named {
        name: Box<str>,
        args: Vec<TypeExpr>,
    },
    TypePredicate {
        param: Box<str>,
        ty: Option<Box<TypeExpr>>,
        asserts: bool,
    },
    Import {
        specifier: Box<str>,
        qualifier: Option<Box<str>>,
        args: Vec<TypeExpr>,
    },
    UnsupportedDts,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct JsDocParam {
    pub name: Box<str>,
    pub ty: Option<TypeExpr>,
    pub optional: bool,
    pub is_rest: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct JsDocTemplateDecl {
    pub name: Box<str>,
    pub constraint: Option<TypeExpr>,
    pub default: Option<TypeExpr>,
}

#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct JsDocInfo {
    pub summary: Option<Box<str>>,
    pub type_ann: Option<TypeExpr>,
    pub params: Vec<JsDocParam>,
    pub returns: Option<TypeExpr>,
    pub throws: Vec<TypeExpr>,
    pub templates: Vec<Box<str>>,
    pub template_defs: Vec<JsDocTemplateDecl>,
    pub extends_ty: Option<TypeExpr>,
    pub this_ty: Option<TypeExpr>,
    pub deprecated: Option<Box<str>>,
    pub readonly: bool,
    pub is_private: bool,
    pub is_abstract: bool,
    pub is_override: bool,
    pub enum_ty: Option<TypeExpr>,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct TypeDefDecl {
    pub name: Box<str>,
    pub ty: TypeExpr,
    pub templates: Vec<Box<str>>,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct DtsExport {
    pub name: Box<str>,
    pub ty: TypeExpr,
    pub is_type_only: bool,
}

#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct ParsedJsDoc {
    pub info: JsDocInfo,
    pub typedefs: Vec<TypeDefDecl>,
}

pub(super) fn resolve_builtin_type(name: Box<str>, args: Vec<TypeExpr>) -> TypeExpr {
    match name.as_ref() {
        "number" | "Number" => TypeExpr::Number,
        "string" | "String" => TypeExpr::String,
        "boolean" | "Boolean" => TypeExpr::Boolean,
        "bigint" | "BigInt" => TypeExpr::BigInt,
        "symbol" | "Symbol" => TypeExpr::Symbol,
        "null" => TypeExpr::Null,
        "undefined" => TypeExpr::Undefined,
        "void" => TypeExpr::Void,
        "never" => TypeExpr::Never,
        "unknown" => TypeExpr::Unknown,
        "any" => TypeExpr::Any,
        "object" | "Object" => TypeExpr::ObjectKind,
        "true" => TypeExpr::BoolLit(true),
        "false" => TypeExpr::BoolLit(false),
        "Array" => {
            let elem = args.into_iter().next().unwrap_or(TypeExpr::Any);
            TypeExpr::Array(Box::new(elem))
        }
        "ReadonlyArray" => {
            let elem = args.into_iter().next().unwrap_or(TypeExpr::Any);
            TypeExpr::Readonly(Box::new(TypeExpr::Array(Box::new(elem))))
        }
        "Promise" => {
            let inner = args.into_iter().next().unwrap_or(TypeExpr::Any);
            TypeExpr::Promise(Box::new(inner))
        }
        "Set" => {
            let elem = args.into_iter().next().unwrap_or(TypeExpr::Any);
            TypeExpr::Set(Box::new(elem))
        }
        "Map" => {
            let mut it = args.into_iter();
            let k = it.next().unwrap_or(TypeExpr::Any);
            let v = it.next().unwrap_or(TypeExpr::Any);
            TypeExpr::Map(Box::new(k), Box::new(v))
        }
        "Record" => {
            let mut it = args.into_iter();
            let k = it.next().unwrap_or(TypeExpr::String);
            let v = it.next().unwrap_or(TypeExpr::Any);
            TypeExpr::Record(Box::new(k), Box::new(v))
        }
        "Partial" => {
            let inner = args.into_iter().next().unwrap_or(TypeExpr::Any);
            TypeExpr::Partial(Box::new(inner))
        }
        "Required" => {
            let inner = args.into_iter().next().unwrap_or(TypeExpr::Any);
            TypeExpr::Required(Box::new(inner))
        }
        "Readonly" => {
            let inner = args.into_iter().next().unwrap_or(TypeExpr::Any);
            TypeExpr::Readonly(Box::new(inner))
        }
        "Pick" => {
            let mut it = args.into_iter();
            let t = it.next().unwrap_or(TypeExpr::Any);
            let k = it.next().unwrap_or(TypeExpr::Never);
            TypeExpr::Pick(Box::new(t), Box::new(k))
        }
        "Omit" => {
            let mut it = args.into_iter();
            let t = it.next().unwrap_or(TypeExpr::Any);
            let k = it.next().unwrap_or(TypeExpr::Never);
            TypeExpr::Omit(Box::new(t), Box::new(k))
        }
        _ => TypeExpr::Named { name, args },
    }
}
