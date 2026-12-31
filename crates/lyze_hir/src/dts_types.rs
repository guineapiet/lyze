use lyze_syntax::{TypeExpr, TypeExprFnSig, TypeExprParam, TypeExprProp};
use oxc_ast::ast::{
    BindingPattern, FormalParameters, Function, PropertyKey, TSLiteral, TSSignature, TSType,
    TSTypeName, TSTypeOperatorOperator, TSTypeParameterDeclaration, UnaryOperator,
};

pub(crate) type EnclosingType<'a> = (&'a str, &'a [Box<str>]);

pub(crate) fn extract_type_params(
    params: Option<&TSTypeParameterDeclaration<'_>>,
) -> Vec<Box<str>> {
    params
        .map(|decl| {
            decl.params
                .iter()
                .map(|p| p.name.name.as_str().into())
                .collect()
        })
        .unwrap_or_default()
}

pub(crate) fn lower_ts_signatures(
    sigs: &[TSSignature<'_>],
    enclosing: Option<EnclosingType<'_>>,
) -> TypeExpr {
    let mut props = Vec::new();
    let mut index_sig = None;
    let mut call_sigs = Vec::new();

    for sig in sigs {
        match sig {
            TSSignature::TSPropertySignature(prop) => {
                if let Some(name) = property_key_name(&prop.key) {
                    let ty = prop
                        .type_annotation
                        .as_ref()
                        .map(|a| lower_ts_type_with_this(&a.type_annotation, enclosing))
                        .unwrap_or(TypeExpr::Any);
                    props.push(TypeExprProp {
                        name,
                        ty,
                        optional: prop.optional,
                        readonly: prop.readonly,
                    });
                }
            }
            TSSignature::TSMethodSignature(method) => {
                if let Some(name) = property_key_name(&method.key) {
                    let (params, this_ty) =
                        lower_formal_params_with_this(&method.params, enclosing);
                    let ret = method
                        .return_type
                        .as_ref()
                        .map(|a| lower_ts_type_with_this(&a.type_annotation, enclosing))
                        .unwrap_or(TypeExpr::Void);
                    props.push(TypeExprProp {
                        name,
                        ty: TypeExpr::Function(TypeExprFnSig {
                            params,
                            ret: Box::new(ret),
                            this_ty,
                        }),
                        optional: method.optional,
                        readonly: false,
                    });
                }
            }
            TSSignature::TSIndexSignature(idx) => {
                index_sig = Some(Box::new(lower_ts_type_with_this(
                    &idx.type_annotation.type_annotation,
                    enclosing,
                )));
            }
            TSSignature::TSCallSignatureDeclaration(call) => {
                let (params, this_ty) = lower_formal_params_with_this(&call.params, enclosing);
                let ret = call
                    .return_type
                    .as_ref()
                    .map(|a| lower_ts_type_with_this(&a.type_annotation, enclosing))
                    .unwrap_or(TypeExpr::Void);
                call_sigs.push(TypeExprFnSig {
                    params,
                    ret: Box::new(ret),
                    this_ty,
                });
            }
            TSSignature::TSConstructSignatureDeclaration(_) => {}
        }
    }

    if !call_sigs.is_empty() {
        let fn_expr = if call_sigs.len() == 1 {
            if let Some(sig) = call_sigs.pop() {
                TypeExpr::Function(sig)
            } else {
                TypeExpr::Overloaded(call_sigs)
            }
        } else {
            TypeExpr::Overloaded(call_sigs)
        };
        if props.is_empty() && index_sig.is_none() {
            return fn_expr;
        }
        return TypeExpr::Intersection(vec![
            fn_expr,
            TypeExpr::Object {
                props,
                index_sig,
                ctor_sig: None,
            },
        ]);
    }

    TypeExpr::Object {
        props,
        index_sig,
        ctor_sig: None,
    }
}

pub(crate) fn lower_fn_sig(
    func: &Function<'_>,
    enclosing: Option<EnclosingType<'_>>,
) -> TypeExprFnSig {
    let (params, this_ty) = lower_formal_params_with_this(&func.params, enclosing);
    let ret = func
        .return_type
        .as_ref()
        .map(|a| lower_ts_type_with_this(&a.type_annotation, enclosing))
        .unwrap_or(TypeExpr::Void);
    TypeExprFnSig {
        params,
        ret: Box::new(ret),
        this_ty,
    }
}

pub(crate) fn lower_formal_params(
    params: &FormalParameters<'_>,
    enclosing: Option<EnclosingType<'_>>,
) -> Vec<TypeExprParam> {
    lower_formal_params_with_this(params, enclosing).0
}

pub(crate) fn lower_formal_params_with_this(
    params: &FormalParameters<'_>,
    enclosing: Option<EnclosingType<'_>>,
) -> (Vec<TypeExprParam>, Option<Box<TypeExpr>>) {
    let mut out = Vec::with_capacity(params.items.len() + usize::from(params.rest.is_some()));
    let mut this_ty = None;
    for (idx, p) in params.items.iter().enumerate() {
        let name: Box<str> = match &p.pattern {
            BindingPattern::BindingIdentifier(ident) => ident.name.as_str().into(),
            _ => "_".into(),
        };
        let ty = p
            .type_annotation
            .as_ref()
            .map(|a| lower_ts_type_with_this(&a.type_annotation, enclosing))
            .unwrap_or(TypeExpr::Any);
        if idx == 0 && name.as_ref() == "this" {
            this_ty = Some(Box::new(ty));
            continue;
        }
        out.push(TypeExprParam {
            name,
            ty,
            optional: p.optional || p.initializer.is_some(),
            is_rest: false,
        });
    }
    if let Some(rest) = &params.rest {
        let name: Box<str> = match &rest.rest.argument {
            BindingPattern::BindingIdentifier(ident) => ident.name.as_str().into(),
            _ => "args".into(),
        };
        let ty = rest
            .type_annotation
            .as_ref()
            .map(|a| lower_ts_type_with_this(&a.type_annotation, enclosing))
            .unwrap_or_else(|| TypeExpr::Array(Box::new(TypeExpr::Any)));
        out.push(TypeExprParam {
            name,
            ty,
            optional: false,
            is_rest: true,
        });
    }
    (out, this_ty)
}

pub(crate) fn property_key_name(key: &PropertyKey<'_>) -> Option<Box<str>> {
    match key {
        PropertyKey::StaticIdentifier(id) => Some(id.name.as_str().into()),
        PropertyKey::PrivateIdentifier(id) => Some(format!("#{}", id.name).into()),
        PropertyKey::StaticStringLiteral(s) | PropertyKey::StringLiteral(s) => {
            Some(s.value.as_str().unwrap_or_default().into())
        }
        PropertyKey::StaticNumericLiteral(n) | PropertyKey::NumericLiteral(n) => Some(
            n.raw
                .as_ref()
                .map(|r| r.as_str().into())
                .unwrap_or_else(|| n.value.to_string().into()),
        ),
        _ => None,
    }
}

pub(crate) fn lower_qualified_value_ref(name: &TSTypeName<'_>) -> TypeExpr {
    match name {
        TSTypeName::IdentifierReference(id) => TypeExpr::Named {
            name: id.name.as_str().into(),
            args: Vec::new(),
        },
        TSTypeName::QualifiedName(q) => TypeExpr::IndexedAccess(
            Box::new(lower_qualified_value_ref(&q.left)),
            Box::new(TypeExpr::StringLit(q.right.name.as_str().into())),
        ),
        TSTypeName::ThisExpression(_) => TypeExpr::Named {
            name: "this".into(),
            args: Vec::new(),
        },
    }
}

fn ts_type_name_str(name: &TSTypeName<'_>) -> Box<str> {
    match name {
        TSTypeName::IdentifierReference(id) => id.name.as_str().into(),
        TSTypeName::QualifiedName(q) => {
            format!("{}.{}", ts_type_name_str(&q.left), q.right.name).into_boxed_str()
        }
        TSTypeName::ThisExpression(_) => "this".into(),
    }
}

pub(crate) fn lower_ts_type(ty: &TSType<'_>) -> TypeExpr {
    lower_ts_type_with_this(ty, None)
}

use std::cell::Cell;

const MAX_RECURSION_DEPTH: u32 = 256;

thread_local! {
    static DTS_DEPTH: Cell<u32> = const { Cell::new(0) };
}

struct DepthGuard;

impl Drop for DepthGuard {
    fn drop(&mut self) {
        DTS_DEPTH.with(|d| d.set(d.get().saturating_sub(1)));
    }
}

pub(crate) fn lower_ts_type_with_this(
    ty: &TSType<'_>,
    enclosing: Option<EnclosingType<'_>>,
) -> TypeExpr {
    let next = DTS_DEPTH.with(|d| {
        let cur = d.get();
        if cur >= MAX_RECURSION_DEPTH {
            None
        } else {
            d.set(cur + 1);
            Some(cur + 1)
        }
    });
    if next.is_none() {
        return TypeExpr::UnsupportedDts;
    }
    let _guard = DepthGuard;
    match ty {
        TSType::TSThisType(_) => {
            if let Some((enc_name, enc_templates)) = enclosing {
                TypeExpr::Named {
                    name: enc_name.into(),
                    args: enc_templates
                        .iter()
                        .map(|t| TypeExpr::Named {
                            name: t.clone(),
                            args: Vec::new(),
                        })
                        .collect(),
                }
            } else {
                TypeExpr::Any
            }
        }
        TSType::TSNumberKeyword(_) => TypeExpr::Number,
        TSType::TSStringKeyword(_) => TypeExpr::String,
        TSType::TSBooleanKeyword(_) => TypeExpr::Boolean,
        TSType::TSBigIntKeyword(_) => TypeExpr::BigInt,
        TSType::TSSymbolKeyword(_) => TypeExpr::Symbol,
        TSType::TSNullKeyword(_) => TypeExpr::Null,
        TSType::TSUndefinedKeyword(_) => TypeExpr::Undefined,
        TSType::TSVoidKeyword(_) => TypeExpr::Void,
        TSType::TSNeverKeyword(_) => TypeExpr::Never,
        TSType::TSUnknownKeyword(_) => TypeExpr::Unknown,
        TSType::TSAnyKeyword(_) | TSType::JSDocUnknownType(_) => TypeExpr::Any,
        TSType::TSObjectKeyword(_) => TypeExpr::ObjectKind,
        TSType::TSLiteralType(lit) => match &lit.literal {
            TSLiteral::BooleanLiteral(b) => TypeExpr::BoolLit(b.value),
            TSLiteral::NumericLiteral(n) => {
                TypeExpr::NumberLit(lyze_syntax::CanonF64::from_f64(n.value).bits())
            }
            TSLiteral::StringLiteral(s) => {
                TypeExpr::StringLit(s.value.as_str().unwrap_or_default().into())
            }
            TSLiteral::UnaryExpression(u) if u.operator == UnaryOperator::UnaryNegation => {
                if let oxc_ast::ast::Expression::NumericLiteral(n) = &u.argument {
                    TypeExpr::NumberLit(lyze_syntax::CanonF64::from_f64(-n.value).bits())
                } else {
                    TypeExpr::Number
                }
            }
            TSLiteral::BigIntLiteral(_) => TypeExpr::BigInt,
            TSLiteral::TemplateLiteral(_) => TypeExpr::UnsupportedDts,
            _ => TypeExpr::Any,
        },
        TSType::TSUnionType(u) => TypeExpr::Union(
            u.types
                .iter()
                .map(|t| lower_ts_type_with_this(t, enclosing))
                .collect(),
        ),
        TSType::TSIntersectionType(i) => TypeExpr::Intersection(
            i.types
                .iter()
                .map(|t| lower_ts_type_with_this(t, enclosing))
                .collect(),
        ),
        TSType::TSArrayType(a) => TypeExpr::Array(Box::new(lower_ts_type_with_this(
            &a.element_type,
            enclosing,
        ))),
        TSType::TSTupleType(t) => {
            let items = t
                .element_types
                .iter()
                .map(|elem| match elem.as_ts_type() {
                    Some(inner) => lower_ts_type_with_this(inner, enclosing),
                    None => TypeExpr::Any,
                })
                .collect();
            TypeExpr::Tuple(items)
        }
        TSType::TSTypeLiteral(lit) => lower_ts_signatures(&lit.members, enclosing),
        TSType::TSFunctionType(f) => {
            let (params, this_ty) = lower_formal_params_with_this(&f.params, enclosing);
            TypeExpr::Function(TypeExprFnSig {
                params,
                ret: Box::new(lower_ts_type_with_this(
                    &f.return_type.type_annotation,
                    enclosing,
                )),
                this_ty,
            })
        }
        TSType::TSConstructorType(c) => {
            let (params, this_ty) = lower_formal_params_with_this(&c.params, enclosing);
            TypeExpr::Function(TypeExprFnSig {
                params,
                ret: Box::new(lower_ts_type_with_this(
                    &c.return_type.type_annotation,
                    enclosing,
                )),
                this_ty,
            })
        }
        TSType::TSTypeReference(r) => {
            let name = ts_type_name_str(&r.type_name);
            let args: Vec<TypeExpr> = r
                .type_arguments
                .as_ref()
                .map(|a| {
                    a.params
                        .iter()
                        .map(|t| lower_ts_type_with_this(t, enclosing))
                        .collect()
                })
                .unwrap_or_default();
            match name.as_ref() {
                "Array" | "ReadonlyArray" => {
                    TypeExpr::Array(Box::new(args.into_iter().next().unwrap_or(TypeExpr::Any)))
                }
                "Promise" => {
                    TypeExpr::Promise(Box::new(args.into_iter().next().unwrap_or(TypeExpr::Any)))
                }
                "Set" => TypeExpr::Set(Box::new(args.into_iter().next().unwrap_or(TypeExpr::Any))),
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
                    TypeExpr::Partial(Box::new(args.into_iter().next().unwrap_or(TypeExpr::Any)))
                }
                "Required" => {
                    TypeExpr::Required(Box::new(args.into_iter().next().unwrap_or(TypeExpr::Any)))
                }
                "Readonly" => {
                    TypeExpr::Readonly(Box::new(args.into_iter().next().unwrap_or(TypeExpr::Any)))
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
        TSType::TSTypeOperatorType(op) => match op.operator {
            TSTypeOperatorOperator::Keyof => TypeExpr::KeyOf(Box::new(lower_ts_type_with_this(
                &op.type_annotation,
                enclosing,
            ))),
            TSTypeOperatorOperator::Readonly => TypeExpr::Readonly(Box::new(
                lower_ts_type_with_this(&op.type_annotation, enclosing),
            )),
            TSTypeOperatorOperator::Unique => {
                lower_ts_type_with_this(&op.type_annotation, enclosing)
            }
        },
        TSType::TSIndexedAccessType(idx) => TypeExpr::IndexedAccess(
            Box::new(lower_ts_type_with_this(&idx.object_type, enclosing)),
            Box::new(lower_ts_type_with_this(&idx.index_type, enclosing)),
        ),
        TSType::TSParenthesizedType(p) => lower_ts_type_with_this(&p.type_annotation, enclosing),
        TSType::JSDocNullableType(n) => TypeExpr::Union(vec![
            lower_ts_type_with_this(&n.type_annotation, enclosing),
            TypeExpr::Null,
        ]),
        TSType::JSDocNonNullableType(n) => lower_ts_type_with_this(&n.type_annotation, enclosing),
        TSType::TSConditionalType(_)
        | TSType::TSMappedType(_)
        | TSType::TSTemplateLiteralType(_)
        | TSType::TSInferType(_)
        | TSType::TSTypeQuery(_)
        | TSType::TSImportType(_) => TypeExpr::UnsupportedDts,
        _ => TypeExpr::UnsupportedDts,
    }
}
