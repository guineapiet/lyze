use std::collections::{BTreeMap, BTreeSet};

use lyze_syntax::{DtsExport, TypeDefDecl, TypeExpr, TypeExprFnSig, TypeExprParam, TypeExprProp};
use oxc_ast::ast::{
    BindingPattern, Class, ClassElement, Declaration, FormalParameters, Function,
    ImportDeclarationSpecifier, MethodDefinitionKind, Program, PropertyKey, Statement,
    TSInterfaceDeclaration, TSLiteral, TSModuleReference, TSSignature, TSType, TSTypeName,
    TSTypeOperatorOperator, UnaryOperator, VariableDeclaration,
};

pub(crate) fn lower_dts_program(program: &Program<'_>) -> (Vec<TypeDefDecl>, Vec<DtsExport>) {
    let mut typedefs: BTreeMap<Box<str>, TypeExpr> = BTreeMap::new();
    let mut local_values: BTreeMap<Box<str>, TypeExpr> = BTreeMap::new();
    let mut imported_bindings: BTreeSet<Box<str>> = BTreeSet::new();
    let mut exports: BTreeMap<Box<str>, (TypeExpr, bool)> = BTreeMap::new();
    let mut export_assignment_name: Option<Box<str>> = None;
    let mut export_named_specs: Vec<(Box<str>, Box<str>)> = Vec::new();
    let mut export_default_ident: Option<Box<str>> = None;

    for stmt in &program.body {
        match stmt {
            Statement::ImportDeclaration(import) => {
                if let Some(specs) = &import.specifiers {
                    for spec in specs {
                        let local = match spec {
                            ImportDeclarationSpecifier::ImportSpecifier(s) => &s.local,
                            ImportDeclarationSpecifier::ImportDefaultSpecifier(s) => &s.local,
                            ImportDeclarationSpecifier::ImportNamespaceSpecifier(s) => &s.local,
                        };
                        imported_bindings.insert(local.name.as_str().into());
                    }
                }
            }
            Statement::TSImportEqualsDeclaration(import_eq) => {
                let name: Box<str> = import_eq.id.name.as_str().into();
                match &import_eq.module_reference {
                    TSModuleReference::ExternalModuleReference(_) => {
                        imported_bindings.insert(name);
                    }
                    TSModuleReference::QualifiedName(q) => {
                        let ty = TypeExpr::IndexedAccess(
                            Box::new(lower_qualified_value_ref(&q.left)),
                            Box::new(TypeExpr::StringLit(q.right.name.as_str().into())),
                        );
                        local_values.insert(name, ty);
                    }
                    _ => {}
                }
            }
            Statement::TSInterfaceDeclaration(iface) => {
                let ty = lower_interface(iface);
                merge_typedef(&mut typedefs, iface.id.name.as_str().into(), ty);
            }
            Statement::TSTypeAliasDeclaration(alias) => {
                let ty = lower_ts_type(&alias.type_annotation);
                typedefs.insert(alias.id.name.as_str().into(), ty);
            }
            Statement::VariableDeclaration(var_decl) => {
                lower_var_into(var_decl, &mut local_values);
            }
            Statement::FunctionDeclaration(func) => {
                if let Some(ident) = &func.id {
                    let name: Box<str> = ident.name.as_str().into();
                    let sig = lower_fn_sig(func);
                    push_fn_value(&mut local_values, name, sig);
                }
            }
            Statement::ExportDeclaration(export) => match &export.declaration {
                Declaration::TSImportEqualsDeclaration(import_eq) => {
                    let name: Box<str> = import_eq.id.name.as_str().into();
                    match &import_eq.module_reference {
                        TSModuleReference::ExternalModuleReference(_) => {
                            imported_bindings.insert(name.clone());
                            exports.insert(
                                name.clone(),
                                (
                                    TypeExpr::Named {
                                        name,
                                        args: Vec::new(),
                                    },
                                    false,
                                ),
                            );
                        }
                        TSModuleReference::QualifiedName(q) => {
                            let ty = TypeExpr::IndexedAccess(
                                Box::new(lower_qualified_value_ref(&q.left)),
                                Box::new(TypeExpr::StringLit(q.right.name.as_str().into())),
                            );
                            local_values.insert(name.clone(), ty.clone());
                            exports.insert(name, (ty, false));
                        }
                        _ => {}
                    }
                }
                Declaration::TSInterfaceDeclaration(iface) => {
                    let name: Box<str> = iface.id.name.as_str().into();
                    let ty = lower_interface(iface);
                    merge_typedef(&mut typedefs, name.clone(), ty.clone());
                    merge_export(&mut exports, name, ty, true);
                }
                Declaration::TSTypeAliasDeclaration(alias) => {
                    let name: Box<str> = alias.id.name.as_str().into();
                    let ty = lower_ts_type(&alias.type_annotation);
                    typedefs.insert(name.clone(), ty.clone());
                    exports.insert(name, (ty, true));
                }
                Declaration::FunctionDeclaration(func) => {
                    if let Some(ident) = &func.id {
                        let name: Box<str> = ident.name.as_str().into();
                        let sig = lower_fn_sig(func);
                        push_fn_value(&mut local_values, name.clone(), sig.clone());
                        push_fn_export(&mut exports, name, sig);
                    }
                }
                Declaration::VariableDeclaration(var_decl) => {
                    lower_var_into(var_decl, &mut local_values);
                    lower_var_exports(var_decl, &mut exports);
                }
                Declaration::ClassDeclaration(class) => {
                    if let Some(ident) = &class.id {
                        let name: Box<str> = ident.name.as_str().into();
                        let (inst_ty, ctor_ty) = lower_class_types(class);
                        typedefs.insert(name.clone(), inst_ty);
                        local_values.insert(name.clone(), ctor_ty.clone());
                        exports.insert(name, (ctor_ty, false));
                    }
                }
                _ => {}
            },
            Statement::ExportNamedDeclaration(named) => {
                for spec in &named.specifiers {
                    let local: Box<str> = spec.local.name().as_str().into();
                    let exported: Box<str> = spec.exported.name().as_str().into();
                    export_named_specs.push((local, exported));
                }
            }
            Statement::ExportDefaultDeclaration(def) => match &def.declaration {
                oxc_ast::ast::ExportDefaultDeclarationKind::FunctionDeclaration(func) => {
                    let sig = lower_fn_sig(func);
                    exports.insert("default".into(), (TypeExpr::Function(sig), false));
                }
                oxc_ast::ast::ExportDefaultDeclarationKind::ClassDeclaration(class) => {
                    let (inst_ty, ctor_ty) = lower_class_types(class);
                    if let Some(ident) = &class.id {
                        typedefs.insert(ident.name.as_str().into(), inst_ty);
                    }
                    exports.insert("default".into(), (ctor_ty, false));
                }
                oxc_ast::ast::ExportDefaultDeclarationKind::TSInterfaceDeclaration(iface) => {
                    let ty = lower_interface(iface);
                    merge_typedef(&mut typedefs, iface.id.name.as_str().into(), ty.clone());
                    exports.insert("default".into(), (ty, true));
                }
                oxc_ast::ast::ExportDefaultDeclarationKind::Identifier(id) => {
                    export_default_ident = Some(id.name.as_str().into());
                }
                _ => {}
            },
            Statement::TSExportAssignment(assign) => {
                if let oxc_ast::ast::Expression::Identifier(id) = &assign.expression {
                    export_assignment_name = Some(id.name.as_str().into());
                }
            }
            Statement::ClassDeclaration(class) => {
                if let Some(ident) = &class.id {
                    let name: Box<str> = ident.name.as_str().into();
                    let (inst_ty, ctor_ty) = lower_class_types(class);
                    typedefs.insert(name.clone(), inst_ty);
                    local_values.insert(name, ctor_ty);
                }
            }
            _ => {}
        }
    }

    for (local, exported) in export_named_specs {
        if let Some(ty) = local_values.get(&local) {
            exports
                .entry(exported)
                .or_insert_with(|| (ty.clone(), false));
        } else if let Some(ty) = typedefs.get(&local) {
            exports
                .entry(exported)
                .or_insert_with(|| (ty.clone(), true));
        } else if imported_bindings.contains(&local) {
            exports.entry(exported).or_insert_with(|| {
                (
                    TypeExpr::Named {
                        name: local,
                        args: Vec::new(),
                    },
                    false,
                )
            });
        }
    }
    if let Some(name) = export_default_ident
        && let Some(ty) = local_values.get(&name).or_else(|| typedefs.get(&name))
    {
        exports.insert("default".into(), (ty.clone(), false));
    }
    if let Some(name) = export_assignment_name
        && let Some(ty) = local_values
            .get(&name)
            .or_else(|| typedefs.get(&name))
            .cloned()
    {
        exports.insert("default".into(), (ty.clone(), false));
        export_object_props(&ty, &typedefs, &mut exports);
    }

    let typedef_list = typedefs
        .into_iter()
        .map(|(name, ty)| TypeDefDecl {
            name,
            ty,
            templates: Vec::new(),
        })
        .collect();
    let export_list = exports
        .into_iter()
        .map(|(name, (ty, is_type_only))| DtsExport {
            name,
            ty,
            is_type_only,
        })
        .collect();
    (typedef_list, export_list)
}

fn merge_typedef(map: &mut BTreeMap<Box<str>, TypeExpr>, name: Box<str>, ty: TypeExpr) {
    if let Some(existing) = map.get_mut(&name) {
        *existing = merge_object_types(existing.clone(), ty);
    } else {
        map.insert(name, ty);
    }
}

fn merge_export(
    map: &mut BTreeMap<Box<str>, (TypeExpr, bool)>,
    name: Box<str>,
    ty: TypeExpr,
    is_type_only: bool,
) {
    if let Some((existing, _)) = map.get_mut(&name) {
        *existing = merge_object_types(existing.clone(), ty);
    } else {
        map.insert(name, (ty, is_type_only));
    }
}

fn merge_object_types(a: TypeExpr, b: TypeExpr) -> TypeExpr {
    match (a, b) {
        (
            TypeExpr::Object {
                props: mut pa,
                index_sig: ia,
                ctor_sig: ca,
            },
            TypeExpr::Object {
                props: pb,
                index_sig: ib,
                ctor_sig: cb,
            },
        ) => {
            for prop in pb {
                if let Some(slot) = pa.iter_mut().find(|p| p.name == prop.name) {
                    *slot = prop;
                } else {
                    pa.push(prop);
                }
            }
            TypeExpr::Object {
                props: pa,
                index_sig: ib.or(ia),
                ctor_sig: cb.or(ca),
            }
        }
        (_, other) => other,
    }
}

fn push_fn_export(
    exports: &mut BTreeMap<Box<str>, (TypeExpr, bool)>,
    name: Box<str>,
    sig: TypeExprFnSig,
) {
    match exports.get_mut(&name) {
        Some((TypeExpr::Function(existing), _)) => {
            let first = existing.clone();
            exports.insert(name, (TypeExpr::Overloaded(vec![first, sig]), false));
        }
        Some((TypeExpr::Overloaded(sigs), _)) => {
            sigs.push(sig);
        }
        _ => {
            exports.insert(name, (TypeExpr::Function(sig), false));
        }
    }
}

fn push_fn_value(map: &mut BTreeMap<Box<str>, TypeExpr>, name: Box<str>, sig: TypeExprFnSig) {
    match map.get_mut(&name) {
        Some(TypeExpr::Function(existing)) => {
            let first = existing.clone();
            map.insert(name, TypeExpr::Overloaded(vec![first, sig]));
        }
        Some(TypeExpr::Overloaded(sigs)) => {
            sigs.push(sig);
        }
        _ => {
            map.insert(name, TypeExpr::Function(sig));
        }
    }
}

fn export_object_props(
    ty: &TypeExpr,
    typedefs: &BTreeMap<Box<str>, TypeExpr>,
    exports: &mut BTreeMap<Box<str>, (TypeExpr, bool)>,
) {
    match ty {
        TypeExpr::Object { props, .. } => {
            for p in props {
                exports
                    .entry(p.name.clone())
                    .or_insert_with(|| (p.ty.clone(), false));
            }
        }
        TypeExpr::Intersection(items) => {
            for item in items {
                export_object_props(item, typedefs, exports);
            }
        }
        TypeExpr::Named { name, .. } => {
            if let Some(resolved) = typedefs.get(name) {
                export_object_props(resolved, typedefs, exports);
            }
        }
        _ => {}
    }
}

fn lower_var_into(decl: &VariableDeclaration<'_>, map: &mut BTreeMap<Box<str>, TypeExpr>) {
    for d in &decl.declarations {
        if let BindingPattern::BindingIdentifier(ident) = &d.id {
            let ty = d
                .type_annotation
                .as_ref()
                .map(|ann| lower_ts_type(&ann.type_annotation))
                .unwrap_or(TypeExpr::Any);
            map.insert(ident.name.as_str().into(), ty);
        }
    }
}

fn lower_var_exports(
    decl: &VariableDeclaration<'_>,
    exports: &mut BTreeMap<Box<str>, (TypeExpr, bool)>,
) {
    for d in &decl.declarations {
        if let BindingPattern::BindingIdentifier(ident) = &d.id {
            let ty = d
                .type_annotation
                .as_ref()
                .map(|ann| lower_ts_type(&ann.type_annotation))
                .unwrap_or(TypeExpr::Any);
            exports.insert(ident.name.as_str().into(), (ty, false));
        }
    }
}

fn lower_interface(iface: &TSInterfaceDeclaration<'_>) -> TypeExpr {
    lower_ts_signatures(&iface.body.body)
}

fn lower_ts_signatures(sigs: &[TSSignature<'_>]) -> TypeExpr {
    let mut props = Vec::new();
    let mut index_sig = None;

    for sig in sigs {
        match sig {
            TSSignature::TSPropertySignature(prop) => {
                if let Some(name) = property_key_name(&prop.key) {
                    let ty = prop
                        .type_annotation
                        .as_ref()
                        .map(|a| lower_ts_type(&a.type_annotation))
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
                    let (params, this_ty) = lower_formal_params_with_this(&method.params);
                    let ret = method
                        .return_type
                        .as_ref()
                        .map(|a| lower_ts_type(&a.type_annotation))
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
                index_sig = Some(Box::new(lower_ts_type(
                    &idx.type_annotation.type_annotation,
                )));
            }
            TSSignature::TSCallSignatureDeclaration(_)
            | TSSignature::TSConstructSignatureDeclaration(_) => {}
        }
    }

    TypeExpr::Object {
        props,
        index_sig,
        ctor_sig: None,
    }
}

fn lower_class_types(class: &Class<'_>) -> (TypeExpr, TypeExpr) {
    let mut instance_props = Vec::new();
    let mut static_props = Vec::new();
    let mut ctor_params = Vec::new();

    for elem in &class.body.body {
        match elem {
            ClassElement::PropertyDefinition(prop) => {
                if let Some(name) = property_key_name(&prop.key) {
                    let ty = prop
                        .type_annotation
                        .as_ref()
                        .map(|a| lower_ts_type(&a.type_annotation))
                        .unwrap_or(TypeExpr::Any);
                    let p = TypeExprProp {
                        name,
                        ty,
                        optional: prop.optional,
                        readonly: prop.readonly,
                    };
                    if prop.r#static {
                        static_props.push(p);
                    } else {
                        instance_props.push(p);
                    }
                }
            }
            ClassElement::MethodDefinition(method) => {
                if method.kind == MethodDefinitionKind::Constructor {
                    ctor_params = lower_formal_params(&method.value.params);
                } else if let Some(name) = property_key_name(&method.key) {
                    let sig = lower_fn_sig(&method.value);
                    let p = TypeExprProp {
                        name,
                        ty: TypeExpr::Function(sig),
                        optional: method.optional,
                        readonly: false,
                    };
                    if method.r#static {
                        static_props.push(p);
                    } else {
                        instance_props.push(p);
                    }
                }
            }
            _ => {}
        }
    }

    let inst = TypeExpr::Object {
        props: instance_props,
        index_sig: None,
        ctor_sig: None,
    };
    let ret = match &class.id {
        Some(ident) => TypeExpr::Named {
            name: ident.name.as_str().into(),
            args: Vec::new(),
        },
        None => inst.clone(),
    };
    let ctor_sig = TypeExprFnSig {
        params: ctor_params,
        ret: Box::new(ret),
        this_ty: None,
    };
    if static_props.is_empty() {
        (inst, TypeExpr::Function(ctor_sig))
    } else {
        (
            inst,
            TypeExpr::Object {
                props: static_props,
                index_sig: None,
                ctor_sig: Some(Box::new(ctor_sig)),
            },
        )
    }
}

fn lower_fn_sig(func: &Function<'_>) -> TypeExprFnSig {
    let (params, this_ty) = lower_formal_params_with_this(&func.params);
    let ret = func
        .return_type
        .as_ref()
        .map(|a| lower_ts_type(&a.type_annotation))
        .unwrap_or(TypeExpr::Void);
    TypeExprFnSig {
        params,
        ret: Box::new(ret),
        this_ty,
    }
}

fn lower_formal_params(params: &FormalParameters<'_>) -> Vec<TypeExprParam> {
    lower_formal_params_with_this(params).0
}

fn lower_formal_params_with_this(
    params: &FormalParameters<'_>,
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
            .map(|a| lower_ts_type(&a.type_annotation))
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
            .map(|a| lower_ts_type(&a.type_annotation))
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

fn property_key_name(key: &PropertyKey<'_>) -> Option<Box<str>> {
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

fn lower_qualified_value_ref(name: &TSTypeName<'_>) -> TypeExpr {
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
    match ty {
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
                let norm = if n.value == 0.0 {
                    0.0f64.to_bits()
                } else {
                    n.value.to_bits()
                };
                TypeExpr::NumberLit(norm)
            }
            TSLiteral::StringLiteral(s) => {
                TypeExpr::StringLit(s.value.as_str().unwrap_or_default().into())
            }
            TSLiteral::UnaryExpression(u) if u.operator == UnaryOperator::UnaryNegation => {
                if let oxc_ast::ast::Expression::NumericLiteral(n) = &u.argument {
                    TypeExpr::NumberLit((-n.value).to_bits())
                } else {
                    TypeExpr::Number
                }
            }
            TSLiteral::BigIntLiteral(_) => TypeExpr::BigInt,
            TSLiteral::TemplateLiteral(_) => TypeExpr::UnsupportedDts,
            _ => TypeExpr::Any,
        },
        TSType::TSUnionType(u) => TypeExpr::Union(u.types.iter().map(lower_ts_type).collect()),
        TSType::TSIntersectionType(i) => {
            TypeExpr::Intersection(i.types.iter().map(lower_ts_type).collect())
        }
        TSType::TSArrayType(a) => TypeExpr::Array(Box::new(lower_ts_type(&a.element_type))),
        TSType::TSTupleType(t) => {
            let items = t
                .element_types
                .iter()
                .map(|elem| match elem.as_ts_type() {
                    Some(inner) => lower_ts_type(inner),
                    None => TypeExpr::Any,
                })
                .collect();
            TypeExpr::Tuple(items)
        }
        TSType::TSTypeLiteral(lit) => lower_ts_signatures(&lit.members),
        TSType::TSFunctionType(f) => {
            let (params, this_ty) = lower_formal_params_with_this(&f.params);
            TypeExpr::Function(TypeExprFnSig {
                params,
                ret: Box::new(lower_ts_type(&f.return_type.type_annotation)),
                this_ty,
            })
        }
        TSType::TSConstructorType(c) => {
            let (params, this_ty) = lower_formal_params_with_this(&c.params);
            TypeExpr::Function(TypeExprFnSig {
                params,
                ret: Box::new(lower_ts_type(&c.return_type.type_annotation)),
                this_ty,
            })
        }
        TSType::TSTypeReference(r) => {
            let name = ts_type_name_str(&r.type_name);
            let args: Vec<TypeExpr> = r
                .type_arguments
                .as_ref()
                .map(|a| a.params.iter().map(lower_ts_type).collect())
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
            TSTypeOperatorOperator::Keyof => {
                TypeExpr::KeyOf(Box::new(lower_ts_type(&op.type_annotation)))
            }
            TSTypeOperatorOperator::Readonly => {
                TypeExpr::Readonly(Box::new(lower_ts_type(&op.type_annotation)))
            }
            TSTypeOperatorOperator::Unique => lower_ts_type(&op.type_annotation),
        },
        TSType::TSIndexedAccessType(idx) => TypeExpr::IndexedAccess(
            Box::new(lower_ts_type(&idx.object_type)),
            Box::new(lower_ts_type(&idx.index_type)),
        ),
        TSType::TSParenthesizedType(p) => lower_ts_type(&p.type_annotation),
        TSType::JSDocNullableType(n) => {
            TypeExpr::Union(vec![lower_ts_type(&n.type_annotation), TypeExpr::Null])
        }
        TSType::JSDocNonNullableType(n) => lower_ts_type(&n.type_annotation),
        TSType::TSConditionalType(_)
        | TSType::TSMappedType(_)
        | TSType::TSTemplateLiteralType(_)
        | TSType::TSInferType(_)
        | TSType::TSTypeQuery(_)
        | TSType::TSImportType(_) => TypeExpr::UnsupportedDts,
        _ => TypeExpr::UnsupportedDts,
    }
}
