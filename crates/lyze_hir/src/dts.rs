use std::collections::{BTreeMap, BTreeSet};

use lyze_syntax::{DtsExport, TypeDefDecl, TypeExpr, TypeExprFnSig, TypeExprProp};
use oxc_ast::ast::{
    BindingPattern, Class, ClassElement, Declaration, ImportDeclarationSpecifier,
    MethodDefinitionKind, Program, Statement, TSInterfaceDeclaration, TSModuleReference,
    VariableDeclaration,
};

use crate::dts_types::{
    extract_type_params, lower_fn_sig, lower_formal_params, lower_qualified_value_ref,
    lower_ts_signatures, lower_ts_type, lower_ts_type_with_this, property_key_name,
};

type TypedefEntry = (TypeExpr, Vec<Box<str>>);

pub(crate) fn lower_dts_program(program: &Program<'_>) -> (Vec<TypeDefDecl>, Vec<DtsExport>) {
    let mut typedefs: BTreeMap<Box<str>, TypedefEntry> = BTreeMap::new();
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
                let (ty, templates) = lower_interface(iface);
                merge_typedef(&mut typedefs, iface.id.name.as_str().into(), ty, templates);
            }
            Statement::TSTypeAliasDeclaration(alias) => {
                let name: Box<str> = alias.id.name.as_str().into();
                let templates = extract_type_params(alias.type_parameters.as_deref());
                let ty = lower_ts_type_with_this(&alias.type_annotation, Some((&name, &templates)));
                typedefs.insert(name, (ty, templates));
            }
            Statement::VariableDeclaration(var_decl) => {
                lower_var_into(var_decl, &mut local_values);
            }
            Statement::FunctionDeclaration(func) => {
                if let Some(ident) = &func.id {
                    let name: Box<str> = ident.name.as_str().into();
                    let sig = lower_fn_sig(func, None);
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
                    let (ty, templates) = lower_interface(iface);
                    merge_typedef(&mut typedefs, name.clone(), ty.clone(), templates);
                    merge_export(&mut exports, name, ty, true);
                }
                Declaration::TSTypeAliasDeclaration(alias) => {
                    let name: Box<str> = alias.id.name.as_str().into();
                    let templates = extract_type_params(alias.type_parameters.as_deref());
                    let ty =
                        lower_ts_type_with_this(&alias.type_annotation, Some((&name, &templates)));
                    typedefs.insert(name.clone(), (ty.clone(), templates));
                    exports.insert(name, (ty, true));
                }
                Declaration::FunctionDeclaration(func) => {
                    if let Some(ident) = &func.id {
                        let name: Box<str> = ident.name.as_str().into();
                        let sig = lower_fn_sig(func, None);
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
                        let (inst_ty, ctor_ty, templates) = lower_class_types(class);
                        typedefs.insert(name.clone(), (inst_ty, templates));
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
                    let sig = lower_fn_sig(func, None);
                    exports.insert("default".into(), (TypeExpr::Function(sig), false));
                }
                oxc_ast::ast::ExportDefaultDeclarationKind::ClassDeclaration(class) => {
                    let (inst_ty, ctor_ty, templates) = lower_class_types(class);
                    if let Some(ident) = &class.id {
                        typedefs.insert(ident.name.as_str().into(), (inst_ty, templates));
                    }
                    exports.insert("default".into(), (ctor_ty, false));
                }
                oxc_ast::ast::ExportDefaultDeclarationKind::TSInterfaceDeclaration(iface) => {
                    let (ty, templates) = lower_interface(iface);
                    merge_typedef(
                        &mut typedefs,
                        iface.id.name.as_str().into(),
                        ty.clone(),
                        templates,
                    );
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
                    let (inst_ty, ctor_ty, templates) = lower_class_types(class);
                    typedefs.insert(name.clone(), (inst_ty, templates));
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
        } else if let Some((ty, _)) = typedefs.get(&local) {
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
        && let Some(ty) = local_values
            .get(&name)
            .or_else(|| typedefs.get(&name).map(|(t, _)| t))
    {
        exports.insert("default".into(), (ty.clone(), false));
    }
    if let Some(name) = export_assignment_name {
        if let Some(ty) = local_values
            .get(&name)
            .or_else(|| typedefs.get(&name).map(|(t, _)| t))
            .cloned()
        {
            exports.insert("default".into(), (ty.clone(), false));
            export_object_props(&ty, &typedefs, &mut exports);
        } else if imported_bindings.contains(&name) {
            exports.insert(
                "default".into(),
                (
                    TypeExpr::Named {
                        name,
                        args: Vec::new(),
                    },
                    false,
                ),
            );
        }
    }

    let typedef_list = typedefs
        .into_iter()
        .map(|(name, (ty, templates))| TypeDefDecl {
            name,
            ty,
            templates,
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

fn merge_typedef(
    map: &mut BTreeMap<Box<str>, TypedefEntry>,
    name: Box<str>,
    ty: TypeExpr,
    templates: Vec<Box<str>>,
) {
    if let Some((existing, existing_tpls)) = map.get_mut(&name) {
        *existing = merge_object_types(existing.clone(), ty);
        if existing_tpls.is_empty() && !templates.is_empty() {
            *existing_tpls = templates;
        }
    } else {
        map.insert(name, (ty, templates));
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
    typedefs: &BTreeMap<Box<str>, TypedefEntry>,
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
            if let Some((resolved, _)) = typedefs.get(name) {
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

fn lower_interface(iface: &TSInterfaceDeclaration<'_>) -> (TypeExpr, Vec<Box<str>>) {
    let name = iface.id.name.as_str();
    let templates = extract_type_params(iface.type_parameters.as_deref());
    let ty = lower_ts_signatures(&iface.body.body, Some((name, &templates)));
    (ty, templates)
}

fn lower_class_types(class: &Class<'_>) -> (TypeExpr, TypeExpr, Vec<Box<str>>) {
    let templates = extract_type_params(class.type_parameters.as_deref());
    let enc = class
        .id
        .as_ref()
        .map(|id| (id.name.as_str(), templates.as_slice()));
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
                        .map(|a| lower_ts_type_with_this(&a.type_annotation, enc))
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
                    ctor_params = lower_formal_params(&method.value.params, enc);
                } else if let Some(name) = property_key_name(&method.key) {
                    let sig = lower_fn_sig(&method.value, enc);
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
            args: templates
                .iter()
                .map(|t| TypeExpr::Named {
                    name: t.clone(),
                    args: Vec::new(),
                })
                .collect(),
        },
        None => inst.clone(),
    };
    let ctor_sig = TypeExprFnSig {
        params: ctor_params,
        ret: Box::new(ret),
        this_ty: None,
    };
    let ctor_ty = if static_props.is_empty() {
        TypeExpr::Function(ctor_sig)
    } else {
        TypeExpr::Object {
            props: static_props,
            index_sig: None,
            ctor_sig: Some(Box::new(ctor_sig)),
        }
    };
    (inst, ctor_ty, templates)
}
