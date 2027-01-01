use std::collections::HashSet;

use lyze_db::{Db, FileKind, JsUnit, SourceFile};
use lyze_hir::{
    BindingId, ClassData, Expr, HirSourceMap, HirUnit, JsDocInfo, Stmt, TypeExpr, unit_hir,
};
use lyze_resolve::{ResolutionResult, ResolveMode, resolve_specifier};
use lyze_types::{DynamicReason, ExportedNominalDef, ExportedTy};

use crate::{Diagnostic, Severity};

use super::{
    AnalysisMode, HostContext, build_namespace_export, html_host_of, lookup_export, merge_nominals,
    module_summary_with_mode, resolve_module_target, stmt_span, target_file_preferring_dts,
};

pub(crate) fn collect_jsdoc_import_refs(hir: &HirUnit) -> Vec<(Box<str>, Option<Box<str>>)> {
    let mut out = Vec::new();
    for (_, info) in &hir.binding_jsdoc {
        collect_jsdoc_info_imports(info, &mut out);
    }
    for (_, info) in &hir.expr_jsdoc {
        collect_jsdoc_info_imports(info, &mut out);
    }
    for td in &hir.typedefs {
        collect_type_expr_imports(&td.ty, &mut out);
    }
    for stmt in &hir.stmts {
        if let Stmt::ClassDecl(class) = stmt {
            collect_class_jsdoc_imports(class, &mut out);
        }
    }
    for expr in &hir.exprs {
        if let Expr::Class(class) = expr {
            collect_class_jsdoc_imports(class, &mut out);
        }
    }
    out
}

fn collect_class_jsdoc_imports(class: &ClassData, out: &mut Vec<(Box<str>, Option<Box<str>>)>) {
    if let Some(info) = &class.constructor_jsdoc {
        collect_jsdoc_info_imports(info, out);
    }
    for field in &class.fields {
        if let Some(info) = &field.jsdoc {
            collect_jsdoc_info_imports(info, out);
        }
    }
    for method in &class.methods {
        if let Some(info) = &method.jsdoc {
            collect_jsdoc_info_imports(info, out);
        }
    }
}

fn collect_jsdoc_info_imports(info: &JsDocInfo, out: &mut Vec<(Box<str>, Option<Box<str>>)>) {
    if let Some(ty) = &info.type_ann {
        collect_type_expr_imports(ty, out);
    }
    for param in &info.params {
        if let Some(ty) = &param.ty {
            collect_type_expr_imports(ty, out);
        }
    }
    if let Some(ret) = &info.returns {
        collect_type_expr_imports(ret, out);
    }
    for t in &info.throws {
        collect_type_expr_imports(t, out);
    }
    if let Some(this_ty) = &info.this_ty {
        collect_type_expr_imports(this_ty, out);
    }
    if let Some(ext_ty) = &info.extends_ty {
        collect_type_expr_imports(ext_ty, out);
    }
    for td in &info.template_defs {
        if let Some(c) = &td.constraint {
            collect_type_expr_imports(c, out);
        }
        if let Some(d) = &td.default {
            collect_type_expr_imports(d, out);
        }
    }
}

const MAX_RECURSION_DEPTH: u32 = 256;

fn collect_type_expr_imports(expr: &TypeExpr, out: &mut Vec<(Box<str>, Option<Box<str>>)>) {
    collect_type_expr_imports_depth(expr, out, 0);
}

fn collect_type_expr_imports_depth(
    expr: &TypeExpr,
    out: &mut Vec<(Box<str>, Option<Box<str>>)>,
    depth: u32,
) {
    if depth >= MAX_RECURSION_DEPTH {
        return;
    }
    let next = depth + 1;
    let collect_type_expr_imports = |e: &TypeExpr, o: &mut Vec<(Box<str>, Option<Box<str>>)>| {
        collect_type_expr_imports_depth(e, o, next);
    };
    match expr {
        TypeExpr::Import {
            specifier,
            qualifier,
            args,
        } => {
            out.push((specifier.clone(), qualifier.clone()));
            for arg in args {
                collect_type_expr_imports(arg, out);
            }
        }
        TypeExpr::Named { args, .. } => {
            for arg in args {
                collect_type_expr_imports(arg, out);
            }
        }
        TypeExpr::Array(inner)
        | TypeExpr::Promise(inner)
        | TypeExpr::Set(inner)
        | TypeExpr::Partial(inner)
        | TypeExpr::Required(inner)
        | TypeExpr::Readonly(inner)
        | TypeExpr::KeyOf(inner) => collect_type_expr_imports(inner, out),
        TypeExpr::Map(a, b)
        | TypeExpr::Record(a, b)
        | TypeExpr::Pick(a, b)
        | TypeExpr::Omit(a, b)
        | TypeExpr::IndexedAccess(a, b) => {
            collect_type_expr_imports(a, out);
            collect_type_expr_imports(b, out);
        }
        TypeExpr::Tuple(items) | TypeExpr::Union(items) | TypeExpr::Intersection(items) => {
            for item in items {
                collect_type_expr_imports(item, out);
            }
        }
        TypeExpr::Object {
            props,
            index_sig,
            ctor_sig,
        } => {
            for p in props {
                collect_type_expr_imports(&p.ty, out);
            }
            if let Some(idx) = index_sig {
                collect_type_expr_imports(idx, out);
            }
            if let Some(ctor) = ctor_sig {
                for p in &ctor.params {
                    collect_type_expr_imports(&p.ty, out);
                }
                collect_type_expr_imports(&ctor.ret, out);
            }
        }
        TypeExpr::Function(sig) => {
            for p in &sig.params {
                collect_type_expr_imports(&p.ty, out);
            }
            collect_type_expr_imports(&sig.ret, out);
        }
        TypeExpr::Overloaded(sigs) => {
            for sig in sigs {
                for p in &sig.params {
                    collect_type_expr_imports(&p.ty, out);
                }
                collect_type_expr_imports(&sig.ret, out);
            }
        }
        TypeExpr::TypePredicate {
            ty: Some(inner), ..
        } => collect_type_expr_imports(inner, out),
        _ => {}
    }
}

pub(crate) fn resolve_unit_jsdoc_imports<'db>(
    db: &'db dyn Db,
    from_file: SourceFile,
    hir: &HirUnit,
    host_ctx: HostContext<'db>,
    mode: AnalysisMode,
    imported_nominals: &mut Vec<std::sync::Arc<ExportedNominalDef>>,
) -> Vec<(Box<str>, Option<Box<str>>, ExportedTy)> {
    let refs = collect_jsdoc_import_refs(hir);
    if refs.is_empty() {
        return Vec::new();
    }
    let html_host = html_host_of(db, host_ctx);
    let mut seen: HashSet<(Box<str>, Option<Box<str>>)> = HashSet::new();
    let mut out = Vec::new();
    for (spec, qual) in refs {
        if !seen.insert((spec.clone(), qual.clone())) {
            continue;
        }
        if let ResolutionResult::LocalFile(path) =
            resolve_module_target(db, from_file, &spec, html_host)
            && let Some(target) = target_file_preferring_dts(db, &path)
        {
            let target_summary = module_summary_with_mode(db, target, host_ctx, mode);
            merge_nominals(imported_nominals, &target_summary.nominals);
            let ty = if let Some(q) = &qual {
                let first = q.split('.').next().unwrap_or(q);
                if let Some(t) = lookup_export(&target_summary.exports, first) {
                    match (**t).clone() {
                        ExportedTy::Callable(c) => {
                            if let Some(proto) = c.prototype_ty {
                                *proto
                            } else if c.call_sigs.is_empty()
                                && let Some(sig) = c.ctor_sigs.first()
                            {
                                (*sig.ret).clone()
                            } else {
                                ExportedTy::Callable(c)
                            }
                        }
                        other => other,
                    }
                } else if let Some(t) = lookup_export(&target_summary.type_exports, first) {
                    (**t).clone()
                } else {
                    ExportedTy::Dynamic(DynamicReason::UnsupportedDts)
                }
            } else {
                build_namespace_export(&target_summary.exports)
            };
            out.push((spec, qual, ty));
        }
    }
    out
}

pub(crate) fn resolve_unit_requires<'db>(
    db: &'db dyn Db,
    from_file: SourceFile,
    hir: &HirUnit,
    host_ctx: HostContext<'db>,
    mode: AnalysisMode,
    imported_nominals: &mut Vec<std::sync::Arc<ExportedNominalDef>>,
) -> Vec<(Box<str>, ExportedTy)> {
    let mut seen: HashSet<Box<str>> = HashSet::new();
    let mut requires = Vec::new();
    for expr in &hir.exprs {
        if let Expr::Call { callee, args, .. } = expr
            && args.len() == 1
            && let Expr::Ident { ref_id } = hir.exprs[callee.0 as usize]
            && hir.references[ref_id.0 as usize].resolved.is_none()
            && hir.references[ref_id.0 as usize].name.as_ref() == "require"
            && let Expr::Str(spec) = &hir.exprs[args[0].expr_id().0 as usize]
        {
            if !seen.insert(spec.clone()) {
                continue;
            }
            if let Some(node_ns) = lyze_types::node_builtin_exports(spec) {
                let ty = lookup_export(&node_ns, "default")
                    .map(|t| (**t).clone())
                    .unwrap_or_else(|| build_namespace_export(&node_ns));
                requires.push((spec.clone(), ty));
            } else {
                match resolve_specifier(db, from_file, spec, ResolveMode::Cjs, None) {
                    ResolutionResult::LocalFile(path) => {
                        if let Some(target) = target_file_preferring_dts(db, &path) {
                            let target_summary =
                                module_summary_with_mode(db, target, host_ctx, mode);
                            merge_nominals(imported_nominals, &target_summary.nominals);
                            let ty = lookup_export(&target_summary.exports, "default")
                                .map(|t| (**t).clone())
                                .or_else(|| {
                                    if target_summary.exports.is_empty() {
                                        None
                                    } else {
                                        Some(build_namespace_export(&target_summary.exports))
                                    }
                                })
                                .unwrap_or(ExportedTy::Dynamic(DynamicReason::Unresolved));
                            requires.push((spec.clone(), ty));
                        } else {
                            requires.push((
                                spec.clone(),
                                ExportedTy::Dynamic(DynamicReason::Unresolved),
                            ));
                        }
                    }
                    ResolutionResult::NodeBuiltin(canonical) => {
                        let node_spec = format!("node:{canonical}");
                        let ty = lyze_types::node_builtin_exports(&node_spec)
                            .and_then(|ns| {
                                lookup_export(&ns, "default")
                                    .map(|t| (**t).clone())
                                    .or_else(|| {
                                        (!ns.is_empty()).then(|| build_namespace_export(&ns))
                                    })
                            })
                            .unwrap_or(ExportedTy::Dynamic(DynamicReason::Unresolved));
                        requires.push((spec.clone(), ty));
                    }
                    ResolutionResult::ExternalUrl(_) => {
                        requires.push((
                            spec.clone(),
                            ExportedTy::Dynamic(DynamicReason::ExternalUrl),
                        ));
                    }
                    ResolutionResult::Unresolved => {
                        requires
                            .push((spec.clone(), ExportedTy::Dynamic(DynamicReason::Unresolved)));
                    }
                }
            }
        }
    }
    requires
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn resolve_unit_imports<'db>(
    db: &'db dyn Db,
    from_file: SourceFile,
    hir: &HirUnit,
    source_map: Option<&HirSourceMap>,
    base_offset: u32,
    host_ctx: HostContext<'db>,
    mode: AnalysisMode,
    mut diagnostics: Option<&mut Vec<Diagnostic>>,
    imported_nominals: &mut Vec<std::sync::Arc<ExportedNominalDef>>,
    imported_regexes: &mut Vec<(BindingId, Box<str>, Box<str>)>,
) -> Vec<(BindingId, ExportedTy)> {
    let html_host = html_host_of(db, host_ctx);
    let mut imported_types = Vec::new();

    for &stmt_id in &hir.root_stmts {
        match &hir.stmts[stmt_id.0 as usize] {
            Stmt::ImportDecl { source, specifiers } => {
                let res = resolve_module_target(db, from_file, source, html_host);
                match res {
                    ResolutionResult::LocalFile(path) => {
                        if let Some(target) = target_file_preferring_dts(db, &path) {
                            let target_summary =
                                module_summary_with_mode(db, target, host_ctx, mode);
                            merge_nominals(imported_nominals, &target_summary.nominals);
                            let check_exports = if diagnostics.is_some() {
                                let target_hir = unit_hir(db, JsUnit::Standalone(target));
                                !target_hir.has_syntax_errors
                                    && (target_hir.is_module || target.kind(db) == FileKind::Dts)
                            } else {
                                false
                            };

                            for spec in specifiers {
                                if spec.imported.as_ref() == "*" {
                                    imported_types.push((
                                        spec.local,
                                        build_namespace_export(&target_summary.exports),
                                    ));
                                } else if let Some(ty) =
                                    lookup_export(&target_summary.exports, &spec.imported)
                                {
                                    imported_types.push((spec.local, (**ty).clone()));
                                    if let Some((_, p, f)) = target_summary
                                        .regex_exports
                                        .iter()
                                        .find(|(n, _, _)| n.as_ref() == spec.imported.as_ref())
                                    {
                                        imported_regexes.push((spec.local, p.clone(), f.clone()));
                                    }
                                } else if spec.imported.as_ref() == "default"
                                    && target.kind(db) == FileKind::Dts
                                    && !target_summary.exports.is_empty()
                                {
                                    imported_types.push((
                                        spec.local,
                                        build_namespace_export(&target_summary.exports),
                                    ));
                                } else if target_summary.is_provisional_cycle {
                                    imported_types.push((spec.local, ExportedTy::Never));
                                } else {
                                    if check_exports && let Some(diags) = diagnostics.as_deref_mut()
                                    {
                                        diags.push(Diagnostic {
                                            code: "unresolved-export",
                                            severity: Severity::Error,
                                            message: format!(
                                                "Module '{}' has no exported member '{}'",
                                                source, spec.imported
                                            ),
                                            span: stmt_span(source_map, stmt_id, base_offset),
                                            help: None,
                                            labels: Vec::new(),
                                        });
                                    }
                                    imported_types.push((
                                        spec.local,
                                        ExportedTy::Dynamic(DynamicReason::UnannotatedParam),
                                    ));
                                }
                            }
                        } else {
                            for spec in specifiers {
                                imported_types.push((
                                    spec.local,
                                    ExportedTy::Dynamic(DynamicReason::UnannotatedParam),
                                ));
                            }
                        }
                    }
                    ResolutionResult::NodeBuiltin(canonical) => {
                        let node_spec = format!("node:{canonical}");
                        if let Some(node_ns) = lyze_types::node_builtin_exports(&node_spec) {
                            for spec in specifiers {
                                if spec.imported.as_ref() == "*" {
                                    imported_types
                                        .push((spec.local, build_namespace_export(&node_ns)));
                                } else if let Some(ty) = lookup_export(&node_ns, &spec.imported) {
                                    imported_types.push((spec.local, (**ty).clone()));
                                } else {
                                    imported_types.push((
                                        spec.local,
                                        ExportedTy::Dynamic(DynamicReason::Unresolved),
                                    ));
                                }
                            }
                        } else {
                            for spec in specifiers {
                                imported_types.push((
                                    spec.local,
                                    ExportedTy::Dynamic(DynamicReason::Unresolved),
                                ));
                            }
                        }
                    }
                    ResolutionResult::ExternalUrl(_) => {
                        for spec in specifiers {
                            imported_types.push((
                                spec.local,
                                ExportedTy::Dynamic(DynamicReason::ExternalUrl),
                            ));
                        }
                    }
                    ResolutionResult::Unresolved => {
                        if let Some(diags) = diagnostics.as_deref_mut() {
                            diags.push(Diagnostic {
                                code: "unresolved-import",
                                severity: Severity::Error,
                                message: format!("Cannot resolve module '{source}'"),
                                span: stmt_span(source_map, stmt_id, base_offset),
                                help: None,
                                labels: Vec::new(),
                            });
                        }
                        for spec in specifiers {
                            imported_types.push((spec.local, ExportedTy::Error));
                        }
                    }
                }
            }
            Stmt::ExportNamed {
                source: Some(source),
                specifiers,
                ..
            } => {
                let res = resolve_module_target(db, from_file, source, html_host);
                match res {
                    ResolutionResult::LocalFile(path) => {
                        if let Some(target) = target_file_preferring_dts(db, &path) {
                            let target_summary =
                                module_summary_with_mode(db, target, host_ctx, mode);
                            if diagnostics.is_some() {
                                let target_hir = unit_hir(db, JsUnit::Standalone(target));
                                if !target_hir.has_syntax_errors
                                    && (target_hir.is_module || target.kind(db) == FileKind::Dts)
                                {
                                    for (local, _, _) in specifiers {
                                        if lookup_export(&target_summary.exports, local).is_none()
                                            && let Some(diags) = diagnostics.as_deref_mut()
                                        {
                                            diags.push(Diagnostic {
                                                code: "unresolved-export",
                                                severity: Severity::Error,
                                                message: format!(
                                                    "Module '{}' has no exported member '{}'",
                                                    source, local
                                                ),
                                                span: stmt_span(source_map, stmt_id, base_offset),
                                                help: None,
                                                labels: Vec::new(),
                                            });
                                        }
                                    }
                                }
                            }
                        }
                    }
                    ResolutionResult::NodeBuiltin(_) | ResolutionResult::ExternalUrl(_) => {}
                    ResolutionResult::Unresolved => {
                        if let Some(diags) = diagnostics.as_deref_mut() {
                            diags.push(Diagnostic {
                                code: "unresolved-import",
                                severity: Severity::Error,
                                message: format!("Cannot resolve module '{source}'"),
                                span: stmt_span(source_map, stmt_id, base_offset),
                                help: None,
                                labels: Vec::new(),
                            });
                        }
                    }
                }
            }
            Stmt::ExportAll { source, .. } => {
                let res = resolve_module_target(db, from_file, source, html_host);
                if matches!(res, ResolutionResult::Unresolved)
                    && let Some(diags) = diagnostics.as_deref_mut()
                {
                    diags.push(Diagnostic {
                        code: "unresolved-import",
                        severity: Severity::Error,
                        message: format!("Cannot resolve module '{source}'"),
                        span: stmt_span(source_map, stmt_id, base_offset),
                        help: None,
                        labels: Vec::new(),
                    });
                }
            }
            _ => {}
        }
    }

    imported_types
}
