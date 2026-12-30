use std::collections::HashSet;

use lyze_db::{Db, FileKind, JsUnit, SourceFile};
use lyze_hir::{BindingId, Expr, HirSourceMap, HirUnit, Stmt, unit_hir};
use lyze_resolve::{ResolutionResult, ResolveMode, resolve_specifier};
use lyze_types::{DynamicReason, ExportedNominalDef, ExportedTy};

use crate::{Diagnostic, Severity};

use super::{
    HostContext, build_namespace_export, html_host_of, lookup_export, merge_nominals,
    module_summary, resolve_module_target, stmt_span, target_file_preferring_dts,
};

pub(crate) fn resolve_unit_requires<'db>(
    db: &'db dyn Db,
    from_file: SourceFile,
    hir: &HirUnit,
    host_ctx: HostContext<'db>,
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
            if spec.starts_with('.') {
                match resolve_specifier(db, from_file, spec, ResolveMode::Cjs, None) {
                    ResolutionResult::LocalFile(path) => {
                        if let Some(target) = target_file_preferring_dts(db, &path) {
                            let target_summary = module_summary(db, target, host_ctx);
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
            } else {
                requires.push((
                    spec.clone(),
                    ExportedTy::Dynamic(DynamicReason::ExternalUrl),
                ));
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
                            let target_summary = module_summary(db, target, host_ctx);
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
                            let target_summary = module_summary(db, target, host_ctx);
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
                    ResolutionResult::ExternalUrl(_) => {}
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
