use std::collections::{BTreeMap, HashSet};
use std::sync::Arc;

use lyze_db::{Db, FileKind, JsUnit, SourceFile};
use lyze_hir::{BindingId, BindingKind, Expr, HirSourceMap, HirUnit, Stmt, TextSpan, unit_hir};
use lyze_resolve::{ResolutionResult, ResolveMode, resolve_specifier};
use lyze_types::{
    DynamicReason, EnvKind, ExportedNominalDef, ExportedObjectTy, ExportedPropTy, ExportedTy,
    InferOptions, infer_dts_exports, infer_unit,
};

use crate::{Diagnostic, Severity, path_file_hash, standalone_env_kind};

#[path = "modules_host.rs"]
mod modules_host;

pub(crate) use modules_host::canonical_importmap_host;
use modules_host::collect_module_specifiers;
pub use modules_host::host_context_for_file;

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum HostContextKind {
    Standalone,
    HtmlHost(SourceFile),
}

#[salsa::interned]
pub struct HostContext<'db> {
    pub kind: HostContextKind,
}

#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct ModuleSummary {
    pub exports: Vec<(Box<str>, ExportedTy)>,
    pub nominals: Vec<ExportedNominalDef>,
    pub regex_exports: Vec<(Box<str>, Box<str>, Box<str>)>,
}

#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct ClassicScriptSummary {
    pub top_level_decls: Vec<(Box<str>, BindingKind, ExportedTy)>,
}

fn build_namespace_export(exports: &[(Box<str>, ExportedTy)]) -> ExportedTy {
    let properties = exports
        .iter()
        .map(|(name, ty)| ExportedPropTy {
            name: name.clone(),
            ty: ty.clone(),
            optional: false,
            readonly: true,
            visibility: lyze_types::PropVisibility::Public,
        })
        .collect();
    ExportedTy::Object(ExportedObjectTy {
        properties,
        string_index: None,
        number_index: None,
        nominal: None,
        init_fields: Vec::new(),
        open: false,
    })
}

fn lookup_export<'a>(exports: &'a [(Box<str>, ExportedTy)], name: &str) -> Option<&'a ExportedTy> {
    exports
        .iter()
        .find(|(export_name, _)| export_name.as_ref() == name)
        .map(|(_, ty)| ty)
}

fn html_host_of<'db>(db: &'db dyn Db, host_ctx: HostContext<'db>) -> Option<SourceFile> {
    match host_ctx.kind(db) {
        HostContextKind::Standalone => None,
        HostContextKind::HtmlHost(html) => Some(*html),
    }
}

fn module_summary_cycle_initial<'db>(
    _db: &'db dyn Db,
    _id: salsa::Id,
    last_provisional_value: Option<&Arc<ModuleSummary>>,
    _file: SourceFile,
    _host_ctx: HostContext<'db>,
) -> Arc<ModuleSummary> {
    last_provisional_value.cloned().unwrap_or_default()
}

fn module_summary_cycle_fn<'db>(
    _db: &'db dyn Db,
    cycle: &salsa::Cycle,
    last_provisional_value: &Arc<ModuleSummary>,
    value: Arc<ModuleSummary>,
    _file: SourceFile,
    _host_ctx: HostContext<'db>,
) -> Arc<ModuleSummary> {
    if cycle.iteration() >= 4 {
        return last_provisional_value.clone();
    }
    value
}

fn find_sibling_dts(db: &dyn Db, path: &std::path::Path) -> Option<SourceFile> {
    let ext = path.extension()?.to_str()?;
    let dts_ext = match ext.to_ascii_lowercase().as_str() {
        "js" | "jsx" => "d.ts",
        "mjs" => "d.mts",
        "cjs" => "d.cts",
        _ => return None,
    };
    let candidate = path.with_extension(dts_ext);
    db.file_for_path(&candidate)
}

fn resolve_module_target(
    db: &dyn Db,
    from_file: SourceFile,
    source: &str,
    html_host: Option<SourceFile>,
) -> ResolutionResult {
    let res = resolve_specifier(db, from_file, source, ResolveMode::Types, html_host);
    if matches!(res, ResolutionResult::LocalFile(_)) {
        return res;
    }
    let esm = resolve_specifier(db, from_file, source, ResolveMode::Esm, html_host);
    if matches!(esm, ResolutionResult::LocalFile(_)) {
        return esm;
    }
    if let Some(stem) = source
        .strip_suffix(".js")
        .or_else(|| source.strip_suffix(".jsx"))
        .or_else(|| source.strip_suffix(".mjs"))
        .or_else(|| source.strip_suffix(".cjs"))
    {
        for ext in [".d.ts", ".d.mts", ".d.cts"] {
            let candidate = format!("{stem}{ext}");
            let dts_res =
                resolve_specifier(db, from_file, &candidate, ResolveMode::Types, html_host);
            if matches!(dts_res, ResolutionResult::LocalFile(_)) {
                return dts_res;
            }
        }
    }
    esm
}

fn target_file_preferring_dts(db: &dyn Db, path: &std::path::Path) -> Option<SourceFile> {
    if let Some(dts) = find_sibling_dts(db, path) {
        return Some(dts);
    }
    db.file_for_path(path)
}

fn is_importmap_sensitive_specifier(spec: &str) -> bool {
    !spec.starts_with('.')
        && !spec.starts_with("http://")
        && !spec.starts_with("https://")
        && !spec.starts_with("node:")
}

fn file_depends_on_html_host(db: &dyn Db, file: SourceFile) -> bool {
    let mut visited = HashSet::new();
    let mut stack = vec![file];
    while let Some(cur) = stack.pop() {
        if !visited.insert(cur) {
            continue;
        }
        if cur.kind(db) == FileKind::Dts {
            continue;
        }
        let hir = unit_hir(db, JsUnit::Standalone(cur));
        for spec in collect_module_specifiers(&hir) {
            if is_importmap_sensitive_specifier(&spec) {
                return true;
            }
            if spec.starts_with('.')
                && let ResolutionResult::LocalFile(path) =
                    resolve_specifier(db, cur, &spec, ResolveMode::Esm, None)
                && let Some(next) = db.file_for_path(&path)
            {
                stack.push(next);
            }
        }
    }
    false
}

fn merge_nominals(dst: &mut Vec<ExportedNominalDef>, src: &[ExportedNominalDef]) {
    if src.is_empty() {
        return;
    }
    let mut seen: HashSet<lyze_types::NominalKey> = dst.iter().map(|def| def.key.clone()).collect();
    for def in src {
        if seen.insert(def.key.clone()) {
            dst.push(def.clone());
        }
    }
}

#[salsa::tracked(
    cycle_fn = module_summary_cycle_fn,
    cycle_initial = module_summary_cycle_initial
)]
pub fn module_summary<'db>(
    db: &'db dyn Db,
    file: SourceFile,
    host_ctx: HostContext<'db>,
) -> Arc<ModuleSummary> {
    if matches!(host_ctx.kind(db), HostContextKind::HtmlHost(_))
        && !file_depends_on_html_host(db, file)
    {
        let standalone = HostContext::new(db, HostContextKind::Standalone);
        return module_summary(db, file, standalone).clone();
    }
    let unit = JsUnit::Standalone(file);
    let hir = unit_hir(db, unit);
    if file.kind(db) == FileKind::Dts {
        let mut exports = infer_dts_exports(&hir);
        exports.sort_by(|a, b| a.0.cmp(&b.0));
        return Arc::new(ModuleSummary {
            exports,
            nominals: Vec::new(),
            regex_exports: Vec::new(),
        });
    }
    let html_host = html_host_of(db, host_ctx);

    let mut imported_nominals = Vec::new();
    let mut imported_regexes = Vec::new();
    let imported_types = resolve_unit_imports(
        db,
        file,
        &hir,
        None,
        0,
        host_ctx,
        None,
        &mut imported_nominals,
        &mut imported_regexes,
    );
    let cjs_requires = resolve_unit_requires(db, file, &hir, host_ctx, &mut imported_nominals);

    let env = match html_host {
        Some(_) => EnvKind::Browser,
        None => standalone_env_kind(db, file, file.kind(db)),
    };

    let interface_only = file.text(db).len() > 256 * 1024;
    let inference = infer_unit(
        &hir,
        &InferOptions {
            strict: false,
            env,
            file_hash: path_file_hash(db, file),
            external_globals: Vec::new(),
            imported_nominals: imported_nominals.clone(),
            imported_types,
            imported_regexes,
            cjs_requires,
            html_dom: None,
            trace_flow: false,
            interface_only,
        },
    );

    let mut nominals = imported_nominals;
    merge_nominals(&mut nominals, &inference.exported_nominals);

    let mut exports: BTreeMap<Box<str>, ExportedTy> = inference.exports.into_iter().collect();
    let mut regex_exports: BTreeMap<Box<str>, (Box<str>, Box<str>)> = inference
        .exported_regexes
        .into_iter()
        .map(|(n, p, f)| (n, (p, f)))
        .collect();

    for &stmt_id in &hir.root_stmts {
        match &hir.stmts[stmt_id.0 as usize] {
            Stmt::ExportNamed {
                source: Some(source),
                specifiers,
                ..
            } => match resolve_module_target(db, file, source, html_host) {
                ResolutionResult::LocalFile(path) => {
                    if let Some(target) = target_file_preferring_dts(db, &path) {
                        let target_summary = module_summary(db, target, host_ctx);
                        merge_nominals(&mut nominals, &target_summary.nominals);
                        for (local, exported, _) in specifiers {
                            let ty = lookup_export(&target_summary.exports, local)
                                .cloned()
                                .unwrap_or(ExportedTy::Dynamic(DynamicReason::UnannotatedParam));
                            exports.insert(exported.clone(), ty);
                            if let Some((_, p, f)) = target_summary
                                .regex_exports
                                .iter()
                                .find(|(n, _, _)| n.as_ref() == local.as_ref())
                            {
                                regex_exports.insert(exported.clone(), (p.clone(), f.clone()));
                            }
                        }
                    } else {
                        for (_, exported, _) in specifiers {
                            exports.insert(
                                exported.clone(),
                                ExportedTy::Dynamic(DynamicReason::UnannotatedParam),
                            );
                        }
                    }
                }
                ResolutionResult::ExternalUrl(_) => {
                    for (_, exported, _) in specifiers {
                        exports.insert(
                            exported.clone(),
                            ExportedTy::Dynamic(DynamicReason::ExternalUrl),
                        );
                    }
                }
                ResolutionResult::Unresolved => {
                    for (_, exported, _) in specifiers {
                        exports.insert(exported.clone(), ExportedTy::Error);
                    }
                }
            },
            Stmt::ExportAll { source, exported } => {
                match resolve_module_target(db, file, source, html_host) {
                    ResolutionResult::LocalFile(path) => {
                        if let Some(target) = target_file_preferring_dts(db, &path) {
                            let target_summary = module_summary(db, target, host_ctx);
                            merge_nominals(&mut nominals, &target_summary.nominals);
                            if let Some(ns_name) = exported {
                                exports.insert(
                                    ns_name.clone(),
                                    build_namespace_export(&target_summary.exports),
                                );
                            } else {
                                for (name, ty) in &target_summary.exports {
                                    if name.as_ref() != "default" {
                                        exports.insert(name.clone(), ty.clone());
                                    }
                                }
                            }
                        }
                    }
                    ResolutionResult::ExternalUrl(_) => {
                        if let Some(ns_name) = exported {
                            exports.insert(
                                ns_name.clone(),
                                ExportedTy::Dynamic(DynamicReason::ExternalUrl),
                            );
                        }
                    }
                    ResolutionResult::Unresolved => {
                        if let Some(ns_name) = exported {
                            exports.insert(ns_name.clone(), ExportedTy::Error);
                        }
                    }
                }
            }
            _ => {}
        }
    }

    Arc::new(ModuleSummary {
        exports: exports.into_iter().collect(),
        nominals,
        regex_exports: regex_exports
            .into_iter()
            .map(|(n, (p, f))| (n, p, f))
            .collect(),
    })
}

#[salsa::tracked]
pub fn classic_script_summary(db: &dyn Db, file: SourceFile) -> Arc<ClassicScriptSummary> {
    let unit = JsUnit::Standalone(file);
    let hir = unit_hir(db, unit);
    let inference = infer_unit(
        &hir,
        &InferOptions {
            strict: false,
            env: EnvKind::Browser,
            file_hash: path_file_hash(db, file),
            external_globals: Vec::new(),
            imported_nominals: Vec::new(),
            imported_types: Vec::new(),
            imported_regexes: Vec::new(),
            cjs_requires: Vec::new(),
            html_dom: None,
            trace_flow: false,
            interface_only: false,
        },
    );

    let mut top_level_decls: Vec<(Box<str>, BindingKind, ExportedTy)> = hir
        .top_level_decls
        .iter()
        .map(|decl| {
            let ty = inference
                .binding_types
                .get(decl.binding.0 as usize)
                .map(|&id| lyze_types::export_ty(&inference.store, id))
                .unwrap_or(ExportedTy::Unknown);
            (decl.name.clone(), decl.kind, ty)
        })
        .collect();
    top_level_decls.sort_by(|a, b| a.0.cmp(&b.0));

    Arc::new(ClassicScriptSummary { top_level_decls })
}

fn stmt_span(
    source_map: Option<&HirSourceMap>,
    stmt_id: lyze_hir::StmtId,
    base_offset: u32,
) -> TextSpan {
    source_map
        .and_then(|sm| sm.stmt_spans.get(stmt_id.0 as usize))
        .copied()
        .unwrap_or_else(|| TextSpan::new(0, 0))
        .offset_by(base_offset)
}

pub(crate) fn resolve_unit_requires<'db>(
    db: &'db dyn Db,
    from_file: SourceFile,
    hir: &HirUnit,
    host_ctx: HostContext<'db>,
    imported_nominals: &mut Vec<ExportedNominalDef>,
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
                                .cloned()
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
    imported_nominals: &mut Vec<ExportedNominalDef>,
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
                                    imported_types.push((spec.local, ty.clone()));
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
