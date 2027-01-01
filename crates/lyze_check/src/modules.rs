use std::collections::{BTreeMap, HashSet};
use std::sync::Arc;

use lyze_db::{Db, FileKind, JsUnit, SourceFile};
use lyze_hir::{BindingKind, HirSourceMap, Stmt, TextSpan, unit_hir};
use lyze_resolve::{ResolutionResult, ResolveMode, resolve_specifier};
use lyze_types::{
    DynamicReason, EnvKind, ExportedNamespace, ExportedNominalDef, ExportedTy, InferOptions,
    infer_dts_exports_with_imports_and_nominals, infer_unit,
};

use crate::{path_file_hash, standalone_env_kind};

#[path = "modules_host.rs"]
mod modules_host;
#[path = "modules_resolve.rs"]
mod modules_resolve;

pub(crate) use modules_host::canonical_importmap_host;
use modules_host::collect_module_specifiers;
pub use modules_host::host_context_for_file;
pub(crate) use modules_resolve::{
    collect_jsdoc_import_refs, resolve_unit_imports, resolve_unit_jsdoc_imports,
    resolve_unit_requires,
};

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum HostContextKind {
    Standalone,
    HtmlHost(SourceFile),
}

#[salsa::interned]
pub struct HostContext<'db> {
    pub kind: HostContextKind,
}

#[derive(Copy, Clone, Debug, Default, PartialEq, Eq, Hash)]
pub enum AnalysisMode {
    #[default]
    Default,
    Strict,
    Certified,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ModuleSummary {
    pub exports: ExportedNamespace,
    pub type_exports: ExportedNamespace,
    pub nominals: Vec<Arc<ExportedNominalDef>>,
    pub regex_exports: Vec<(Box<str>, Box<str>, Box<str>)>,
    pub is_provisional_cycle: bool,
}

impl Default for ModuleSummary {
    fn default() -> Self {
        Self {
            exports: Arc::from(Vec::new()),
            type_exports: Arc::from(Vec::new()),
            nominals: Vec::new(),
            regex_exports: Vec::new(),
            is_provisional_cycle: false,
        }
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct ClassicScriptSummary {
    pub top_level_decls: Vec<(Box<str>, BindingKind, ExportedTy)>,
    pub window_globals: Vec<(Box<str>, ExportedTy)>,
}

fn build_namespace_export(exports: &ExportedNamespace) -> ExportedTy {
    ExportedTy::Namespace(Arc::clone(exports))
}

fn lookup_export<'a>(exports: &'a ExportedNamespace, name: &str) -> Option<&'a Arc<ExportedTy>> {
    let idx = exports
        .binary_search_by(|(export_name, _)| export_name.as_ref().cmp(name))
        .ok()?;
    Some(&exports[idx].1)
}

fn html_host_of<'db>(db: &'db dyn Db, host_ctx: HostContext<'db>) -> Option<SourceFile> {
    match host_ctx.kind(db) {
        HostContextKind::Standalone => None,
        HostContextKind::HtmlHost(html) => Some(*html),
    }
}

fn join_exported_ty(a: &ExportedTy, b: &ExportedTy, depth: u32) -> ExportedTy {
    if a == b {
        return a.clone();
    }
    if matches!(a, ExportedTy::Never) {
        return b.clone();
    }
    if matches!(b, ExportedTy::Never) {
        return a.clone();
    }
    if depth >= 6 {
        return ExportedTy::Unknown;
    }
    if let (ExportedTy::Callable(ca), ExportedTy::Callable(cb)) = (a, b)
        && ca.call_sigs.len() == cb.call_sigs.len()
        && ca.call_sigs.len() == 1
        && ca.call_sigs[0].params.len() == cb.call_sigs[0].params.len()
        && ca.call_sigs[0].params == cb.call_sigs[0].params
        && ca.ctor_sigs.is_empty()
        && cb.ctor_sigs.is_empty()
    {
        let mut merged = ca.clone();
        let ret = join_exported_ty(&ca.call_sigs[0].ret, &cb.call_sigs[0].ret, depth + 1);
        *merged.call_sigs[0].ret = ret;
        return ExportedTy::Callable(merged);
    }
    let mut members = Vec::new();
    let mut push_unique = |ty: &ExportedTy| {
        if matches!(ty, ExportedTy::Never) {
            return;
        }
        if !members.contains(ty) {
            members.push(ty.clone());
        }
    };
    match a {
        ExportedTy::Union(items) => {
            for item in items {
                push_unique(item);
            }
        }
        other => push_unique(other),
    }
    match b {
        ExportedTy::Union(items) => {
            for item in items {
                push_unique(item);
            }
        }
        other => push_unique(other),
    }
    if members.is_empty() {
        ExportedTy::Never
    } else if members.len() == 1 {
        members.pop().unwrap_or(ExportedTy::Never)
    } else if members.len() > 16 {
        ExportedTy::Unknown
    } else {
        ExportedTy::Union(members)
    }
}

fn join_namespaces(a: &ExportedNamespace, b: &ExportedNamespace) -> ExportedNamespace {
    let mut map: BTreeMap<Box<str>, Arc<ExportedTy>> = BTreeMap::new();
    for (k, v) in a.iter() {
        map.insert(k.clone(), Arc::clone(v));
    }
    for (k, v) in b.iter() {
        map.entry(k.clone())
            .and_modify(|prev| {
                if prev.as_ref() != v.as_ref() {
                    *prev = Arc::new(join_exported_ty(prev, v, 0));
                }
            })
            .or_insert_with(|| Arc::clone(v));
    }
    map.into_iter().collect::<Vec<_>>().into()
}

fn module_summary_cycle_initial<'db>(
    _db: &'db dyn Db,
    _id: salsa::Id,
    last_provisional_value: Option<&Arc<ModuleSummary>>,
    _file: SourceFile,
    _host_ctx: HostContext<'db>,
    _mode: AnalysisMode,
) -> Arc<ModuleSummary> {
    last_provisional_value.cloned().unwrap_or_else(|| {
        Arc::new(ModuleSummary {
            is_provisional_cycle: true,
            ..ModuleSummary::default()
        })
    })
}

fn module_summary_cycle_fn<'db>(
    _db: &'db dyn Db,
    cycle: &salsa::Cycle,
    last_provisional_value: &Arc<ModuleSummary>,
    value: Arc<ModuleSummary>,
    _file: SourceFile,
    _host_ctx: HostContext<'db>,
    _mode: AnalysisMode,
) -> Arc<ModuleSummary> {
    if cycle.iteration() >= 3 {
        return last_provisional_value.clone();
    }
    if last_provisional_value.is_provisional_cycle {
        return value;
    }
    let exports = join_namespaces(&last_provisional_value.exports, &value.exports);
    let type_exports = join_namespaces(&last_provisional_value.type_exports, &value.type_exports);
    let mut nominals = last_provisional_value.nominals.clone();
    merge_nominals(&mut nominals, &value.nominals);
    let mut regex_map: BTreeMap<Box<str>, (Box<str>, Box<str>)> = last_provisional_value
        .regex_exports
        .iter()
        .map(|(n, p, f)| (n.clone(), (p.clone(), f.clone())))
        .collect();
    for (n, p, f) in &value.regex_exports {
        regex_map
            .entry(n.clone())
            .or_insert_with(|| (p.clone(), f.clone()));
    }
    Arc::new(ModuleSummary {
        exports,
        type_exports,
        nominals,
        regex_exports: regex_map.into_iter().map(|(n, (p, f))| (n, p, f)).collect(),
        is_provisional_cycle: false,
    })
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

#[salsa::tracked]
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

fn merge_nominals_with_seen(
    dst: &mut Vec<Arc<ExportedNominalDef>>,
    seen: &mut HashSet<lyze_types::NominalKey>,
    src: &[Arc<ExportedNominalDef>],
) {
    for def in src {
        if seen.insert(def.key.clone()) {
            dst.push(Arc::clone(def));
        }
    }
}

fn merge_nominals(dst: &mut Vec<Arc<ExportedNominalDef>>, src: &[Arc<ExportedNominalDef>]) {
    if src.is_empty() {
        return;
    }
    let mut seen: HashSet<lyze_types::NominalKey> = dst.iter().map(|def| def.key.clone()).collect();
    merge_nominals_with_seen(dst, &mut seen, src);
}

pub fn module_summary<'db>(
    db: &'db dyn Db,
    file: SourceFile,
    host_ctx: HostContext<'db>,
) -> Arc<ModuleSummary> {
    module_summary_with_mode(db, file, host_ctx, AnalysisMode::Default).clone()
}

#[salsa::tracked(
    cycle_fn = module_summary_cycle_fn,
    cycle_initial = module_summary_cycle_initial
)]
pub fn module_summary_with_mode<'db>(
    db: &'db dyn Db,
    file: SourceFile,
    host_ctx: HostContext<'db>,
    mode: AnalysisMode,
) -> Arc<ModuleSummary> {
    if matches!(host_ctx.kind(db), HostContextKind::HtmlHost(_))
        && !file_depends_on_html_host(db, file)
    {
        let standalone = HostContext::new(db, HostContextKind::Standalone);
        return module_summary_with_mode(db, file, standalone, mode).clone();
    }
    let unit = JsUnit::Standalone(file);
    let hir = unit_hir(db, unit);
    if file.kind(db) == FileKind::Dts {
        let html_host = html_host_of(db, host_ctx);
        let mut dts_imports: Vec<(Box<str>, ExportedTy)> = Vec::new();
        let mut imported_nominals: Vec<Arc<ExportedNominalDef>> = Vec::new();
        let mut imported_nom_seen: HashSet<lyze_types::NominalKey> = HashSet::new();
        for &stmt_id in &hir.root_stmts {
            if let Stmt::ImportDecl {
                source, specifiers, ..
            } = &hir.stmts[stmt_id.0 as usize]
                && let ResolutionResult::LocalFile(path) =
                    resolve_module_target(db, file, source, html_host)
                && let Some(target) = target_file_preferring_dts(db, &path)
                && target != file
            {
                let target_summary = module_summary_with_mode(db, target, host_ctx, mode);
                merge_nominals_with_seen(
                    &mut imported_nominals,
                    &mut imported_nom_seen,
                    &target_summary.nominals,
                );
                for spec in specifiers {
                    let local_name = hir.bindings[spec.local.0 as usize].name.clone();
                    let ty = if spec.imported.as_ref() == "*" {
                        Some(build_namespace_export(&target_summary.exports))
                    } else if let Some(found) =
                        lookup_export(&target_summary.exports, &spec.imported)
                    {
                        Some((**found).clone())
                    } else if spec.imported.as_ref() == "default"
                        && target.kind(db) == FileKind::Dts
                        && !target_summary.exports.is_empty()
                    {
                        Some(build_namespace_export(&target_summary.exports))
                    } else {
                        None
                    };
                    if let Some(ty) = ty {
                        dts_imports.push((local_name, ty));
                    }
                }
            }
        }
        let (dts_exports, exported_nominals) = infer_dts_exports_with_imports_and_nominals(
            &hir,
            &dts_imports,
            &imported_nominals,
            path_file_hash(db, file),
        );
        let mut nominals = imported_nominals;
        merge_nominals_with_seen(&mut nominals, &mut imported_nom_seen, &exported_nominals);
        let mut export_map: BTreeMap<Box<str>, ExportedTy> = dts_exports.into_iter().collect();
        for &stmt_id in &hir.root_stmts {
            match &hir.stmts[stmt_id.0 as usize] {
                Stmt::ExportNamed {
                    source: Some(source),
                    specifiers,
                    ..
                } => {
                    if let ResolutionResult::LocalFile(path) =
                        resolve_module_target(db, file, source, html_host)
                        && let Some(target) = target_file_preferring_dts(db, &path)
                        && target != file
                    {
                        let target_summary = module_summary_with_mode(db, target, host_ctx, mode);
                        merge_nominals_with_seen(
                            &mut nominals,
                            &mut imported_nom_seen,
                            &target_summary.nominals,
                        );
                        for (local, exported, _) in specifiers {
                            if let Some(ty) = lookup_export(&target_summary.exports, local) {
                                export_map
                                    .entry(exported.clone())
                                    .or_insert_with(|| (**ty).clone());
                            }
                        }
                    }
                }
                Stmt::ExportAll { source, exported } => {
                    if let ResolutionResult::LocalFile(path) =
                        resolve_module_target(db, file, source, html_host)
                        && let Some(target) = target_file_preferring_dts(db, &path)
                        && target != file
                    {
                        let target_summary = module_summary_with_mode(db, target, host_ctx, mode);
                        merge_nominals_with_seen(
                            &mut nominals,
                            &mut imported_nom_seen,
                            &target_summary.nominals,
                        );
                        if let Some(alias) = exported {
                            export_map
                                .entry(alias.clone())
                                .or_insert_with(|| build_namespace_export(&target_summary.exports));
                        } else {
                            for (name, ty) in target_summary.exports.iter() {
                                if name.as_ref() != "default" {
                                    export_map
                                        .entry(name.clone())
                                        .or_insert_with(|| (**ty).clone());
                                }
                            }
                        }
                    }
                }
                _ => {}
            }
        }
        let exports: ExportedNamespace = export_map
            .into_iter()
            .map(|(n, ty)| (n, Arc::new(ty)))
            .collect::<Vec<_>>()
            .into();
        return Arc::new(ModuleSummary {
            exports,
            type_exports: Arc::from(Vec::new()),
            nominals,
            regex_exports: Vec::new(),
            is_provisional_cycle: false,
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
        mode,
        None,
        &mut imported_nominals,
        &mut imported_regexes,
    );
    let cjs_requires =
        resolve_unit_requires(db, file, &hir, host_ctx, mode, &mut imported_nominals);
    let jsdoc_imports =
        resolve_unit_jsdoc_imports(db, file, &hir, host_ctx, mode, &mut imported_nominals);

    let env = match html_host {
        Some(_) => EnvKind::Browser,
        None => standalone_env_kind(db, file, file.kind(db)),
    };

    let (strict, strict_null, strict_throws, interface_only) = match mode {
        AnalysisMode::Default => (false, false, false, file.text(db).len() > 256 * 1024),
        AnalysisMode::Strict => (true, true, false, file.text(db).len() > 256 * 1024),
        AnalysisMode::Certified => (false, true, true, false),
    };
    let inference = infer_unit(
        &hir,
        &InferOptions {
            strict,
            strict_null,
            strict_throws,
            certified: mode == AnalysisMode::Certified,
            emit_proof_cert: mode == AnalysisMode::Certified,
            env,
            file_hash: path_file_hash(db, file),
            external_globals: Vec::new(),
            window_globals: Vec::new(),
            imported_nominals: imported_nominals.clone(),
            imported_types,
            imported_regexes,
            cjs_requires,
            jsdoc_imports: jsdoc_imports.clone(),
            html_dom: None,
            trace_flow: false,
            interface_only,
            export_top_level: false,
            export_module: true,
        },
    );

    let mut nominals = imported_nominals;
    merge_nominals(&mut nominals, &inference.exported_nominals);

    let mut exports: BTreeMap<Box<str>, Arc<ExportedTy>> = inference
        .exports
        .into_iter()
        .map(|(n, ty)| (n, Arc::new(ty)))
        .collect();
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
                        let target_summary = module_summary_with_mode(db, target, host_ctx, mode);
                        merge_nominals(&mut nominals, &target_summary.nominals);
                        for (local, exported, _) in specifiers {
                            let ty = lookup_export(&target_summary.exports, local)
                                .cloned()
                                .unwrap_or_else(|| {
                                    if target_summary.is_provisional_cycle {
                                        Arc::new(ExportedTy::Never)
                                    } else {
                                        Arc::new(ExportedTy::Dynamic(
                                            DynamicReason::UnannotatedParam,
                                        ))
                                    }
                                });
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
                                Arc::new(ExportedTy::Dynamic(DynamicReason::UnannotatedParam)),
                            );
                        }
                    }
                }
                ResolutionResult::NodeBuiltin(canonical) => {
                    let node_spec = format!("node:{canonical}");
                    let node_ns = lyze_types::node_builtin_exports(&node_spec);
                    for (local, exported, _) in specifiers {
                        let ty = node_ns
                            .as_ref()
                            .and_then(|ns| lookup_export(ns, local).cloned())
                            .unwrap_or_else(|| {
                                Arc::new(ExportedTy::Dynamic(DynamicReason::Unresolved))
                            });
                        exports.insert(exported.clone(), ty);
                    }
                }
                ResolutionResult::ExternalUrl(_) => {
                    for (_, exported, _) in specifiers {
                        exports.insert(
                            exported.clone(),
                            Arc::new(ExportedTy::Dynamic(DynamicReason::ExternalUrl)),
                        );
                    }
                }
                ResolutionResult::Unresolved => {
                    for (_, exported, _) in specifiers {
                        exports.insert(exported.clone(), Arc::new(ExportedTy::Error));
                    }
                }
            },
            Stmt::ExportAll { source, exported } => {
                match resolve_module_target(db, file, source, html_host) {
                    ResolutionResult::LocalFile(path) => {
                        if let Some(target) = target_file_preferring_dts(db, &path) {
                            let target_summary =
                                module_summary_with_mode(db, target, host_ctx, mode);
                            merge_nominals(&mut nominals, &target_summary.nominals);
                            if let Some(ns_name) = exported {
                                exports.insert(
                                    ns_name.clone(),
                                    Arc::new(build_namespace_export(&target_summary.exports)),
                                );
                            } else {
                                for (name, ty) in target_summary.exports.iter() {
                                    if name.as_ref() != "default" {
                                        exports.insert(name.clone(), Arc::clone(ty));
                                    }
                                }
                            }
                        }
                    }
                    ResolutionResult::NodeBuiltin(canonical) => {
                        let node_spec = format!("node:{canonical}");
                        if let Some(node_ns) = lyze_types::node_builtin_exports(&node_spec) {
                            if let Some(ns_name) = exported {
                                exports.insert(
                                    ns_name.clone(),
                                    Arc::new(build_namespace_export(&node_ns)),
                                );
                            } else {
                                for (name, ty) in node_ns.iter() {
                                    if name.as_ref() != "default" {
                                        exports.insert(name.clone(), Arc::clone(ty));
                                    }
                                }
                            }
                        }
                    }
                    ResolutionResult::ExternalUrl(_) => {
                        if let Some(ns_name) = exported {
                            exports.insert(
                                ns_name.clone(),
                                Arc::new(ExportedTy::Dynamic(DynamicReason::ExternalUrl)),
                            );
                        }
                    }
                    ResolutionResult::Unresolved => {
                        if let Some(ns_name) = exported {
                            exports.insert(ns_name.clone(), Arc::new(ExportedTy::Error));
                        }
                    }
                }
            }
            _ => {}
        }
    }

    let (raw_type_exports, typedef_nominals) = lyze_types::infer_typedef_exports_with_nominals(
        &hir,
        &nominals,
        &jsdoc_imports,
        path_file_hash(db, file),
    );
    merge_nominals(&mut nominals, &typedef_nominals);
    let mut type_export_map: BTreeMap<Box<str>, Arc<ExportedTy>> = BTreeMap::new();
    for (name, ty) in raw_type_exports {
        type_export_map.insert(name, Arc::new(ty));
    }

    Arc::new(ModuleSummary {
        exports: exports.into_iter().collect::<Vec<_>>().into(),
        type_exports: type_export_map.into_iter().collect::<Vec<_>>().into(),
        nominals,
        regex_exports: regex_exports
            .into_iter()
            .map(|(n, (p, f))| (n, p, f))
            .collect(),
        is_provisional_cycle: false,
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
            strict_null: false,
            strict_throws: false,
            certified: false,
            emit_proof_cert: false,
            env: EnvKind::Browser,
            file_hash: path_file_hash(db, file),
            external_globals: Vec::new(),
            window_globals: Vec::new(),
            imported_nominals: Vec::new(),
            imported_types: Vec::new(),
            imported_regexes: Vec::new(),
            cjs_requires: Vec::new(),
            jsdoc_imports: Vec::new(),
            html_dom: None,
            trace_flow: false,
            interface_only: false,
            export_top_level: true,
            export_module: false,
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

    Arc::new(ClassicScriptSummary {
        top_level_decls,
        window_globals: inference.window_globals,
    })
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
