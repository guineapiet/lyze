use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::sync::Arc;

use lyze_db::{Db, FileKind, JsUnit, SourceFile};
use lyze_hir::{BaseHref, HirUnit, ScriptKind, Stmt, html_structure, unit_hir};
use lyze_resolve::{
    NormalizedImportMap, ResolutionResult, ResolveMode, resolve_html_script_src, resolve_specifier,
};

use super::{HostContext, HostContextKind};

pub(crate) fn canonical_importmap_host(db: &dyn Db, html: SourceFile) -> SourceFile {
    importmap_canonical_table(db)
        .get(&html)
        .copied()
        .unwrap_or(html)
}

#[salsa::tracked]
fn importmap_canonical_table(db: &dyn Db) -> Arc<HashMap<SourceFile, SourceFile>> {
    let mut by_key: HashMap<(Option<PathBuf>, Option<BaseHref>, NormalizedImportMap), SourceFile> =
        HashMap::new();
    let mut table = HashMap::new();
    for html in sorted_html_files(db).iter().copied() {
        let target_map = lyze_resolve::document_import_map(db, html);
        if !target_map.map.scopes.is_empty() {
            table.insert(html, html);
            continue;
        }
        let key = (
            html.path(db).parent().map(Path::to_path_buf),
            html_structure(db, html).base_href.clone(),
            target_map.map.clone(),
        );
        let canonical = *by_key.entry(key).or_insert(html);
        table.insert(html, canonical);
    }
    Arc::new(table)
}

#[salsa::tracked]
fn sorted_html_files(db: &dyn Db) -> Arc<Vec<SourceFile>> {
    let mut html_files: Vec<SourceFile> = db
        .all_files()
        .into_iter()
        .filter(|&f| f.kind(db) == FileKind::Html)
        .collect();
    html_files.sort_by(|a, b| a.path(db).cmp(b.path(db)));
    Arc::new(html_files)
}

#[salsa::tracked]
fn html_host_reverse_index(db: &dyn Db) -> Arc<HashMap<SourceFile, SourceFile>> {
    let canonical_table = importmap_canonical_table(db);
    let mut reverse = HashMap::new();
    for html in sorted_html_files(db).iter().copied() {
        let canonical = canonical_table.get(&html).copied().unwrap_or(html);
        for mod_file in html_reachable_modules(db, html).iter().copied() {
            reverse.entry(mod_file).or_insert(canonical);
        }
    }
    Arc::new(reverse)
}

pub fn host_context_for_file<'db>(db: &'db dyn Db, file: SourceFile) -> HostContext<'db> {
    if file.kind(db) == FileKind::Html {
        return HostContext::new(db, HostContextKind::HtmlHost(file));
    }
    if let Some(&canonical) = html_host_reverse_index(db).get(&file) {
        return HostContext::new(db, HostContextKind::HtmlHost(canonical));
    }
    HostContext::new(db, HostContextKind::Standalone)
}

#[salsa::tracked]
fn html_reachable_modules(db: &dyn Db, html: SourceFile) -> Arc<HashSet<SourceFile>> {
    let structure = html_structure(db, html);
    let mut visited = HashSet::new();
    let mut stack = Vec::new();

    for script in &structure.scripts {
        if script.in_template {
            continue;
        }
        if script.kind == ScriptKind::Classic {
            if let Some(src) = &script.src
                && let ResolutionResult::LocalFile(path) = resolve_html_script_src(db, html, src)
                && let Some(classic_file) = db.file_for_path(&path)
            {
                visited.insert(classic_file);
            }
            continue;
        }
        if script.kind != ScriptKind::Module {
            continue;
        }
        if let Some(src) = &script.src {
            if let ResolutionResult::LocalFile(path) = resolve_html_script_src(db, html, src)
                && let Some(mod_file) = db.file_for_path(&path)
                && visited.insert(mod_file)
            {
                stack.push(mod_file);
            }
        } else if script.is_inline {
            let unit = JsUnit::Embedded {
                host: html,
                script: lyze_db::ScriptId(script.index),
            };
            let hir = unit_hir(db, unit);
            for specifier in collect_module_specifiers(&hir) {
                if let ResolutionResult::LocalFile(path) =
                    resolve_specifier(db, html, &specifier, ResolveMode::Esm, Some(html))
                    && let Some(mod_file) = db.file_for_path(&path)
                    && visited.insert(mod_file)
                {
                    stack.push(mod_file);
                }
            }
        }
    }

    while let Some(current) = stack.pop() {
        let hir = unit_hir(db, JsUnit::Standalone(current));
        for specifier in collect_module_specifiers(&hir) {
            if let ResolutionResult::LocalFile(path) =
                resolve_specifier(db, current, &specifier, ResolveMode::Esm, Some(html))
                && let Some(next) = db.file_for_path(&path)
                && visited.insert(next)
            {
                stack.push(next);
            }
        }
    }

    Arc::new(visited)
}

pub(super) fn collect_module_specifiers(hir: &HirUnit) -> Vec<Box<str>> {
    let mut specs = Vec::new();
    for &stmt_id in &hir.root_stmts {
        match &hir.stmts[stmt_id.0 as usize] {
            Stmt::ImportDecl { source, .. }
            | Stmt::ExportNamed {
                source: Some(source),
                ..
            }
            | Stmt::ExportAll { source, .. } => {
                specs.push(source.clone());
            }
            _ => {}
        }
    }
    specs
}
