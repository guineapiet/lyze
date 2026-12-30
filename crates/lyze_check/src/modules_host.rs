use std::collections::HashSet;
use std::sync::Arc;

use lyze_db::{Db, FileKind, JsUnit, SourceFile};
use lyze_hir::{HirUnit, ScriptKind, Stmt, html_structure, unit_hir};
use lyze_resolve::{ResolutionResult, ResolveMode, resolve_html_script_src, resolve_specifier};

use super::{HostContext, HostContextKind};

pub(crate) fn canonical_importmap_host(db: &dyn Db, html: SourceFile) -> SourceFile {
    *canonical_importmap_host_tracked(db, html)
}

#[salsa::tracked]
fn canonical_importmap_host_tracked(db: &dyn Db, html: SourceFile) -> SourceFile {
    let target_map = lyze_resolve::document_import_map(db, html);
    if !target_map.map.scopes.is_empty() {
        return html;
    }
    let target_dir = html.path(db).parent();
    let target_base = html_structure(db, html).base_href.clone();
    let mut best = html;
    for candidate in sorted_html_files(db).iter().copied() {
        if candidate.path(db) >= best.path(db) {
            continue;
        }
        if candidate.path(db).parent() != target_dir {
            continue;
        }
        if html_structure(db, candidate).base_href != target_base {
            continue;
        }
        let cand_map = lyze_resolve::document_import_map(db, candidate);
        if cand_map.map == target_map.map {
            best = candidate;
        }
    }
    best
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

pub fn host_context_for_file<'db>(db: &'db dyn Db, file: SourceFile) -> HostContext<'db> {
    *host_context_for_file_tracked(db, file)
}

#[salsa::tracked]
fn host_context_for_file_tracked<'db>(db: &'db dyn Db, file: SourceFile) -> HostContext<'db> {
    if file.kind(db) == FileKind::Html {
        return HostContext::new(db, HostContextKind::HtmlHost(file));
    }

    for html in sorted_html_files(db).iter().copied() {
        if html_reachable_modules(db, html).contains(&file) {
            let canonical = canonical_importmap_host(db, html);
            return HostContext::new(db, HostContextKind::HtmlHost(canonical));
        }
    }

    HostContext::new(db, HostContextKind::Standalone)
}

#[salsa::tracked]
fn html_reachable_modules(db: &dyn Db, html: SourceFile) -> Arc<HashSet<SourceFile>> {
    let structure = html_structure(db, html);
    let mut visited = HashSet::new();
    let mut stack = Vec::new();

    for script in &structure.scripts {
        if script.in_template || script.kind != ScriptKind::Module {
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
