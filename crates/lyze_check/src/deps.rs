use std::collections::{HashSet, VecDeque};
use std::path::{Component, Path, PathBuf};
use std::sync::Arc;

use lyze_db::{Durability, FileKind, JsUnit, RootDatabase, SourceFile};
use lyze_hir::{Expr, HirUnit, ScriptKind, Stmt, html_structure, unit_hir};
use lyze_resolve::{ResolutionResult, ResolveMode, resolve_html_script_src, resolve_specifier};

const MAX_DEP_FILES: usize = 256;
const MAX_DEP_DEPTH: usize = 8;
const MAX_DEP_FILE_BYTES: u64 = 2 * 1024 * 1024;
const MAX_NODE_MODULES_DTS_BYTES: u64 = 1024 * 1024;

fn has_node_modules_component(path: &Path) -> bool {
    path.components()
        .any(|c| matches!(c, Component::Normal(name) if name == "node_modules"))
}

fn find_disk_sibling_dts(path: &Path) -> Option<PathBuf> {
    let ext = path.extension()?.to_str()?;
    let dts_ext = match ext.to_ascii_lowercase().as_str() {
        "js" | "jsx" => "d.ts",
        "mjs" => "d.mts",
        "cjs" => "d.cts",
        _ => return None,
    };
    let candidate = path.with_extension(dts_ext);
    candidate.is_file().then_some(candidate)
}

fn collect_static_requires(hir: &HirUnit, out: &mut Vec<Box<str>>) {
    for expr in &hir.exprs {
        if let Expr::Call { callee, args, .. } = expr
            && args.len() == 1
            && let Expr::Ident { ref_id } = hir.exprs[callee.0 as usize]
            && hir.references[ref_id.0 as usize].resolved.is_none()
            && hir.references[ref_id.0 as usize].name.as_ref() == "require"
            && !args[0].is_spread()
            && let Expr::Str(spec) = &hir.exprs[args[0].expr_id().0 as usize]
            && spec.starts_with('.')
        {
            out.push(spec.clone());
        }
    }
}

fn collect_unit_specifiers(hir: &HirUnit) -> (Vec<Box<str>>, Vec<Box<str>>) {
    let mut esm = Vec::new();
    for &stmt_id in &hir.root_stmts {
        match &hir.stmts[stmt_id.0 as usize] {
            Stmt::ImportDecl { source, .. }
            | Stmt::ExportNamed {
                source: Some(source),
                ..
            }
            | Stmt::ExportAll { source, .. } => {
                esm.push(source.clone());
            }
            _ => {}
        }
    }
    let mut cjs = Vec::new();
    collect_static_requires(hir, &mut cjs);
    for (spec, _) in crate::modules::collect_jsdoc_import_refs(hir) {
        esm.push(spec);
    }
    (esm, cjs)
}

pub fn hydrate_reachable_dependencies(db: &mut RootDatabase, seeds: &[SourceFile]) {
    let mut queue: VecDeque<(SourceFile, usize, Option<SourceFile>)> = VecDeque::new();
    let mut visited: HashSet<SourceFile> = HashSet::new();
    let mut loaded_count = 0usize;

    for &file in seeds {
        if visited.insert(file) {
            let html_host = if file.kind(db) == FileKind::Html {
                Some(file)
            } else {
                None
            };
            queue.push_back((file, 0, html_host));
        }
    }

    while let Some((file, depth, html_host)) = queue.pop_front() {
        if depth >= MAX_DEP_DEPTH || loaded_count >= MAX_DEP_FILES {
            continue;
        }

        let mut resolved_paths: Vec<(PathBuf, Option<SourceFile>)> = Vec::new();

        if file.kind(db) == FileKind::Html {
            let structure = html_structure(db, file);
            for script in &structure.scripts {
                if script.in_template {
                    continue;
                }
                if let Some(src) = &script.src
                    && let ResolutionResult::LocalFile(path) =
                        resolve_html_script_src(db, file, src)
                {
                    let next_host = if script.kind == ScriptKind::Module {
                        Some(file)
                    } else {
                        None
                    };
                    resolved_paths.push((path, next_host));
                } else if script.is_inline && script.kind == ScriptKind::Module {
                    let unit = JsUnit::Embedded {
                        host: file,
                        script: lyze_db::ScriptId(script.index),
                    };
                    let hir = unit_hir(db, unit);
                    let (esm, _) = collect_unit_specifiers(&hir);
                    for spec in esm {
                        if let ResolutionResult::LocalFile(path) =
                            resolve_specifier(db, file, &spec, ResolveMode::Esm, Some(file))
                        {
                            resolved_paths.push((path, Some(file)));
                        }
                    }
                }
            }
        } else if matches!(file.kind(db), FileKind::Js | FileKind::Jsx | FileKind::Dts) {
            let hir = unit_hir(db, JsUnit::Standalone(file));
            let (esm, cjs) = collect_unit_specifiers(&hir);
            for spec in esm {
                let res = resolve_specifier(db, file, &spec, ResolveMode::Types, html_host);
                let res = if matches!(res, ResolutionResult::LocalFile(_)) {
                    res
                } else {
                    resolve_specifier(db, file, &spec, ResolveMode::Esm, html_host)
                };
                if let ResolutionResult::LocalFile(path) = res {
                    resolved_paths.push((path, html_host));
                }
            }
            for spec in cjs {
                if let ResolutionResult::LocalFile(path) =
                    resolve_specifier(db, file, &spec, ResolveMode::Cjs, None)
                {
                    resolved_paths.push((path, None));
                }
            }
        }

        for (raw_path, next_host) in resolved_paths {
            if loaded_count >= MAX_DEP_FILES {
                break;
            }
            let in_node_modules = has_node_modules_component(&raw_path);
            let path = if in_node_modules {
                if FileKind::from_path(&raw_path) == Some(FileKind::Dts) {
                    raw_path
                } else if let Some(dts) = find_disk_sibling_dts(&raw_path) {
                    dts
                } else {
                    continue;
                }
            } else {
                find_disk_sibling_dts(&raw_path).unwrap_or(raw_path)
            };
            if let Some(existing) = db.file_for_path(&path) {
                if visited.insert(existing) {
                    queue.push_back((existing, depth + 1, next_host));
                }
                continue;
            }
            let Some(kind) = FileKind::from_path(&path) else {
                continue;
            };
            if !matches!(kind, FileKind::Js | FileKind::Jsx | FileKind::Dts) {
                continue;
            }
            let Ok(meta) = std::fs::metadata(&path) else {
                continue;
            };
            let max_bytes = if in_node_modules {
                MAX_NODE_MODULES_DTS_BYTES
            } else {
                MAX_DEP_FILE_BYTES
            };
            if meta.len() > max_bytes {
                continue;
            }
            let Ok(text) = std::fs::read_to_string(&path) else {
                continue;
            };
            let dep = db.set_file(path, kind, Arc::<str>::from(text), Durability::HIGH);
            loaded_count += 1;
            if visited.insert(dep) {
                queue.push_back((dep, depth + 1, next_host));
            }
        }
    }
}
