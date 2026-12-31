use std::collections::HashSet;
use std::path::PathBuf;

use lyze_check::InferredUnit;
use lyze_db::{Db, FileKind, JsUnit, SourceFile};
use lyze_hir::{ClassData, Expr, HirSourceMap, HirUnit, Stmt, TextSpan, unit_hir, unit_source_map};
use lyze_resolve::{ResolutionResult, ResolveMode, resolve_specifier};
use lyze_types::{NominalId, NominalOrigin, Ty, TypeId, TypeStore};

use crate::Location;

pub(crate) fn goto_user_member_def(
    db: &dyn Db,
    file: SourceFile,
    unit: &InferredUnit,
    receiver_ty: TypeId,
    prop: &str,
) -> Option<Location> {
    let mut visited_tys = HashSet::new();
    let mut nominals: Vec<NominalId> = Vec::new();
    collect_receiver_nominals(
        &unit.inference.store,
        receiver_ty,
        &mut visited_tys,
        &mut nominals,
    );

    let html_host = (file.kind(db) == FileKind::Html).then_some(file);

    for nom in nominals {
        let mut cur = Some(nom);
        let mut depth = 0usize;
        while let Some(nid) = cur {
            if depth > 16 {
                break;
            }
            depth += 1;
            let key = unit.inference.store.nominal_key(nid);
            let class_name = key.name.as_ref();
            if matches!(key.origin, NominalOrigin::Module { .. }) {
                if let Some(loc) = find_class_member_in_unit(
                    file.path(db),
                    &unit.hir,
                    &unit.source_map,
                    unit.base_offset,
                    class_name,
                    prop,
                ) {
                    return Some(loc);
                }
                if let Some(loc) =
                    find_class_member_in_imports(db, file, &unit.hir, html_host, class_name, prop)
                {
                    return Some(loc);
                }
                for candidate in db.all_files() {
                    if candidate == file
                        || candidate.kind(db) == FileKind::Html
                        || candidate.kind(db) == FileKind::Dts
                    {
                        continue;
                    }
                    let c_unit = JsUnit::Standalone(candidate);
                    let c_hir = unit_hir(db, c_unit);
                    let c_sm = unit_source_map(db, c_unit);
                    if let Some(loc) = find_class_member_in_unit(
                        candidate.path(db),
                        &c_hir,
                        &c_sm,
                        0,
                        class_name,
                        prop,
                    ) {
                        return Some(loc);
                    }
                }
            }
            cur = unit.inference.store.nominal_parent(nid);
        }
    }

    None
}

fn collect_receiver_nominals(
    store: &TypeStore,
    ty: TypeId,
    visited: &mut HashSet<TypeId>,
    out: &mut Vec<NominalId>,
) {
    if !visited.insert(ty) {
        return;
    }
    match store.get(ty) {
        Ty::Null | Ty::Undefined => {}
        Ty::Object(obj) => {
            if let Some(nom) = obj.nominal
                && !out.contains(&nom)
            {
                out.push(nom);
            }
        }
        Ty::Callable(c) => {
            if let Some(nom) = c.nominal
                && !out.contains(&nom)
            {
                out.push(nom);
            }
        }
        Ty::Union(members) => {
            for &m in members {
                collect_receiver_nominals(store, m, visited, out);
            }
        }
        _ => {}
    }
}

fn find_class_member_in_unit(
    path: &std::path::Path,
    hir: &HirUnit,
    source_map: &HirSourceMap,
    base_offset: u32,
    class_name: &str,
    prop: &str,
) -> Option<Location> {
    for stmt in &hir.stmts {
        if let Stmt::ClassDecl(class) = stmt
            && let Some(loc) =
                match_class_member(path, hir, source_map, base_offset, class, class_name, prop)
        {
            return Some(loc);
        }
    }
    for expr in &hir.exprs {
        if let Expr::Class(class) = expr
            && let Some(loc) =
                match_class_member(path, hir, source_map, base_offset, class, class_name, prop)
        {
            return Some(loc);
        }
    }
    None
}

fn match_class_member(
    path: &std::path::Path,
    hir: &HirUnit,
    source_map: &HirSourceMap,
    base_offset: u32,
    class: &ClassData,
    class_name: &str,
    prop: &str,
) -> Option<Location> {
    let bid = class.name?;
    let binding = hir.bindings.get(bid.0 as usize)?;
    if binding.name.as_ref() != class_name {
        return None;
    }
    for method in &class.methods {
        if method.name.as_ref() == prop
            && let Some(&span) = source_map.class_member_spans.get(method.span_id as usize)
        {
            return Some(Location {
                path: path.to_path_buf(),
                span: span.offset_by(base_offset),
            });
        }
    }
    for field in &class.fields {
        if field.name.as_ref() == prop
            && let Some(&span) = source_map.class_member_spans.get(field.span_id as usize)
        {
            return Some(Location {
                path: path.to_path_buf(),
                span: span.offset_by(base_offset),
            });
        }
    }
    source_map
        .binding_spans
        .get(bid.0 as usize)
        .map(|&span| Location {
            path: path.to_path_buf(),
            span: TextSpan::new(span.start + base_offset, span.end + base_offset),
        })
}

fn find_class_member_in_imports(
    db: &dyn Db,
    file: SourceFile,
    hir: &HirUnit,
    html_host: Option<SourceFile>,
    class_name: &str,
    prop: &str,
) -> Option<Location> {
    let mut visited = HashSet::new();
    visited.insert(lyze_db::normalize_path(file.path(db)));
    find_class_member_in_imports_rec(db, file, hir, html_host, class_name, prop, &mut visited)
}

fn find_class_member_in_imports_rec(
    db: &dyn Db,
    file: SourceFile,
    hir: &HirUnit,
    html_host: Option<SourceFile>,
    class_name: &str,
    prop: &str,
    visited: &mut HashSet<PathBuf>,
) -> Option<Location> {
    for &stmt_id in &hir.root_stmts {
        let source = match &hir.stmts[stmt_id.0 as usize] {
            Stmt::ImportDecl { source, .. } => source,
            Stmt::ExportNamed {
                source: Some(source),
                ..
            } => source,
            Stmt::ExportAll { source, .. } => source,
            _ => continue,
        };
        let ResolutionResult::LocalFile(target_path) =
            resolve_specifier(db, file, source, ResolveMode::Esm, html_host)
        else {
            continue;
        };
        let norm = lyze_db::normalize_path(&target_path);
        if !visited.insert(norm) {
            continue;
        }
        let Some(target_file) = db.file_for_path(&target_path) else {
            continue;
        };
        let t_unit = JsUnit::Standalone(target_file);
        let t_hir = unit_hir(db, t_unit);
        let t_sm = unit_source_map(db, t_unit);
        if let Some(loc) =
            find_class_member_in_unit(target_file.path(db), &t_hir, &t_sm, 0, class_name, prop)
        {
            return Some(loc);
        }
        if let Some(loc) = find_class_member_in_imports_rec(
            db,
            target_file,
            &t_hir,
            None,
            class_name,
            prop,
            visited,
        ) {
            return Some(loc);
        }
    }
    None
}
