use std::collections::HashMap;
use std::collections::hash_map::Entry;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use lyze_db::{Db, ScriptId, SourceFile, normalize_path};
use lyze_hir::{
    ScriptKind, TextSpan, html_importmap_data, html_importmap_source_map, html_source_map,
    html_structure,
};
use url::Url;

type SpecifierEntries = Vec<(Box<str>, Box<str>)>;

#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct NormalizedImportMap {
    pub imports: SpecifierEntries,
    pub scopes: Vec<(Box<str>, SpecifierEntries)>,
    pub integrity: SpecifierEntries,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ImportMapMergeWarning {
    pub span: TextSpan,
    pub message: String,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct DocumentImportMap {
    pub map: NormalizedImportMap,
    pub merge_warnings: Vec<ImportMapMergeWarning>,
}

pub(crate) fn web_root_for_html(db: &dyn Db, html_file: SourceFile) -> PathBuf {
    db.workspace_root().unwrap_or_else(|| {
        html_file
            .path(db)
            .parent()
            .map(Path::to_path_buf)
            .unwrap_or_else(|| PathBuf::from("."))
    })
}

pub(crate) fn path_to_file_url(path: &Path) -> Option<Url> {
    let abs = if path.is_absolute() {
        normalize_path(path)
    } else {
        PathBuf::from("/").join(normalize_path(path))
    };
    Url::from_file_path(&abs).ok()
}

pub(crate) fn dir_to_file_url(path: &Path) -> Option<Url> {
    let abs = if path.is_absolute() {
        normalize_path(path)
    } else {
        PathBuf::from("/").join(normalize_path(path))
    };
    Url::from_directory_path(&abs).ok()
}

pub(crate) fn file_url_to_path(url: &Url) -> Option<PathBuf> {
    if url.scheme() != "file" {
        return None;
    }
    url.to_file_path().ok().map(|p| normalize_path(&p))
}

pub(crate) fn resolve_url_with_web_root(
    base_url: &Url,
    web_root: &Path,
    input: &str,
) -> Option<Url> {
    if input.starts_with("http://") || input.starts_with("https://") {
        return Url::parse(input).ok();
    }
    if input.starts_with("//") {
        return Url::parse(&format!("https:{input}")).ok();
    }
    if let Some(stripped) = input.strip_prefix('/') {
        let root_url = dir_to_file_url(web_root)?;
        return root_url.join(stripped).ok();
    }
    base_url.join(input).ok()
}

pub(crate) fn document_base_url(
    db: &dyn Db,
    html_file: SourceFile,
    base_href: Option<&str>,
) -> Option<Url> {
    let doc_url = path_to_file_url(html_file.path(db))?;
    let web_root = web_root_for_html(db, html_file);
    match base_href {
        Some(href) => resolve_url_with_web_root(&doc_url, &web_root, href),
        None => Some(doc_url),
    }
}

pub(crate) fn is_url_like(specifier: &str) -> bool {
    specifier.starts_with("./")
        || specifier.starts_with("../")
        || specifier.starts_with('/')
        || specifier.starts_with("http://")
        || specifier.starts_with("https://")
        || specifier.starts_with("file://")
}

fn normalize_specifier_key(base_url: &Url, web_root: &Path, key: &str) -> Box<str> {
    if is_url_like(key)
        && let Some(url) = resolve_url_with_web_root(base_url, web_root, key)
    {
        return String::from(url).into_boxed_str();
    }
    key.into()
}

fn sort_specifier_entries(entries: &mut [(Box<str>, Box<str>)]) {
    entries.sort_by(|(a, _), (b, _)| b.len().cmp(&a.len()).then_with(|| b.cmp(a)));
}

#[salsa::tracked]
pub fn document_import_map(db: &dyn Db, html_file: SourceFile) -> Arc<DocumentImportMap> {
    let structure = html_structure(db, html_file);
    let source_map = html_source_map(db, html_file);
    let web_root = web_root_for_html(db, html_file);

    let mut imports_map: HashMap<Box<str>, Box<str>> = HashMap::new();
    let mut scopes_map: HashMap<Box<str>, HashMap<Box<str>, Box<str>>> = HashMap::new();
    let mut integrity_map: HashMap<Box<str>, Box<str>> = HashMap::new();
    let mut merge_warnings = Vec::new();
    let mut seen_module_script = false;

    for script in &structure.scripts {
        if script.in_template {
            continue;
        }
        if script.kind == ScriptKind::Module {
            seen_module_script = true;
            continue;
        }
        if !script.is_inline || script.kind != ScriptKind::ImportMap {
            continue;
        }

        let body_offset = source_map
            .scripts
            .get(script.index as usize)
            .and_then(|s| s.body_span)
            .map_or(0, |s| s.start);

        if seen_module_script {
            merge_warnings.push(ImportMapMergeWarning {
                span: TextSpan::new(body_offset, body_offset),
                message: "Import map cannot be processed after a module script has started"
                    .to_string(),
            });
            continue;
        }

        let active_base = structure
            .base_href
            .as_ref()
            .filter(|b| b.before_script_index <= script.index)
            .map(|b| b.value.as_ref());

        let Some(base_url) = document_base_url(db, html_file, active_base) else {
            continue;
        };

        let script_id = ScriptId(script.index);
        let data = html_importmap_data(db, html_file, script_id);
        let map_spans = html_importmap_source_map(db, html_file, script_id);

        for (idx, (raw_key, raw_val)) in data.imports.iter().enumerate() {
            let key = normalize_specifier_key(&base_url, &web_root, raw_key);
            let resolved_str: Box<str> = if raw_val.is_empty() {
                "".into()
            } else if let Some(resolved_val) =
                resolve_url_with_web_root(&base_url, &web_root, raw_val)
            {
                String::from(resolved_val).into_boxed_str()
            } else {
                continue;
            };
            if let Entry::Vacant(e) = imports_map.entry(key) {
                e.insert(resolved_str);
            } else {
                let span = map_spans
                    .import_spans
                    .get(idx)
                    .map_or(TextSpan::new(0, 0), |(k, _)| k.offset_by(body_offset));
                merge_warnings.push(ImportMapMergeWarning {
                    span,
                    message: format!(
                        "Import map entry `{raw_key}` is shadowed by an earlier import map"
                    ),
                });
            }
        }

        for (scope_idx, (raw_scope, entries)) in data.scopes.iter().enumerate() {
            let Some(scope_url) = resolve_url_with_web_root(&base_url, &web_root, raw_scope) else {
                continue;
            };
            let scope_key: Box<str> = String::from(scope_url).into_boxed_str();
            let scope_entry_spans = map_spans.scope_spans.get(scope_idx);
            let target_scope = scopes_map.entry(scope_key).or_default();

            for (entry_idx, (raw_key, raw_val)) in entries.iter().enumerate() {
                let key = normalize_specifier_key(&base_url, &web_root, raw_key);
                let resolved_str: Box<str> = if raw_val.is_empty() {
                    "".into()
                } else if let Some(resolved_val) =
                    resolve_url_with_web_root(&base_url, &web_root, raw_val)
                {
                    String::from(resolved_val).into_boxed_str()
                } else {
                    continue;
                };
                if let Entry::Vacant(e) = target_scope.entry(key) {
                    e.insert(resolved_str);
                } else {
                    let span = scope_entry_spans
                        .and_then(|(_, es)| es.get(entry_idx))
                        .map_or(TextSpan::new(0, 0), |(k, _)| k.offset_by(body_offset));
                    merge_warnings.push(ImportMapMergeWarning {
                        span,
                        message: format!(
                            "Import map scope `{raw_scope}` entry `{raw_key}` is shadowed by an earlier import map"
                        ),
                    });
                }
            }
        }

        for (idx, (raw_key, raw_val)) in data.integrity.iter().enumerate() {
            let Some(key_url) = resolve_url_with_web_root(&base_url, &web_root, raw_key) else {
                continue;
            };
            let key: Box<str> = String::from(key_url).into_boxed_str();
            if let Entry::Vacant(e) = integrity_map.entry(key) {
                e.insert(raw_val.clone());
            } else {
                let span = map_spans
                    .integrity_spans
                    .get(idx)
                    .map_or(TextSpan::new(0, 0), |(k, _)| k.offset_by(body_offset));
                merge_warnings.push(ImportMapMergeWarning {
                    span,
                    message: format!(
                        "Import map integrity entry `{raw_key}` is shadowed by an earlier import map"
                    ),
                });
            }
        }
    }

    let mut imports: SpecifierEntries = imports_map.into_iter().collect();
    sort_specifier_entries(&mut imports);

    let mut scopes: Vec<(Box<str>, SpecifierEntries)> = scopes_map
        .into_iter()
        .map(|(scope, map)| {
            let mut entries: SpecifierEntries = map.into_iter().collect();
            sort_specifier_entries(&mut entries);
            (scope, entries)
        })
        .collect();
    scopes.sort_by(|(a, _), (b, _)| b.len().cmp(&a.len()).then_with(|| b.cmp(a)));

    let mut integrity: SpecifierEntries = integrity_map.into_iter().collect();
    sort_specifier_entries(&mut integrity);

    Arc::new(DocumentImportMap {
        map: NormalizedImportMap {
            imports,
            scopes,
            integrity,
        },
        merge_warnings,
    })
}

fn resolve_imports_match(entries: &[(Box<str>, Box<str>)], specifier: &str) -> Option<Option<Url>> {
    if let Some((_, target)) = entries.iter().find(|(k, _)| k.as_ref() == specifier) {
        if target.is_empty() {
            return Some(None);
        }
        return Some(Url::parse(target).ok());
    }
    for (key, target) in entries {
        if key.ends_with('/') && specifier.starts_with(key.as_ref()) {
            if target.is_empty() {
                return Some(None);
            }
            let suffix = &specifier[key.len()..];
            let candidate = format!("{target}{suffix}");
            let Some(resolved) = Url::parse(&candidate).ok() else {
                return Some(None);
            };
            if !resolved.as_str().starts_with(target.as_ref()) {
                return Some(None);
            }
            return Some(Some(resolved));
        }
    }
    None
}

pub fn resolve_importmap_specifier(
    map: &NormalizedImportMap,
    referrer_url: &Url,
    specifier: &str,
) -> Option<Url> {
    let as_url = is_url_like(specifier)
        .then(|| referrer_url.join(specifier).ok())
        .flatten();
    let normalized = as_url.as_ref().map_or(specifier, Url::as_str);
    let referrer = referrer_url.as_str();

    for (scope_prefix, entries) in &map.scopes {
        if (referrer == scope_prefix.as_ref()
            || (scope_prefix.ends_with('/') && referrer.starts_with(scope_prefix.as_ref())))
            && let Some(matched) = resolve_imports_match(entries, normalized)
        {
            return matched;
        }
    }

    resolve_imports_match(&map.imports, normalized).flatten()
}
