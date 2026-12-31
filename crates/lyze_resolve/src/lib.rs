mod importmap;

use std::any::Any;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::{fs, io};

use lyze_db::{Db, SourceFile, canonicalize_or_normalize, normalize_path};
use lyze_hir::html_structure;
use oxc_resolver::{
    FileMetadata, FileSystem, ResolveError, ResolveOptions, ResolverGeneric, TsconfigDiscovery,
};
use rustc_hash::{FxHashMap, FxHashSet};
use url::Url;

pub use crate::importmap::{
    DocumentImportMap, ImportMapMergeWarning, NormalizedImportMap, document_import_map,
    resolve_importmap_specifier,
};
use crate::importmap::{
    document_base_url, file_url_to_path, is_url_like, path_to_file_url, resolve_url_with_web_root,
    web_root_for_html,
};

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum ResolveMode {
    Esm,
    Cjs,
    Types,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum ResolutionResult {
    LocalFile(PathBuf),
    NodeBuiltin(Box<str>),
    ExternalUrl(Box<str>),
    Unresolved,
}

#[derive(Clone, Debug, Default)]
pub struct OverlayFs {
    files: Arc<FxHashMap<PathBuf, Arc<str>>>,
    known_files: Arc<FxHashSet<PathBuf>>,
    removed_files: Arc<FxHashSet<PathBuf>>,
    dirs: Arc<FxHashSet<PathBuf>>,
}

impl OverlayFs {
    pub fn from_db(db: &dyn Db) -> Self {
        let mut files = FxHashMap::default();
        let mut known_files = FxHashSet::default();
        let mut removed_files = FxHashSet::default();
        let mut dirs = FxHashSet::default();
        let mut record_dirs = |norm: &Path| {
            let mut ancestor = norm.parent();
            while let Some(dir) = ancestor {
                if !dirs.insert(dir.to_path_buf()) {
                    break;
                }
                ancestor = dir.parent();
            }
        };
        for path in db.removed_files() {
            removed_files.insert(normalize_path(&path));
        }
        for file in db.all_files() {
            let norm = normalize_path(file.path(db));
            record_dirs(&norm);
            known_files.insert(norm.clone());
            files.insert(norm, file.text(db).clone());
        }
        for (path, text) in db.virtual_files() {
            let norm = normalize_path(&path);
            record_dirs(&norm);
            known_files.insert(norm.clone());
            files.insert(norm, text);
        }
        Self {
            files: Arc::new(files),
            known_files: Arc::new(known_files),
            removed_files: Arc::new(removed_files),
            dirs: Arc::new(dirs),
        }
    }
}

impl FileSystem for OverlayFs {
    fn new() -> Self {
        Self::default()
    }

    fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
        let norm = normalize_path(path);
        if let Some(text) = self.files.get(&norm) {
            return Ok(text.as_bytes().to_vec());
        }
        if self.removed_files.contains(&norm) {
            return Err(io::Error::from(io::ErrorKind::NotFound));
        }
        fs::read(path)
    }

    fn read_to_string(&self, path: &Path) -> io::Result<String> {
        let norm = normalize_path(path);
        if let Some(text) = self.files.get(&norm) {
            return Ok(text.to_string());
        }
        if self.removed_files.contains(&norm) {
            return Err(io::Error::from(io::ErrorKind::NotFound));
        }
        fs::read_to_string(path)
    }

    fn metadata(&self, path: &Path) -> io::Result<FileMetadata> {
        let norm = normalize_path(path);
        if self.known_files.contains(&norm) {
            return Ok(FileMetadata::new(true, false, false));
        }
        if self.removed_files.contains(&norm) {
            return Err(io::Error::from(io::ErrorKind::NotFound));
        }
        if self.dirs.contains(&norm) {
            return Ok(FileMetadata::new(false, true, false));
        }
        fs::metadata(path).map(FileMetadata::from)
    }

    fn symlink_metadata(&self, path: &Path) -> io::Result<FileMetadata> {
        let norm = normalize_path(path);
        if self.known_files.contains(&norm) {
            return Ok(FileMetadata::new(true, false, false));
        }
        if self.removed_files.contains(&norm) {
            return Err(io::Error::from(io::ErrorKind::NotFound));
        }
        if self.dirs.contains(&norm) {
            return Ok(FileMetadata::new(false, true, false));
        }
        fs::symlink_metadata(path).map(FileMetadata::from)
    }

    fn read_link(&self, path: &Path) -> Result<PathBuf, ResolveError> {
        let norm = normalize_path(path);
        if self.known_files.contains(&norm) || self.dirs.contains(&norm) {
            return Err(io::Error::new(io::ErrorKind::InvalidInput, "not a symlink").into());
        }
        fs::read_link(path).map_err(Into::into)
    }

    fn canonicalize(&self, path: &Path) -> io::Result<PathBuf> {
        let norm = normalize_path(path);
        if self.known_files.contains(&norm) || self.dirs.contains(&norm) {
            return Ok(norm);
        }
        fs::canonicalize(path)
    }
}

fn strip_query_and_hash(specifier: &str) -> &str {
    let end = specifier.find(['?', '#']).unwrap_or(specifier.len());
    &specifier[..end]
}

fn local_file_if_exists(db: &dyn Db, path: PathBuf) -> ResolutionResult {
    let norm = canonicalize_or_normalize(&path);
    if db.file_for_path(&norm).is_some() || norm.is_file() {
        ResolutionResult::LocalFile(norm)
    } else {
        ResolutionResult::Unresolved
    }
}

fn url_to_resolution(db: &dyn Db, url: &Url) -> ResolutionResult {
    match url.scheme() {
        "http" | "https" => ResolutionResult::ExternalUrl(url.as_str().into()),
        "file" => match file_url_to_path(url) {
            Some(path) => local_file_if_exists(db, path),
            None => ResolutionResult::Unresolved,
        },
        _ => ResolutionResult::Unresolved,
    }
}

fn pick_export_target(val: &serde_json::Value, mode: ResolveMode) -> Option<String> {
    if let Some(s) = val.as_str() {
        return Some(s.to_string());
    }
    let obj = val.as_object()?;
    let keys: &[&str] = match mode {
        ResolveMode::Types => &["types", "import", "default", "require"],
        ResolveMode::Esm => &["import", "module", "default", "require"],
        ResolveMode::Cjs => &["require", "default", "import"],
    };
    for key in keys {
        if let Some(sub) = obj.get(*key)
            && let Some(found) = pick_export_target(sub, mode)
        {
            return Some(found);
        }
    }
    None
}

fn try_candidate_file(db: &dyn Db, base: &Path) -> Option<PathBuf> {
    let norm = canonicalize_or_normalize(base);
    if db.file_for_path(&norm).is_some() || norm.is_file() {
        return Some(norm);
    }
    for ext in ["js", "mjs", "cjs", "jsx", "d.ts"] {
        let mut with_ext = base.as_os_str().to_os_string();
        with_ext.push(".");
        with_ext.push(ext);
        let cand = canonicalize_or_normalize(Path::new(&with_ext));
        if db.file_for_path(&cand).is_some() || cand.is_file() {
            return Some(cand);
        }
    }
    for idx in ["index.js", "index.mjs", "index.cjs", "index.d.ts"] {
        let cand = canonicalize_or_normalize(&base.join(idx));
        if db.file_for_path(&cand).is_some() || cand.is_file() {
            return Some(cand);
        }
    }
    None
}

fn try_self_package_fallback(
    db: &dyn Db,
    from_file: SourceFile,
    specifier: &str,
    mode: ResolveMode,
) -> Option<PathBuf> {
    if specifier.is_empty()
        || specifier.starts_with('.')
        || specifier.starts_with('/')
        || specifier.starts_with("node:")
        || is_url_like(specifier)
    {
        return None;
    }
    let start_dir = from_file.path(db).parent()?;
    for dir in start_dir.ancestors() {
        let pkg_path = dir.join("package.json");
        let text = db
            .read_virtual_file(&pkg_path)
            .map(|s| s.to_string())
            .or_else(|| fs::read_to_string(&pkg_path).ok());
        let Some(text) = text else {
            continue;
        };
        let Ok(json) = serde_json::from_str::<serde_json::Value>(&text) else {
            continue;
        };
        let Some(pkg_name) = json.get("name").and_then(|v| v.as_str()) else {
            continue;
        };
        if specifier == pkg_name {
            if mode == ResolveMode::Types {
                for field in ["types", "typings"] {
                    if let Some(rel) = json.get(field).and_then(|v| v.as_str())
                        && let Some(found) = try_candidate_file(db, &dir.join(rel))
                    {
                        return Some(found);
                    }
                }
            }
            if let Some(exports) = json.get("exports") {
                let target = if let Some(dot) = exports.get(".") {
                    pick_export_target(dot, mode)
                } else {
                    pick_export_target(exports, mode)
                };
                if let Some(rel) = target
                    && let Some(found) = try_candidate_file(db, &dir.join(rel))
                {
                    return Some(found);
                }
            }
            let fields: &[&str] = match mode {
                ResolveMode::Types => &["types", "typings", "module", "main"],
                ResolveMode::Esm => &["module", "main"],
                ResolveMode::Cjs => &["main", "module"],
            };
            for field in fields {
                if let Some(rel) = json.get(*field).and_then(|v| v.as_str())
                    && let Some(found) = try_candidate_file(db, &dir.join(rel))
                {
                    return Some(found);
                }
            }
            for fallback in [
                "src/index.js",
                "src/index.mjs",
                "index.js",
                "index.mjs",
                "index.cjs",
            ] {
                if let Some(found) = try_candidate_file(db, &dir.join(fallback)) {
                    return Some(found);
                }
            }
            return None;
        }
        if let Some(sub) = specifier
            .strip_prefix(pkg_name)
            .and_then(|rest| rest.strip_prefix('/'))
        {
            if let Some(exports) = json.get("exports").and_then(|e| e.as_object()) {
                let key = format!("./{sub}");
                if let Some(entry) = exports.get(&key)
                    && let Some(rel) = pick_export_target(entry, mode)
                    && let Some(found) = try_candidate_file(db, &dir.join(rel))
                {
                    return Some(found);
                }
            }
            if let Some(found) = try_candidate_file(db, &dir.join(sub)) {
                return Some(found);
            }
            if let Some(found) = try_candidate_file(db, &dir.join("src").join(sub)) {
                return Some(found);
            }
            return None;
        }
    }
    None
}

fn is_dts_path(path: &Path) -> bool {
    let s = path.to_string_lossy();
    s.ends_with(".d.ts") || s.ends_with(".d.mts") || s.ends_with(".d.cts")
}

fn has_sibling_dts(db: &dyn Db, path: &Path) -> bool {
    let Some(ext) = path.extension().and_then(|e| e.to_str()) else {
        return false;
    };
    let dts_ext = match ext.to_ascii_lowercase().as_str() {
        "js" | "jsx" => "d.ts",
        "mjs" => "d.mts",
        "cjs" => "d.cts",
        _ => return false,
    };
    let candidate = path.with_extension(dts_ext);
    db.file_for_path(&candidate).is_some() || candidate.is_file()
}

fn to_definitely_typed_specifier(specifier: &str) -> Option<String> {
    if specifier.is_empty()
        || specifier.starts_with('.')
        || specifier.starts_with('/')
        || specifier.starts_with('#')
        || specifier.starts_with("node:")
        || specifier.starts_with("@types/")
        || is_url_like(specifier)
    {
        return None;
    }
    if let Some(rest) = specifier.strip_prefix('@') {
        let mut parts = rest.splitn(3, '/');
        let scope = parts.next()?;
        let pkg = parts.next()?;
        if scope.is_empty() || pkg.is_empty() {
            return None;
        }
        return match parts.next() {
            Some(sub) => Some(format!("@types/{scope}__{pkg}/{sub}")),
            None => Some(format!("@types/{scope}__{pkg}")),
        };
    }
    Some(format!("@types/{specifier}"))
}

pub fn resolve_specifier(
    db: &dyn Db,
    from_file: SourceFile,
    specifier: &str,
    mode: ResolveMode,
    html_host: Option<SourceFile>,
) -> ResolutionResult {
    if specifier.starts_with("http://") || specifier.starts_with("https://") {
        return ResolutionResult::ExternalUrl(specifier.into());
    }

    if let Some(html) = html_host {
        let web_root = web_root_for_html(db, html);
        let referrer_url = if from_file == html {
            let structure = html_structure(db, html);
            document_base_url(
                db,
                html,
                structure.base_href.as_ref().map(|b| b.value.as_ref()),
            )
        } else {
            path_to_file_url(from_file.path(db))
        };

        let Some(referrer_url) = referrer_url else {
            return ResolutionResult::Unresolved;
        };

        let import_map = document_import_map(db, html);
        if let Some(mapped) = resolve_importmap_specifier(&import_map.map, &referrer_url, specifier)
        {
            return url_to_resolution(db, &mapped);
        }

        if is_url_like(specifier) {
            let clean = strip_query_and_hash(specifier);
            return match resolve_url_with_web_root(&referrer_url, &web_root, clean) {
                Some(url) => url_to_resolution(db, &url),
                None => ResolutionResult::Unresolved,
            };
        }

        return ResolutionResult::Unresolved;
    }

    if specifier.starts_with("node:") {
        return match lyze_stdlib::StdlibRegistry::global().has_node_module_spec(specifier) {
            Some(canonical) => ResolutionResult::NodeBuiltin(canonical.into()),
            None => ResolutionResult::Unresolved,
        };
    }

    let cleaned = if is_url_like(specifier) {
        strip_query_and_hash(specifier)
    } else {
        specifier
    };

    let Some(parent) = from_file.path(db).parent() else {
        return ResolutionResult::Unresolved;
    };

    if (cleaned.starts_with("./") || cleaned.starts_with("../"))
        && has_known_file_extension(cleaned)
    {
        let candidate = normalize_path(&parent.join(cleaned));
        if db.has_normalized_file(&candidate) {
            return ResolutionResult::LocalFile(candidate);
        }
    }

    let resolve_with_mode = |spec: &str, m: ResolveMode| {
        if let Some(version) = db.file_set_version() {
            let bundle = db
                .cached_resolver()
                .filter(|(v, _)| *v == version)
                .and_then(|(_, any)| any.downcast::<ResolverBundle>().ok())
                .unwrap_or_else(|| {
                    let built = Arc::new(ResolverBundle::build(OverlayFs::from_db(db)));
                    db.store_cached_resolver(
                        version,
                        Arc::clone(&built) as Arc<dyn Any + Send + Sync>,
                    );
                    built
                });
            bundle.get(m).resolve_file(from_file.path(db), spec)
        } else {
            let resolver =
                ResolverGeneric::new_with_file_system(OverlayFs::from_db(db), resolve_options(m));
            resolver.resolve_file(from_file.path(db), spec)
        }
    };
    let resolved = resolve_with_mode(cleaned, mode);
    if mode == ResolveMode::Types {
        let needs_dt_fallback = match &resolved {
            Ok(resolution) => {
                !is_dts_path(resolution.path()) && !has_sibling_dts(db, resolution.path())
            }
            Err(_) => true,
        };
        if needs_dt_fallback
            && let Some(dt_spec) = to_definitely_typed_specifier(cleaned)
            && let Ok(dt_res) = resolve_with_mode(&dt_spec, ResolveMode::Types)
            && (is_dts_path(dt_res.path()) || has_sibling_dts(db, dt_res.path()))
        {
            return ResolutionResult::LocalFile(canonicalize_or_normalize(dt_res.path()));
        }
    }
    match resolved {
        Ok(resolution) => ResolutionResult::LocalFile(canonicalize_or_normalize(resolution.path())),
        Err(_) => match lyze_stdlib::StdlibRegistry::global().lookup_bare_node_module(cleaned) {
            Some(canonical) => ResolutionResult::NodeBuiltin(canonical.into()),
            None => match try_self_package_fallback(db, from_file, cleaned, mode) {
                Some(path) => ResolutionResult::LocalFile(path),
                None => ResolutionResult::Unresolved,
            },
        },
    }
}

fn has_known_file_extension(specifier: &str) -> bool {
    specifier.ends_with(".js")
        || specifier.ends_with(".mjs")
        || specifier.ends_with(".cjs")
        || specifier.ends_with(".jsx")
        || specifier.ends_with(".d.ts")
        || specifier.ends_with(".json")
}

fn resolve_options(mode: ResolveMode) -> ResolveOptions {
    let condition_names = match mode {
        ResolveMode::Esm => vec!["node".into(), "import".into()],
        ResolveMode::Cjs => vec!["node".into(), "require".into()],
        ResolveMode::Types => vec![
            "types".into(),
            "import".into(),
            "node".into(),
            "default".into(),
        ],
    };

    let (main_fields, extensions) = match mode {
        ResolveMode::Types => (
            vec![
                "types".into(),
                "typings".into(),
                "module".into(),
                "main".into(),
            ],
            vec![
                ".d.ts".into(),
                ".d.mts".into(),
                ".d.cts".into(),
                ".js".into(),
                ".mjs".into(),
                ".cjs".into(),
                ".jsx".into(),
                ".json".into(),
            ],
        ),
        ResolveMode::Esm | ResolveMode::Cjs => (
            vec!["module".into(), "main".into()],
            vec![
                ".js".into(),
                ".mjs".into(),
                ".cjs".into(),
                ".jsx".into(),
                ".d.ts".into(),
                ".json".into(),
            ],
        ),
    };

    ResolveOptions {
        tsconfig: Some(TsconfigDiscovery::Auto),
        condition_names,
        main_fields,
        extensions,
        ..ResolveOptions::default()
    }
}

struct ResolverBundle {
    esm: ResolverGeneric<OverlayFs>,
    cjs: ResolverGeneric<OverlayFs>,
    types: ResolverGeneric<OverlayFs>,
}

impl ResolverBundle {
    fn build(fs: OverlayFs) -> Self {
        Self {
            esm: ResolverGeneric::new_with_file_system(
                fs.clone(),
                resolve_options(ResolveMode::Esm),
            ),
            cjs: ResolverGeneric::new_with_file_system(
                fs.clone(),
                resolve_options(ResolveMode::Cjs),
            ),
            types: ResolverGeneric::new_with_file_system(fs, resolve_options(ResolveMode::Types)),
        }
    }

    fn get(&self, mode: ResolveMode) -> &ResolverGeneric<OverlayFs> {
        match mode {
            ResolveMode::Esm => &self.esm,
            ResolveMode::Cjs => &self.cjs,
            ResolveMode::Types => &self.types,
        }
    }
}

pub fn resolve_html_script_src(db: &dyn Db, html_file: SourceFile, src: &str) -> ResolutionResult {
    if src.starts_with("http://") || src.starts_with("https://") || src.starts_with("//") {
        return ResolutionResult::ExternalUrl(src.into());
    }

    let structure = html_structure(db, html_file);
    let active_base = structure.base_href.as_ref().map(|b| b.value.as_ref());
    let Some(base_url) = document_base_url(db, html_file, active_base) else {
        return ResolutionResult::Unresolved;
    };
    let web_root = web_root_for_html(db, html_file);
    let clean = strip_query_and_hash(src);

    match resolve_url_with_web_root(&base_url, &web_root, clean) {
        Some(url) => url_to_resolution(db, &url),
        None => ResolutionResult::Unresolved,
    }
}
