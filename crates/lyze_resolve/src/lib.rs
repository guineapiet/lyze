mod importmap;

use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::{fs, io};

use lyze_db::{Db, SourceFile, normalize_path};
use lyze_hir::html_structure;
use oxc_resolver::{
    FileMetadata, FileSystem, ResolveError, ResolveOptions, ResolverGeneric, TsconfigDiscovery,
};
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
    ExternalUrl(Box<str>),
    Unresolved,
}

#[derive(Clone, Debug, Default)]
pub struct OverlayFs {
    files: Arc<HashMap<PathBuf, Arc<str>>>,
    known_files: Arc<HashSet<PathBuf>>,
    dirs: Arc<HashSet<PathBuf>>,
}

impl OverlayFs {
    pub fn from_db(db: &dyn Db) -> Self {
        let mut files = HashMap::new();
        let mut known_files = HashSet::new();
        let mut dirs = HashSet::new();
        let mut record_dirs = |norm: &Path| {
            let mut ancestor = norm.parent();
            while let Some(dir) = ancestor {
                if !dirs.insert(dir.to_path_buf()) {
                    break;
                }
                ancestor = dir.parent();
            }
        };
        for file in db.all_files() {
            let norm = normalize_path(file.path(db));
            record_dirs(&norm);
            known_files.insert(norm);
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
        fs::read(path)
    }

    fn read_to_string(&self, path: &Path) -> io::Result<String> {
        let norm = normalize_path(path);
        if let Some(text) = self.files.get(&norm) {
            return Ok(text.to_string());
        }
        fs::read_to_string(path)
    }

    fn metadata(&self, path: &Path) -> io::Result<FileMetadata> {
        let norm = normalize_path(path);
        if self.known_files.contains(&norm) {
            return Ok(FileMetadata::new(true, false, false));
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
    let norm = normalize_path(&path);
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

fn is_node_builtin(specifier: &str) -> bool {
    matches!(
        specifier,
        "fs" | "path"
            | "url"
            | "os"
            | "crypto"
            | "http"
            | "https"
            | "stream"
            | "util"
            | "events"
            | "buffer"
            | "child_process"
            | "net"
            | "tls"
            | "zlib"
            | "readline"
            | "timers"
            | "worker_threads"
            | "assert"
            | "process"
            | "fs/promises"
            | "timers/promises"
            | "stream/promises"
    )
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
        return ResolutionResult::ExternalUrl(specifier.into());
    }

    let cleaned = if is_url_like(specifier) {
        strip_query_and_hash(specifier)
    } else {
        specifier
    };

    if from_file.path(db).parent().is_none() {
        return ResolutionResult::Unresolved;
    }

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

    let options = ResolveOptions {
        tsconfig: Some(TsconfigDiscovery::Auto),
        condition_names,
        extensions: vec![
            ".js".into(),
            ".mjs".into(),
            ".cjs".into(),
            ".jsx".into(),
            ".d.ts".into(),
            ".json".into(),
        ],
        ..ResolveOptions::default()
    };

    let resolver = ResolverGeneric::new_with_file_system(OverlayFs::from_db(db), options);
    match resolver.resolve_file(from_file.path(db), cleaned) {
        Ok(resolution) => ResolutionResult::LocalFile(normalize_path(resolution.path())),
        Err(_) if is_node_builtin(cleaned) => ResolutionResult::ExternalUrl(specifier.into()),
        Err(_) => ResolutionResult::Unresolved,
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
