use std::any::Any;
use std::path::{Component, Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, RwLock};

use rustc_hash::{FxHashMap, FxHashSet};
use salsa::{Durability, Setter};

use crate::file::{FileKind, SourceFile};

#[salsa::input]
pub struct WorkspaceManifest {
    #[returns(ref)]
    pub files: Arc<Vec<SourceFile>>,
    pub file_set_version: u64,
}

pub fn normalize_path(path: &Path) -> PathBuf {
    let mut out = PathBuf::new();
    for component in path.components() {
        match component {
            Component::Prefix(prefix) => out.push(prefix.as_os_str()),
            Component::RootDir => out.push(component.as_os_str()),
            Component::CurDir => {}
            Component::ParentDir => {
                if matches!(out.components().next_back(), Some(Component::Normal(_))) {
                    out.pop();
                } else if !matches!(out.components().next_back(), Some(Component::RootDir)) {
                    out.push(component.as_os_str());
                }
            }
            Component::Normal(part) => out.push(part),
        }
    }
    if out.as_os_str().is_empty() {
        out.push(".");
    }
    out
}

pub fn canonicalize_or_normalize(path: &Path) -> PathBuf {
    if let Ok(canon) = std::fs::canonicalize(path) {
        return canon;
    }
    normalize_path(path)
}

#[salsa::db]
pub trait Db: salsa::Database {
    fn file_for_path(&self, path: &Path) -> Option<SourceFile>;

    fn workspace_root(&self) -> Option<PathBuf> {
        None
    }

    fn read_virtual_file(&self, path: &Path) -> Option<Arc<str>> {
        self.file_for_path(path).map(|f| f.text(self).clone())
    }

    fn virtual_files(&self) -> Vec<(PathBuf, Arc<str>)> {
        Vec::new()
    }

    fn all_files(&self) -> Vec<SourceFile> {
        Vec::new()
    }

    fn removed_files(&self) -> Vec<PathBuf> {
        Vec::new()
    }

    fn file_set_version(&self) -> Option<u64> {
        None
    }

    fn cached_resolver(&self) -> Option<(u64, Arc<dyn Any + Send + Sync>)> {
        None
    }

    fn store_cached_resolver(&self, _version: u64, _cache: Arc<dyn Any + Send + Sync>) {}

    fn has_normalized_file(&self, path: &Path) -> bool {
        self.file_for_path(path).is_some()
    }
}

type ResolverCacheSlot = Option<(u64, Arc<dyn Any + Send + Sync>)>;

#[salsa::db]
#[derive(Clone, Default)]
pub struct RootDatabase {
    storage: salsa::Storage<Self>,
    files: Arc<RwLock<FxHashMap<PathBuf, SourceFile>>>,
    removed_files: Arc<RwLock<FxHashSet<PathBuf>>>,
    virtual_files: Arc<RwLock<FxHashMap<PathBuf, Arc<str>>>>,
    workspace_root: Arc<RwLock<Option<PathBuf>>>,
    file_set_version: Arc<AtomicU64>,
    manifest: Arc<RwLock<Option<WorkspaceManifest>>>,
    resolver_cache: Arc<RwLock<ResolverCacheSlot>>,
}

#[salsa::db]
impl salsa::Database for RootDatabase {}

#[salsa::db]
impl Db for RootDatabase {
    fn file_for_path(&self, path: &Path) -> Option<SourceFile> {
        let normalized = canonicalize_or_normalize(path);
        self.files
            .read()
            .unwrap_or_else(|e| e.into_inner())
            .get(&normalized)
            .copied()
    }

    fn workspace_root(&self) -> Option<PathBuf> {
        self.workspace_root
            .read()
            .unwrap_or_else(|e| e.into_inner())
            .clone()
    }

    fn read_virtual_file(&self, path: &Path) -> Option<Arc<str>> {
        let normalized = canonicalize_or_normalize(path);
        if let Some(file) = self
            .files
            .read()
            .unwrap_or_else(|e| e.into_inner())
            .get(&normalized)
            .copied()
        {
            return Some(file.text(self).clone());
        }
        self.virtual_files
            .read()
            .unwrap_or_else(|e| e.into_inner())
            .get(&normalized)
            .cloned()
    }

    fn virtual_files(&self) -> Vec<(PathBuf, Arc<str>)> {
        self.virtual_files
            .read()
            .unwrap_or_else(|e| e.into_inner())
            .iter()
            .map(|(path, text)| (path.clone(), text.clone()))
            .collect()
    }

    fn all_files(&self) -> Vec<SourceFile> {
        if let Some(manifest) = *self.manifest.read().unwrap_or_else(|e| e.into_inner()) {
            return manifest.files(self).to_vec();
        }
        self.files
            .read()
            .unwrap_or_else(|e| e.into_inner())
            .values()
            .copied()
            .collect()
    }

    fn removed_files(&self) -> Vec<PathBuf> {
        self.removed_files
            .read()
            .unwrap_or_else(|e| e.into_inner())
            .iter()
            .cloned()
            .collect()
    }

    fn file_set_version(&self) -> Option<u64> {
        if let Some(manifest) = *self.manifest.read().unwrap_or_else(|e| e.into_inner()) {
            return Some(*manifest.file_set_version(self));
        }
        Some(self.file_set_version.load(Ordering::Acquire))
    }

    fn cached_resolver(&self) -> Option<(u64, Arc<dyn Any + Send + Sync>)> {
        self.resolver_cache
            .read()
            .unwrap_or_else(|e| e.into_inner())
            .clone()
    }

    fn store_cached_resolver(&self, version: u64, cache: Arc<dyn Any + Send + Sync>) {
        let mut slot = self
            .resolver_cache
            .write()
            .unwrap_or_else(|e| e.into_inner());
        if slot.as_ref().is_none_or(|(v, _)| *v <= version) {
            *slot = Some((version, cache));
        }
    }

    fn has_normalized_file(&self, path: &Path) -> bool {
        self.files
            .read()
            .unwrap_or_else(|e| e.into_inner())
            .contains_key(path)
    }
}

impl RootDatabase {
    pub fn new() -> Self {
        let mut db = Self::default();
        db.ensure_manifest();
        db
    }

    fn ensure_manifest(&mut self) -> WorkspaceManifest {
        if let Some(m) = *self.manifest.read().unwrap_or_else(|e| e.into_inner()) {
            return m;
        }
        let files: Vec<SourceFile> = self
            .files
            .read()
            .unwrap_or_else(|e| e.into_inner())
            .values()
            .copied()
            .collect();
        let ver = self.file_set_version.load(Ordering::Acquire);
        let m = WorkspaceManifest::builder(Arc::new(files), ver)
            .files_durability(Durability::MEDIUM)
            .file_set_version_durability(Durability::MEDIUM)
            .new(self);
        *self.manifest.write().unwrap_or_else(|e| e.into_inner()) = Some(m);
        m
    }

    fn sync_manifest_files(&mut self) {
        let mut files: Vec<SourceFile> = self
            .files
            .read()
            .unwrap_or_else(|e| e.into_inner())
            .values()
            .copied()
            .collect();
        files.sort_by_key(|f| f.path(self).to_path_buf());
        let ver = self.file_set_version.fetch_add(1, Ordering::Release) + 1;
        let m = self.ensure_manifest();
        m.set_files(self)
            .with_durability(Durability::MEDIUM)
            .to(Arc::new(files));
        m.set_file_set_version(self)
            .with_durability(Durability::MEDIUM)
            .to(ver);
    }

    fn bump_manifest_version(&mut self) {
        let ver = self.file_set_version.fetch_add(1, Ordering::Release) + 1;
        let m = self.ensure_manifest();
        m.set_file_set_version(self)
            .with_durability(Durability::MEDIUM)
            .to(ver);
    }

    pub fn set_workspace_root(&mut self, root: impl Into<PathBuf>) {
        let normalized = canonicalize_or_normalize(&root.into());
        *self
            .workspace_root
            .write()
            .unwrap_or_else(|e| e.into_inner()) = Some(normalized);
    }

    pub fn set_virtual_file(&mut self, path: impl Into<PathBuf>, text: impl Into<Arc<str>>) {
        let path = normalize_path(&path.into());
        self.removed_files
            .write()
            .unwrap_or_else(|e| e.into_inner())
            .remove(&path);
        self.virtual_files
            .write()
            .unwrap_or_else(|e| e.into_inner())
            .insert(path, text.into());
        self.bump_manifest_version();
    }

    pub fn set_file(
        &mut self,
        path: impl Into<PathBuf>,
        kind: FileKind,
        text: impl Into<Arc<str>>,
        durability: Durability,
    ) -> SourceFile {
        let path = canonicalize_or_normalize(&path.into());
        let raw_text = text.into();
        let text = if u32::try_from(raw_text.len()).is_err() {
            Arc::from("")
        } else {
            raw_text
        };
        self.removed_files
            .write()
            .unwrap_or_else(|e| e.into_inner())
            .remove(&path);

        if let Some(file) = Db::file_for_path(self, &path) {
            if file.kind(self) != kind {
                file.set_kind(self).with_durability(durability).to(kind);
            }
            file.set_text(self).with_durability(durability).to(text);
            return file;
        }

        let file = SourceFile::builder(path.clone(), kind, text)
            .path_durability(durability)
            .kind_durability(durability)
            .text_durability(durability)
            .new(self);

        self.files
            .write()
            .unwrap_or_else(|e| e.into_inner())
            .insert(path, file);
        self.sync_manifest_files();

        file
    }

    pub fn set_file_from_path(
        &mut self,
        path: impl Into<PathBuf>,
        text: impl Into<Arc<str>>,
        durability: Durability,
    ) -> Option<SourceFile> {
        let path = normalize_path(&path.into());
        let kind = FileKind::from_path(&path)?;
        Some(self.set_file(path, kind, text, durability))
    }

    pub fn file_for_path(&self, path: &Path) -> Option<SourceFile> {
        Db::file_for_path(self, path)
    }

    pub fn remove_file(&mut self, path: &Path) -> bool {
        let normalized = canonicalize_or_normalize(path);
        let removed = self
            .files
            .write()
            .unwrap_or_else(|e| e.into_inner())
            .remove(&normalized);
        let Some(file) = removed else {
            return false;
        };
        self.removed_files
            .write()
            .unwrap_or_else(|e| e.into_inner())
            .insert(normalized);
        self.sync_manifest_files();
        file.set_text(self)
            .with_durability(Durability::LOW)
            .to(Arc::from(""));
        true
    }

    pub fn all_files(&self) -> Vec<SourceFile> {
        Db::all_files(self)
    }

    pub fn snapshot(&self) -> Self {
        self.clone()
    }
}
