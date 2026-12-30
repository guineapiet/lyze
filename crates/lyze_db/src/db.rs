use std::collections::HashMap;
use std::path::{Component, Path, PathBuf};
use std::sync::{Arc, RwLock};

use salsa::{Durability, Setter};

use crate::file::{FileKind, SourceFile};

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
}

#[salsa::db]
#[derive(Clone, Default)]
pub struct RootDatabase {
    storage: salsa::Storage<Self>,
    files: Arc<RwLock<HashMap<PathBuf, SourceFile>>>,
    virtual_files: Arc<RwLock<HashMap<PathBuf, Arc<str>>>>,
    workspace_root: Arc<RwLock<Option<PathBuf>>>,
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
        self.files
            .read()
            .unwrap_or_else(|e| e.into_inner())
            .values()
            .copied()
            .collect()
    }
}

impl RootDatabase {
    pub fn new() -> Self {
        Self::default()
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
        self.virtual_files
            .write()
            .unwrap_or_else(|e| e.into_inner())
            .insert(path, text.into());
    }

    pub fn set_file(
        &mut self,
        path: impl Into<PathBuf>,
        kind: FileKind,
        text: impl Into<Arc<str>>,
        durability: Durability,
    ) -> SourceFile {
        let path = canonicalize_or_normalize(&path.into());
        let text = text.into();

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
