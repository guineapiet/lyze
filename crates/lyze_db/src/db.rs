use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::sync::{Arc, RwLock};

use salsa::{Durability, Setter};

use crate::file::{FileKind, SourceFile};

#[salsa::db]
pub trait Db: salsa::Database {}

#[salsa::db]
#[derive(Clone, Default)]
pub struct RootDatabase {
    storage: salsa::Storage<Self>,
    files: Arc<RwLock<HashMap<PathBuf, SourceFile>>>,
}

#[salsa::db]
impl salsa::Database for RootDatabase {}

#[salsa::db]
impl Db for RootDatabase {}

impl RootDatabase {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn set_file(
        &mut self,
        path: impl Into<PathBuf>,
        kind: FileKind,
        text: impl Into<Arc<str>>,
        durability: Durability,
    ) -> SourceFile {
        let path = path.into();
        let text = text.into();

        if let Some(file) = self.file_for_path(&path) {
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
        let path = path.into();
        let kind = FileKind::from_path(&path)?;
        Some(self.set_file(path, kind, text, durability))
    }

    pub fn file_for_path(&self, path: &Path) -> Option<SourceFile> {
        self.files
            .read()
            .unwrap_or_else(|e| e.into_inner())
            .get(path)
            .copied()
    }

    pub fn all_files(&self) -> Vec<SourceFile> {
        self.files
            .read()
            .unwrap_or_else(|e| e.into_inner())
            .values()
            .copied()
            .collect()
    }

    pub fn snapshot(&self) -> Self {
        self.clone()
    }
}
