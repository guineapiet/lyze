mod db;
mod file;
#[path = "line_index.rs"]
mod lines;

pub use crate::db::{Db, RootDatabase};
pub use crate::file::{FileKind, JsUnit, ScriptId, SourceFile};
pub use crate::lines::{LineCol, PositionEncoding, SourceLineIndex, line_index};
pub use salsa::{Durability, Setter};
