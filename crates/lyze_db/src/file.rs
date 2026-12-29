use std::path::{Path, PathBuf};
use std::sync::Arc;

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum FileKind {
    Js,
    Jsx,
    Dts,
    Html,
}

impl FileKind {
    pub fn from_path(path: &Path) -> Option<Self> {
        let lower = path.file_name()?.to_str()?.to_ascii_lowercase();
        if lower.ends_with(".d.ts") || lower.ends_with(".d.mts") || lower.ends_with(".d.cts") {
            return Some(Self::Dts);
        }

        let ext = path.extension()?.to_str()?.to_ascii_lowercase();
        match ext.as_str() {
            "js" | "mjs" | "cjs" => Some(Self::Js),
            "jsx" => Some(Self::Jsx),
            "html" | "htm" => Some(Self::Html),
            _ => None,
        }
    }

    #[inline]
    pub const fn is_html(self) -> bool {
        matches!(self, Self::Html)
    }

    #[inline]
    pub const fn is_js_like(self) -> bool {
        matches!(self, Self::Js | Self::Jsx)
    }
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct ScriptId(pub u32);

#[salsa::input(debug)]
pub struct SourceFile {
    #[returns(ref)]
    pub path: PathBuf,
    #[returns(copy)]
    pub kind: FileKind,
    #[returns(ref)]
    pub text: Arc<str>,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum JsUnit {
    Standalone(SourceFile),
    Embedded { host: SourceFile, script: ScriptId },
}
