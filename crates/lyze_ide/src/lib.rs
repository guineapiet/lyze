mod code_actions;
mod code_actions_suggested;
mod code_actions_validate;
mod completion;
mod completion_scan;
mod goto_def;
mod goto_def_member;
mod hover;
mod html_ide;
mod inlay_hints;
mod references;
mod rename;
mod rename_cross;
mod rename_obj;
mod signature_help;
mod stdlib_ide;
mod suggested_narrow;
mod suggested_pool;
#[cfg(test)]
mod tests;
mod util;

use std::collections::BTreeMap;
use std::path::PathBuf;

pub use lyze_check::{CheckOptions, Diagnostic, Severity};
use lyze_db::{Db, SourceFile};
use lyze_hir::TextSpan;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HoverResult {
    pub contents: String,
    pub span: TextSpan,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Location {
    pub path: PathBuf,
    pub span: TextSpan,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum InlayHintKind {
    Type,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InlayHint {
    pub offset: u32,
    pub label: String,
    pub kind: InlayHintKind,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum CompletionKind {
    Property,
    Method,
    Function,
    Variable,
    Class,
    File,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CompletionItem {
    pub label: String,
    pub detail: Option<String>,
    pub kind: CompletionKind,
    pub documentation: Option<String>,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum SymbolKind {
    Function,
    Class,
    Variable,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DocumentSymbol {
    pub name: String,
    pub kind: SymbolKind,
    pub span: TextSpan,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParamInfo {
    pub label: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SignatureInfo {
    pub label: String,
    pub documentation: Option<String>,
    pub params: Vec<ParamInfo>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SignatureHelpResult {
    pub signatures: Vec<SignatureInfo>,
    pub active_signature: u32,
    pub active_parameter: u32,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum CodeActionKind {
    QuickFix,
    Refactor,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TextEdit {
    pub span: TextSpan,
    pub new_text: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CodeAction {
    pub title: String,
    pub kind: CodeActionKind,
    pub edits: Vec<TextEdit>,
    pub is_preferred: bool,
    pub diagnostic_code: Option<&'static str>,
}

pub fn diagnostics(db: &dyn Db, file: SourceFile, options: CheckOptions) -> Vec<Diagnostic> {
    lyze_check::check_file_with_options(db, file, options)
}

pub fn hover(db: &dyn Db, file: SourceFile, offset: u32) -> Option<HoverResult> {
    hover::hover(db, file, offset)
}

pub fn signature_help(db: &dyn Db, file: SourceFile, offset: u32) -> Option<SignatureHelpResult> {
    signature_help::signature_help(db, file, offset)
}

pub fn goto_definition(db: &dyn Db, file: SourceFile, offset: u32) -> Option<Location> {
    goto_def::goto_definition(db, file, offset)
}

pub fn inlay_hints(db: &dyn Db, file: SourceFile, range: Option<TextSpan>) -> Vec<InlayHint> {
    inlay_hints::inlay_hints(db, file, range)
}

pub fn completions(db: &dyn Db, file: SourceFile, offset: u32) -> Vec<CompletionItem> {
    completion::completions(db, file, offset)
}

pub fn find_references(db: &dyn Db, file: SourceFile, offset: u32) -> Vec<Location> {
    references::find_references(db, file, offset)
}

pub use rename::PrepareRenameResult;

pub fn prepare_rename(db: &dyn Db, file: SourceFile, offset: u32) -> Option<PrepareRenameResult> {
    rename::prepare_rename(db, file, offset)
}

pub fn rename(
    db: &dyn Db,
    file: SourceFile,
    offset: u32,
    new_name: &str,
) -> Option<BTreeMap<PathBuf, Vec<TextEdit>>> {
    rename::rename(db, file, offset, new_name)
}

pub fn document_symbols(db: &dyn Db, file: SourceFile) -> Vec<DocumentSymbol> {
    references::document_symbols(db, file)
}

pub fn code_actions(
    db: &dyn Db,
    file: SourceFile,
    range: TextSpan,
    options: CheckOptions,
) -> Vec<CodeAction> {
    code_actions::code_actions(db, file, range, options)
}
