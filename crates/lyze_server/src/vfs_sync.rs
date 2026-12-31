use std::path::{Path, PathBuf};
use std::sync::Arc;

use gen_lsp_types::{
    CancelParams, DidChangeTextDocumentParams, DidChangeWatchedFilesParams,
    DidCloseTextDocumentParams, DidOpenTextDocumentParams, DidSaveTextDocumentParams,
    FileChangeType, Id, InitializeParams, PublishDiagnosticsParams, TextDocumentContentChangeEvent,
    Uri, WorkspaceFolders,
};
use ignore::WalkBuilder;
use lsp_server::{Connection, Message, Notification, RequestId};
use lyze_check::hydrate_reachable_dependencies;
use lyze_db::{
    Durability, FileKind, LineCol, RootDatabase, SourceFile, SourceLineIndex, line_index,
    normalize_path,
};
use lyze_ide::CheckOptions;

use crate::ServerState;
use crate::convert::{to_lsp_diagnostic, uri_to_path};

pub(crate) fn load_initial_workspace(db: &mut RootDatabase, params: &InitializeParams) {
    let mut roots: Vec<PathBuf> = Vec::new();

    if let Some(WorkspaceFolders::WorkspaceFolderList(folders)) =
        &params.workspace_folders_initialize_params.workspace_folders
    {
        for folder in folders {
            if let Some(path) = uri_to_path(&folder.uri) {
                roots.push(path);
            }
        }
    }

    #[allow(deprecated)]
    if roots.is_empty()
        && let Some(root_uri) = &params.root_uri
        && let Some(path) = uri_to_path(root_uri)
    {
        roots.push(path);
    }

    if let Some(first) = roots.first() {
        db.set_workspace_root(first.clone());
    }

    let mut loaded_files = Vec::new();
    for root in &roots {
        if !root.is_dir() {
            continue;
        }
        for entry in WalkBuilder::new(root)
            .filter_entry(|e| {
                if e.depth() == 0 {
                    return true;
                }
                let name = e.file_name();
                name != "node_modules"
                    && name != ".git"
                    && name != "dist"
                    && name != "build"
                    && name != "out"
                    && name != ".next"
                    && name != "coverage"
            })
            .build()
        {
            let Ok(entry) = entry else {
                continue;
            };
            if !entry.file_type().is_some_and(|ft| ft.is_file()) {
                continue;
            }
            let path = entry.into_path();
            if let Some(kind) = FileKind::from_path(&path)
                && (kind.is_js_like() || kind.is_html())
                && let Ok(text) = std::fs::read_to_string(&path)
            {
                let file = db.set_file(path, kind, Arc::<str>::from(text), Durability::LOW);
                loaded_files.push(file);
            }
        }
    }
    if !loaded_files.is_empty() {
        hydrate_reachable_dependencies(db, &loaded_files);
    }
}

pub(crate) fn handle_notification(
    connection: &Connection,
    state: &mut ServerState,
    notif: Notification,
) {
    match notif.method.as_str() {
        "textDocument/didOpen" => {
            let Ok(params) = serde_json::from_value::<DidOpenTextDocumentParams>(notif.params)
            else {
                return;
            };
            let uri = params.text_document.uri;
            let Some(path) = uri_to_path(&uri) else {
                return;
            };
            let normalized = normalize_path(&path);
            let Some(file) = state.db.set_file_from_path(
                &normalized,
                Arc::<str>::from(params.text_document.text),
                Durability::LOW,
            ) else {
                return;
            };
            state.open_files.insert(normalized);
            let version = params.text_document.version;
            hydrate_reachable_dependencies(&mut state.db, &[file]);
            publish_diagnostics(connection, state, file, &uri, Some(version));
        }
        "textDocument/didChange" => {
            let Ok(params) = serde_json::from_value::<DidChangeTextDocumentParams>(notif.params)
            else {
                return;
            };
            let uri = params.text_document.text_document_identifier.uri;
            let Some(path) = uri_to_path(&uri) else {
                return;
            };
            let normalized = normalize_path(&path);
            let Some(file) = state.db.file_for_path(&normalized) else {
                return;
            };
            let mut text = file.text(&state.db).to_string();
            for change in params.content_changes {
                match change {
                    TextDocumentContentChangeEvent::TextDocumentContentChangePartial(part) => {
                        let start = LineCol {
                            line: part.range.start.line,
                            col: part.range.start.character,
                        };
                        let end = LineCol {
                            line: part.range.end.line,
                            col: part.range.end.character,
                        };
                        text = SourceLineIndex::apply_incremental_edit(
                            &text,
                            start,
                            end,
                            state.encoding,
                            &part.text,
                        );
                    }
                    TextDocumentContentChangeEvent::TextDocumentContentChangeWholeDocument(
                        whole,
                    ) => {
                        text = whole.text;
                    }
                }
            }
            let Some(updated) =
                state
                    .db
                    .set_file_from_path(&normalized, Arc::<str>::from(text), Durability::LOW)
            else {
                return;
            };
            let version = params.text_document.version;
            hydrate_reachable_dependencies(&mut state.db, &[updated]);
            publish_diagnostics(connection, state, updated, &uri, Some(version));
        }
        "textDocument/didClose" => {
            let Ok(params) = serde_json::from_value::<DidCloseTextDocumentParams>(notif.params)
            else {
                return;
            };
            let uri = params.text_document.uri;
            let Some(path) = uri_to_path(&uri) else {
                return;
            };
            let normalized = normalize_path(&path);
            state.open_files.remove(&normalized);
            if let Ok(disk_text) = std::fs::read_to_string(&normalized) {
                state.db.set_file_from_path(
                    &normalized,
                    Arc::<str>::from(disk_text),
                    Durability::LOW,
                );
            } else {
                state.db.remove_file(&normalized);
            }
            clear_published_diagnostics(connection, &uri);
        }
        "textDocument/didSave" => {
            let Ok(params) = serde_json::from_value::<DidSaveTextDocumentParams>(notif.params)
            else {
                return;
            };
            let uri = params.text_document.uri;
            let Some(path) = uri_to_path(&uri) else {
                return;
            };
            let normalized = normalize_path(&path);
            let text = params
                .text
                .or_else(|| std::fs::read_to_string(&normalized).ok());
            if let Some(text) = text
                && let Some(file) = state.db.set_file_from_path(
                    &normalized,
                    Arc::<str>::from(text),
                    Durability::LOW,
                )
            {
                hydrate_reachable_dependencies(&mut state.db, &[file]);
                publish_diagnostics(connection, state, file, &uri, None);
            }
        }
        "workspace/didChangeWatchedFiles" => {
            let Ok(params) = serde_json::from_value::<DidChangeWatchedFilesParams>(notif.params)
            else {
                return;
            };
            for change in params.changes {
                let Some(path) = uri_to_path(&change.uri) else {
                    continue;
                };
                if is_in_node_modules(&path) {
                    continue;
                }
                let normalized = normalize_path(&path);
                if state.open_files.contains(&normalized) {
                    continue;
                }
                if change.kind == FileChangeType::Deleted {
                    state.db.remove_file(&normalized);
                    continue;
                }
                match std::fs::read_to_string(&normalized) {
                    Ok(disk_text) => {
                        state.db.set_file_from_path(
                            &normalized,
                            Arc::<str>::from(disk_text),
                            Durability::LOW,
                        );
                    }
                    Err(err) if err.kind() == std::io::ErrorKind::NotFound => {
                        state.db.remove_file(&normalized);
                    }
                    Err(_) => {}
                }
            }
        }
        "$/cancelRequest" => {
            let Ok(params) = serde_json::from_value::<CancelParams>(notif.params) else {
                return;
            };
            let req_id = match params.id {
                Id::Int(n) => RequestId::from(n),
                Id::String(s) => RequestId::from(s),
            };
            state
                .cancelled
                .lock()
                .unwrap_or_else(|e| e.into_inner())
                .insert(req_id);
        }
        _ => {}
    }
}

fn is_in_node_modules(path: &Path) -> bool {
    path.components().any(|c| c.as_os_str() == "node_modules")
}

fn clear_published_diagnostics(connection: &Connection, uri: &Uri) {
    let params = PublishDiagnosticsParams {
        uri: uri.clone(),
        version: None,
        diagnostics: Vec::new(),
    };
    if let Ok(value) = serde_json::to_value(params) {
        let notif = Notification {
            method: "textDocument/publishDiagnostics".to_string(),
            params: value,
        };
        let _ = connection.sender.send(Message::Notification(notif));
    }
}

fn publish_diagnostics(
    connection: &Connection,
    state: &ServerState,
    file: SourceFile,
    uri: &Uri,
    version: Option<i32>,
) {
    let diags = lyze_ide::diagnostics(&state.db, file, CheckOptions::default());
    let text = file.text(&state.db);
    let idx = line_index(&state.db, file);
    let lsp_diags = diags
        .iter()
        .map(|d| to_lsp_diagnostic(d, idx, state.encoding, text, uri))
        .collect();
    let params = PublishDiagnosticsParams {
        uri: uri.clone(),
        version,
        diagnostics: lsp_diags,
    };
    if let Ok(value) = serde_json::to_value(params) {
        let notif = Notification {
            method: "textDocument/publishDiagnostics".to_string(),
            params: value,
        };
        let _ = connection.sender.send(Message::Notification(notif));
    }
}
