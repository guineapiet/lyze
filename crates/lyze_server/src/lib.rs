mod convert;

use std::collections::HashSet;
use std::panic::AssertUnwindSafe;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};
use std::thread;

use crossbeam_channel::{Receiver, Sender, select, unbounded};
use gen_lsp_types::{
    CancelParams, CompletionOptions, CompletionParams, CompletionResponse, Contents, Definition,
    DefinitionParams, DefinitionResponse, DiagnosticOptions, DiagnosticProvider,
    DidChangeTextDocumentParams, DidChangeWatchedFilesParams, DidCloseTextDocumentParams,
    DidOpenTextDocumentParams, DidSaveTextDocumentParams, DocumentDiagnosticParams,
    DocumentDiagnosticReport, DocumentSymbolParams, DocumentSymbolResponse, FileChangeType,
    FullDocumentDiagnosticReport, Hover, HoverParams, Id, InitializeParams, InlayHintParams,
    MarkupContent, MarkupKind, PositionEncodingKind, PublishDiagnosticsParams, ReferenceParams,
    RelatedFullDocumentDiagnosticReport, RelatedUnchangedDocumentDiagnosticReport, Save,
    SaveOptions, ServerCapabilities, SignatureHelpOptions, SignatureHelpParams,
    TextDocumentContentChangeEvent, TextDocumentSync, TextDocumentSyncKind,
    TextDocumentSyncOptions, UnchangedDocumentDiagnosticReport, Uri, WorkDoneProgressOptions,
    WorkspaceFolders,
};
use ignore::WalkBuilder;
use lsp_server::{Connection, ErrorCode, Message, Notification, Request, RequestId, Response};
use lyze_db::{
    Durability, FileKind, LineCol, PositionEncoding, RootDatabase, SourceFile, SourceLineIndex,
    line_index, normalize_path,
};
use lyze_hir::TextSpan;
use lyze_ide::CheckOptions;
use serde_json::Value;

use crate::convert::{
    diagnostics_result_id, path_to_uri, pos_to_byte_offset, to_lsp_completion_item,
    to_lsp_diagnostic, to_lsp_document_symbol, to_lsp_inlay_hint, to_lsp_location,
    to_lsp_signature_help, uri_to_path,
};

struct WorkItem {
    req: Request,
    db: RootDatabase,
    encoding: PositionEncoding,
    cancelled: Arc<Mutex<HashSet<RequestId>>>,
}

struct WorkerResult {
    response: Response,
}

struct ServerState {
    db: RootDatabase,
    encoding: PositionEncoding,
    pull_diagnostics: bool,
    open_files: HashSet<PathBuf>,
    cancelled: Arc<Mutex<HashSet<RequestId>>>,
}

pub fn run_stdio() -> Result<(), Box<dyn std::error::Error>> {
    let (connection, io_threads) = Connection::stdio();
    let result = run_connection(connection);
    io_threads.join()?;
    result
}

pub fn run_connection(connection: Connection) -> Result<(), Box<dyn std::error::Error>> {
    let (init_id, init_params_value) = connection.initialize_start()?;
    let init_params: InitializeParams =
        serde_json::from_value(init_params_value).unwrap_or_default();

    let encoding = negotiate_encoding(&init_params);
    let pull_diagnostics = client_supports_pull_diagnostics(&init_params);
    let capabilities = server_capabilities(encoding);

    let init_result = serde_json::json!({
        "capabilities": capabilities,
        "serverInfo": {
            "name": "lyze",
            "version": env!("CARGO_PKG_VERSION"),
        }
    });
    connection.initialize_finish(init_id, init_result)?;

    let mut db = RootDatabase::new();
    load_initial_workspace(&mut db, &init_params);

    let mut state = ServerState {
        db,
        encoding,
        pull_diagnostics,
        open_files: HashSet::new(),
        cancelled: Arc::new(Mutex::new(HashSet::new())),
    };

    let (work_tx, work_rx) = unbounded::<WorkItem>();
    let (result_tx, result_rx) = unbounded::<WorkerResult>();
    let worker_count = thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(4)
        .clamp(1, 4);

    let mut workers = Vec::with_capacity(worker_count);
    for _ in 0..worker_count {
        let rx = work_rx.clone();
        let tx = result_tx.clone();
        workers.push(thread::spawn(move || worker_loop(rx, tx)));
    }
    drop(work_rx);
    drop(result_tx);

    let loop_result = main_loop(&connection, &mut state, &work_tx, &result_rx);

    drop(work_tx);
    for handle in workers {
        let _ = handle.join();
    }

    loop_result
}

fn negotiate_encoding(params: &InitializeParams) -> PositionEncoding {
    if let Some(encodings) = params
        .capabilities
        .general
        .as_ref()
        .and_then(|g| g.position_encodings.as_ref())
    {
        for enc in encodings {
            match enc {
                PositionEncodingKind::UTF8 => return PositionEncoding::Utf8,
                PositionEncodingKind::UTF16 => return PositionEncoding::Utf16,
                _ => {}
            }
        }
    }
    PositionEncoding::Utf16
}

fn client_supports_pull_diagnostics(params: &InitializeParams) -> bool {
    params
        .capabilities
        .text_document
        .as_ref()
        .and_then(|td| td.diagnostic.as_ref())
        .is_some()
}

fn server_capabilities(encoding: PositionEncoding) -> ServerCapabilities {
    let position_encoding = match encoding {
        PositionEncoding::Utf8 => PositionEncodingKind::UTF8,
        PositionEncoding::Utf16 => PositionEncodingKind::UTF16,
    };

    ServerCapabilities {
        position_encoding: Some(position_encoding),
        text_document_sync: Some(TextDocumentSync::Options(TextDocumentSyncOptions {
            open_close: Some(true),
            change: Some(TextDocumentSyncKind::Incremental),
            will_save: None,
            will_save_wait_until: None,
            save: Some(Save::SaveOptions(SaveOptions {
                include_text: Some(true),
            })),
        })),
        hover_provider: Some(true.into()),
        definition_provider: Some(true.into()),
        references_provider: Some(true.into()),
        inlay_hint_provider: Some(true.into()),
        completion_provider: Some(CompletionOptions {
            trigger_characters: Some(vec![
                ".".to_string(),
                "\"".to_string(),
                "'".to_string(),
                "/".to_string(),
            ]),
            ..Default::default()
        }),
        signature_help_provider: Some(SignatureHelpOptions {
            trigger_characters: Some(vec!["(".to_string(), ",".to_string()]),
            ..Default::default()
        }),
        document_symbol_provider: Some(true.into()),
        diagnostic_provider: Some(DiagnosticProvider::DiagnosticOptions(DiagnosticOptions {
            identifier: Some("lyze".to_string()),
            inter_file_dependencies: true,
            workspace_diagnostics: false,
            work_done_progress_options: WorkDoneProgressOptions::default(),
        })),
        ..Default::default()
    }
}

fn load_initial_workspace(db: &mut RootDatabase, params: &InitializeParams) {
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

    for root in &roots {
        if !root.is_dir() {
            continue;
        }
        for entry in WalkBuilder::new(root)
            .filter_entry(|e| e.depth() == 0 || e.file_name() != "node_modules")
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
                db.set_file(path, kind, Arc::<str>::from(text), Durability::LOW);
            }
        }
    }
}

fn main_loop(
    connection: &Connection,
    state: &mut ServerState,
    work_tx: &Sender<WorkItem>,
    result_rx: &Receiver<WorkerResult>,
) -> Result<(), Box<dyn std::error::Error>> {
    loop {
        select! {
            recv(result_rx) -> worker_msg => {
                if let Ok(result) = worker_msg {
                    let _ = connection.sender.send(Message::Response(result.response));
                }
            }
            recv(connection.receiver) -> client_msg => {
                let Ok(msg) = client_msg else {
                    return Ok(());
                };
                match msg {
                    Message::Request(req) => {
                        if connection.handle_shutdown(&req)? {
                            return Ok(());
                        }
                        if is_supported_request(&req.method) {
                            let item = WorkItem {
                                req,
                                db: state.db.snapshot(),
                                encoding: state.encoding,
                                cancelled: Arc::clone(&state.cancelled),
                            };
                            let _ = work_tx.send(item);
                        } else {
                            let resp = Response::new_err(
                                req.id,
                                ErrorCode::MethodNotFound as i32,
                                format!("unsupported method: {}", req.method),
                            );
                            let _ = connection.sender.send(Message::Response(resp));
                        }
                    }
                    Message::Notification(notif) => {
                        if notif.method == "exit" {
                            return Ok(());
                        }
                        handle_notification(connection, state, notif);
                    }
                    Message::Response(_) => {}
                }
            }
        }
    }
}

fn is_supported_request(method: &str) -> bool {
    matches!(
        method,
        "textDocument/diagnostic"
            | "textDocument/hover"
            | "textDocument/definition"
            | "textDocument/references"
            | "textDocument/inlayHint"
            | "textDocument/completion"
            | "textDocument/signatureHelp"
            | "textDocument/documentSymbol"
    )
}

fn handle_notification(connection: &Connection, state: &mut ServerState, notif: Notification) {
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
            if !state.pull_diagnostics {
                publish_diagnostics(connection, state, file, &uri);
            }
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
            if !state.pull_diagnostics {
                publish_diagnostics(connection, state, updated, &uri);
            }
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
            } else if state.db.remove_file(&normalized) {
                clear_published_diagnostics(connection, &uri);
            }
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
                && !state.pull_diagnostics
            {
                publish_diagnostics(connection, state, file, &uri);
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

fn publish_diagnostics(connection: &Connection, state: &ServerState, file: SourceFile, uri: &Uri) {
    let diags = lyze_ide::diagnostics(&state.db, file, CheckOptions::default());
    let text = file.text(&state.db);
    let idx = line_index(&state.db, file);
    let lsp_diags = diags
        .iter()
        .map(|d| to_lsp_diagnostic(d, idx, state.encoding, text, uri))
        .collect();
    let params = PublishDiagnosticsParams {
        uri: uri.clone(),
        version: None,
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

fn worker_loop(work_rx: Receiver<WorkItem>, result_tx: Sender<WorkerResult>) {
    while let Ok(item) = work_rx.recv() {
        let id = item.req.id.clone();
        if take_cancelled(&item.cancelled, &id) {
            let _ = result_tx.send(WorkerResult {
                response: cancelled_response(id),
            });
            continue;
        }

        let response = salsa::Cancelled::catch(AssertUnwindSafe(|| {
            dispatch_request(&item.db, item.encoding, item.req)
        }))
        .unwrap_or_else(|_| cancelled_response(id.clone()));

        if take_cancelled(&item.cancelled, &id) {
            let _ = result_tx.send(WorkerResult {
                response: cancelled_response(id),
            });
            continue;
        }

        let _ = result_tx.send(WorkerResult { response });
    }
}

fn take_cancelled(set: &Mutex<HashSet<RequestId>>, id: &RequestId) -> bool {
    set.lock().unwrap_or_else(|e| e.into_inner()).remove(id)
}

fn cancelled_response(id: RequestId) -> Response {
    Response::new_err(
        id,
        ErrorCode::RequestCanceled as i32,
        "request cancelled".to_string(),
    )
}

fn dispatch_request(db: &RootDatabase, encoding: PositionEncoding, req: Request) -> Response {
    let id = req.id;
    let result = match req.method.as_str() {
        "textDocument/diagnostic" => handle_diagnostic(db, encoding, req.params),
        "textDocument/hover" => handle_hover(db, encoding, req.params),
        "textDocument/definition" => handle_definition(db, encoding, req.params),
        "textDocument/references" => handle_references(db, encoding, req.params),
        "textDocument/inlayHint" => handle_inlay_hint(db, encoding, req.params),
        "textDocument/completion" => handle_completion(db, encoding, req.params),
        "textDocument/signatureHelp" => handle_signature_help(db, encoding, req.params),
        "textDocument/documentSymbol" => handle_document_symbol(db, encoding, req.params),
        method => {
            return Response::new_err(
                id,
                ErrorCode::MethodNotFound as i32,
                format!("unsupported method: {method}"),
            );
        }
    };

    match result {
        Ok(value) => Response::new_ok(id, value),
        Err((code, message)) => Response::new_err(id, code as i32, message),
    }
}

fn file_from_uri(db: &RootDatabase, uri: &Uri) -> Option<SourceFile> {
    let path = uri_to_path(uri)?;
    db.file_for_path(&path)
}

fn handle_diagnostic(
    db: &RootDatabase,
    encoding: PositionEncoding,
    params: Value,
) -> Result<Value, (ErrorCode, String)> {
    let params: DocumentDiagnosticParams =
        serde_json::from_value(params).map_err(|e| (ErrorCode::InvalidParams, e.to_string()))?;
    let uri = params.text_document.uri;
    let Some(file) = file_from_uri(db, &uri) else {
        let report = DocumentDiagnosticReport::from(RelatedFullDocumentDiagnosticReport {
            related_documents: None,
            full_document_diagnostic_report: FullDocumentDiagnosticReport {
                result_id: None,
                items: Vec::new(),
            },
        });
        return serde_json::to_value(report).map_err(|e| (ErrorCode::InternalError, e.to_string()));
    };

    let diags = lyze_ide::diagnostics(db, file, CheckOptions::default());
    let result_id = diagnostics_result_id(&diags);

    if params.previous_result_id.as_deref() == Some(result_id.as_str()) {
        let report = DocumentDiagnosticReport::from(RelatedUnchangedDocumentDiagnosticReport {
            related_documents: None,
            unchanged_document_diagnostic_report: UnchangedDocumentDiagnosticReport { result_id },
        });
        return serde_json::to_value(report).map_err(|e| (ErrorCode::InternalError, e.to_string()));
    }

    let text = file.text(db);
    let idx = line_index(db, file);
    let items = diags
        .iter()
        .map(|d| to_lsp_diagnostic(d, idx, encoding, text, &uri))
        .collect();
    let report = DocumentDiagnosticReport::from(RelatedFullDocumentDiagnosticReport {
        related_documents: None,
        full_document_diagnostic_report: FullDocumentDiagnosticReport {
            result_id: Some(result_id),
            items,
        },
    });
    serde_json::to_value(report).map_err(|e| (ErrorCode::InternalError, e.to_string()))
}

fn handle_hover(
    db: &RootDatabase,
    encoding: PositionEncoding,
    params: Value,
) -> Result<Value, (ErrorCode, String)> {
    let params: HoverParams =
        serde_json::from_value(params).map_err(|e| (ErrorCode::InvalidParams, e.to_string()))?;
    let td_pos = params.text_document_position_params;
    let Some(file) = file_from_uri(db, &td_pos.text_document.uri) else {
        return Ok(Value::Null);
    };
    let text = file.text(db);
    let idx = line_index(db, file);
    let offset = pos_to_byte_offset(idx, td_pos.position, encoding, text);
    let Some(res) = lyze_ide::hover(db, file, offset) else {
        return Ok(Value::Null);
    };
    let hover = Hover {
        contents: Contents::MarkupContent(MarkupContent {
            kind: MarkupKind::Markdown,
            value: res.contents,
        }),
        range: Some(crate::convert::text_span_to_range(
            idx, res.span, encoding, text,
        )),
    };
    serde_json::to_value(hover).map_err(|e| (ErrorCode::InternalError, e.to_string()))
}

fn handle_definition(
    db: &RootDatabase,
    encoding: PositionEncoding,
    params: Value,
) -> Result<Value, (ErrorCode, String)> {
    let params: DefinitionParams =
        serde_json::from_value(params).map_err(|e| (ErrorCode::InvalidParams, e.to_string()))?;
    let td_pos = params.text_document_position_params;
    let Some(file) = file_from_uri(db, &td_pos.text_document.uri) else {
        return Ok(Value::Null);
    };
    let text = file.text(db);
    let idx = line_index(db, file);
    let offset = pos_to_byte_offset(idx, td_pos.position, encoding, text);
    let Some(loc) = lyze_ide::goto_definition(db, file, offset) else {
        return Ok(Value::Null);
    };
    let Some(lsp_loc) = location_to_lsp(db, &loc, encoding) else {
        return Ok(Value::Null);
    };
    let resp = DefinitionResponse::from(Definition::from(lsp_loc));
    serde_json::to_value(resp).map_err(|e| (ErrorCode::InternalError, e.to_string()))
}

fn handle_references(
    db: &RootDatabase,
    encoding: PositionEncoding,
    params: Value,
) -> Result<Value, (ErrorCode, String)> {
    let params: ReferenceParams =
        serde_json::from_value(params).map_err(|e| (ErrorCode::InvalidParams, e.to_string()))?;
    let td_pos = params.text_document_position_params;
    let Some(file) = file_from_uri(db, &td_pos.text_document.uri) else {
        return Ok(Value::Array(Vec::new()));
    };
    let text = file.text(db);
    let idx = line_index(db, file);
    let offset = pos_to_byte_offset(idx, td_pos.position, encoding, text);
    let locs = lyze_ide::find_references(db, file, offset);
    let lsp_locs: Vec<_> = locs
        .iter()
        .filter_map(|loc| location_to_lsp(db, loc, encoding))
        .collect();
    serde_json::to_value(lsp_locs).map_err(|e| (ErrorCode::InternalError, e.to_string()))
}

fn handle_inlay_hint(
    db: &RootDatabase,
    encoding: PositionEncoding,
    params: Value,
) -> Result<Value, (ErrorCode, String)> {
    let params: InlayHintParams =
        serde_json::from_value(params).map_err(|e| (ErrorCode::InvalidParams, e.to_string()))?;
    let Some(file) = file_from_uri(db, &params.text_document.uri) else {
        return Ok(Value::Array(Vec::new()));
    };
    let text = file.text(db);
    let idx = line_index(db, file);
    let range = TextSpan::new(
        pos_to_byte_offset(idx, params.range.start, encoding, text),
        pos_to_byte_offset(idx, params.range.end, encoding, text),
    );
    let hints: Vec<_> = lyze_ide::inlay_hints(db, file, Some(range))
        .iter()
        .map(|h| to_lsp_inlay_hint(h, idx, encoding, text))
        .collect();
    serde_json::to_value(hints).map_err(|e| (ErrorCode::InternalError, e.to_string()))
}

fn handle_completion(
    db: &RootDatabase,
    encoding: PositionEncoding,
    params: Value,
) -> Result<Value, (ErrorCode, String)> {
    let params: CompletionParams =
        serde_json::from_value(params).map_err(|e| (ErrorCode::InvalidParams, e.to_string()))?;
    let td_pos = params.text_document_position_params;
    let Some(file) = file_from_uri(db, &td_pos.text_document.uri) else {
        return Ok(Value::Array(Vec::new()));
    };
    let text = file.text(db);
    let idx = line_index(db, file);
    let offset = pos_to_byte_offset(idx, td_pos.position, encoding, text);
    let items: Vec<_> = lyze_ide::completions(db, file, offset)
        .iter()
        .map(to_lsp_completion_item)
        .collect();
    let resp = CompletionResponse::from(items);
    serde_json::to_value(resp).map_err(|e| (ErrorCode::InternalError, e.to_string()))
}

fn handle_signature_help(
    db: &RootDatabase,
    encoding: PositionEncoding,
    params: Value,
) -> Result<Value, (ErrorCode, String)> {
    let params: SignatureHelpParams =
        serde_json::from_value(params).map_err(|e| (ErrorCode::InvalidParams, e.to_string()))?;
    let td_pos = params.text_document_position_params;
    let Some(file) = file_from_uri(db, &td_pos.text_document.uri) else {
        return Ok(Value::Null);
    };
    let text = file.text(db);
    let idx = line_index(db, file);
    let offset = pos_to_byte_offset(idx, td_pos.position, encoding, text);
    let Some(res) = lyze_ide::signature_help(db, file, offset) else {
        return Ok(Value::Null);
    };
    serde_json::to_value(to_lsp_signature_help(&res))
        .map_err(|e| (ErrorCode::InternalError, e.to_string()))
}

fn handle_document_symbol(
    db: &RootDatabase,
    encoding: PositionEncoding,
    params: Value,
) -> Result<Value, (ErrorCode, String)> {
    let params: DocumentSymbolParams =
        serde_json::from_value(params).map_err(|e| (ErrorCode::InvalidParams, e.to_string()))?;
    let Some(file) = file_from_uri(db, &params.text_document.uri) else {
        return Ok(Value::Array(Vec::new()));
    };
    let text = file.text(db);
    let idx = line_index(db, file);
    let symbols: Vec<_> = lyze_ide::document_symbols(db, file)
        .iter()
        .map(|s| to_lsp_document_symbol(s, idx, encoding, text))
        .collect();
    let resp = DocumentSymbolResponse::from(symbols);
    serde_json::to_value(resp).map_err(|e| (ErrorCode::InternalError, e.to_string()))
}

fn location_to_lsp(
    db: &RootDatabase,
    loc: &lyze_ide::Location,
    encoding: PositionEncoding,
) -> Option<gen_lsp_types::Location> {
    if let Some(target_file) = db.file_for_path(&loc.path) {
        let text = target_file.text(db);
        let idx = line_index(db, target_file);
        return to_lsp_location(loc, idx, encoding, text);
    }
    if let Ok(disk_text) = std::fs::read_to_string(&loc.path) {
        let idx = lyze_db::SourceLineIndex::new(&disk_text);
        return to_lsp_location(loc, &idx, encoding, &disk_text);
    }
    let uri = path_to_uri(&loc.path)?;
    Some(gen_lsp_types::Location {
        uri,
        range: gen_lsp_types::Range {
            start: gen_lsp_types::Position {
                line: 0,
                character: 0,
            },
            end: gen_lsp_types::Position {
                line: 0,
                character: 0,
            },
        },
    })
}
