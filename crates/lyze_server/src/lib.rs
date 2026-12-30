mod convert;
mod handlers;
mod vfs_sync;

use std::collections::HashSet;
use std::panic::AssertUnwindSafe;
use std::path::PathBuf;
use std::sync::{Arc, Mutex};
use std::thread;

use crossbeam_channel::{Receiver, Sender, select, unbounded};
use gen_lsp_types::{
    CodeActionKind, CodeActionOptions, CodeActionProvider, CompletionOptions, DiagnosticOptions,
    DiagnosticProvider, InitializeParams, PositionEncodingKind, Save, SaveOptions,
    ServerCapabilities, SignatureHelpOptions, TextDocumentSync, TextDocumentSyncKind,
    TextDocumentSyncOptions, WorkDoneProgressOptions,
};
use lsp_server::{Connection, ErrorCode, Message, Request, RequestId, Response};
use lyze_db::{PositionEncoding, RootDatabase};

pub(crate) struct WorkItem {
    req: Request,
    db: RootDatabase,
    encoding: PositionEncoding,
    cancelled: Arc<Mutex<HashSet<RequestId>>>,
}

pub(crate) struct WorkerResult {
    response: Response,
}

pub(crate) struct ServerState {
    pub(crate) db: RootDatabase,
    pub(crate) encoding: PositionEncoding,
    pub(crate) pull_diagnostics: bool,
    pub(crate) open_files: HashSet<PathBuf>,
    pub(crate) cancelled: Arc<Mutex<HashSet<RequestId>>>,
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
    vfs_sync::load_initial_workspace(&mut db, &init_params);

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
        code_action_provider: Some(CodeActionProvider::CodeActionOptions(CodeActionOptions {
            code_action_kinds: Some(vec![CodeActionKind::QuickFix, CodeActionKind::Refactor]),
            work_done_progress_options: WorkDoneProgressOptions::default(),
            resolve_provider: Some(false),
            documentation: None,
        })),
        diagnostic_provider: Some(DiagnosticProvider::DiagnosticOptions(DiagnosticOptions {
            identifier: Some("lyze".to_string()),
            inter_file_dependencies: true,
            workspace_diagnostics: false,
            work_done_progress_options: WorkDoneProgressOptions::default(),
        })),
        ..Default::default()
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
                        vfs_sync::handle_notification(connection, state, notif);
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
            | "textDocument/codeAction"
    )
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
            handlers::dispatch_request(&item.db, item.encoding, item.req)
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
