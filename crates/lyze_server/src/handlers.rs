use gen_lsp_types::{
    CodeActionParams, CompletionParams, CompletionResponse, Contents, Definition, DefinitionParams,
    DefinitionResponse, DocumentDiagnosticParams, DocumentDiagnosticReport, DocumentSymbolParams,
    DocumentSymbolResponse, FullDocumentDiagnosticReport, Hover, HoverParams, InlayHintParams,
    MarkupContent, MarkupKind, PrepareRenameParams, ReferenceParams,
    RelatedFullDocumentDiagnosticReport, RelatedUnchangedDocumentDiagnosticReport, RenameParams,
    SignatureHelpParams, TextEdit as LspTextEdit, UnchangedDocumentDiagnosticReport, Uri,
    WorkspaceEdit,
};
use lsp_server::{ErrorCode, Request, Response};
use lyze_db::{PositionEncoding, RootDatabase, SourceFile, line_index};
use lyze_hir::TextSpan;
use lyze_ide::CheckOptions;
use serde_json::Value;

use crate::convert::{
    diagnostics_result_id, path_to_uri, pos_to_byte_offset, text_span_to_range, to_lsp_code_action,
    to_lsp_completion_item, to_lsp_diagnostic, to_lsp_document_symbol, to_lsp_inlay_hint,
    to_lsp_location, to_lsp_signature_help, uri_to_path,
};

pub(crate) fn dispatch_request(
    db: &RootDatabase,
    encoding: PositionEncoding,
    req: Request,
) -> Response {
    let id = req.id;
    let result = match req.method.as_str() {
        "textDocument/diagnostic" => handle_diagnostic(db, encoding, req.params),
        "textDocument/hover" => handle_hover(db, encoding, req.params),
        "textDocument/definition" => handle_definition(db, encoding, req.params),
        "textDocument/references" => handle_references(db, encoding, req.params),
        "textDocument/prepareRename" => handle_prepare_rename(db, encoding, req.params),
        "textDocument/rename" => handle_rename(db, encoding, req.params),
        "textDocument/inlayHint" => handle_inlay_hint(db, encoding, req.params),
        "textDocument/completion" => handle_completion(db, encoding, req.params),
        "textDocument/signatureHelp" => handle_signature_help(db, encoding, req.params),
        "textDocument/documentSymbol" => handle_document_symbol(db, encoding, req.params),
        "textDocument/codeAction" => handle_code_action(db, encoding, req.params),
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
        range: Some(text_span_to_range(idx, res.span, encoding, text)),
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

fn handle_prepare_rename(
    db: &RootDatabase,
    encoding: PositionEncoding,
    params: Value,
) -> Result<Value, (ErrorCode, String)> {
    let params: PrepareRenameParams =
        serde_json::from_value(params).map_err(|e| (ErrorCode::InvalidParams, e.to_string()))?;
    let td_pos = params.text_document_position_params;
    let Some(file) = file_from_uri(db, &td_pos.text_document.uri) else {
        return Ok(Value::Null);
    };
    let text = file.text(db);
    let idx = line_index(db, file);
    let offset = pos_to_byte_offset(idx, td_pos.position, encoding, text);
    let Some(res) = lyze_ide::prepare_rename(db, file, offset) else {
        return Ok(Value::Null);
    };
    Ok(serde_json::json!({
        "range": text_span_to_range(idx, res.range, encoding, text),
        "placeholder": res.placeholder,
    }))
}

fn handle_rename(
    db: &RootDatabase,
    encoding: PositionEncoding,
    params: Value,
) -> Result<Value, (ErrorCode, String)> {
    let params: RenameParams =
        serde_json::from_value(params).map_err(|e| (ErrorCode::InvalidParams, e.to_string()))?;
    let td_pos = params.text_document_position_params;
    let Some(file) = file_from_uri(db, &td_pos.text_document.uri) else {
        return Ok(Value::Null);
    };
    let text = file.text(db);
    let idx = line_index(db, file);
    let offset = pos_to_byte_offset(idx, td_pos.position, encoding, text);
    let Some(edit_map) = lyze_ide::rename(db, file, offset, &params.new_name) else {
        return Ok(Value::Null);
    };
    let mut changes: std::collections::HashMap<Uri, Vec<LspTextEdit>> =
        std::collections::HashMap::new();
    for (target_path, file_edits) in edit_map {
        let Some(uri) = path_to_uri(&target_path) else {
            continue;
        };
        let Some(target_file) = db.file_for_path(&target_path) else {
            continue;
        };
        let target_text = target_file.text(db);
        let target_idx = line_index(db, target_file);
        let lsp_edits = file_edits
            .iter()
            .map(|e| LspTextEdit {
                range: text_span_to_range(target_idx, e.span, encoding, target_text),
                new_text: e.new_text.clone(),
            })
            .collect();
        changes.insert(uri, lsp_edits);
    }
    let edit = WorkspaceEdit {
        changes: Some(changes),
        document_changes: None,
        change_annotations: None,
    };
    serde_json::to_value(edit).map_err(|e| (ErrorCode::InternalError, e.to_string()))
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

fn handle_code_action(
    db: &RootDatabase,
    encoding: PositionEncoding,
    params: Value,
) -> Result<Value, (ErrorCode, String)> {
    let params: CodeActionParams =
        serde_json::from_value(params).map_err(|e| (ErrorCode::InvalidParams, e.to_string()))?;
    let uri = params.text_document.uri;
    let Some(file) = file_from_uri(db, &uri) else {
        return Ok(Value::Array(Vec::new()));
    };
    let text = file.text(db);
    let idx = line_index(db, file);
    let range = TextSpan::new(
        pos_to_byte_offset(idx, params.range.start, encoding, text),
        pos_to_byte_offset(idx, params.range.end, encoding, text),
    );
    let actions: Vec<_> = lyze_ide::code_actions(db, file, range, CheckOptions::default())
        .iter()
        .map(|a| to_lsp_code_action(a, &uri, idx, encoding, text))
        .collect();
    serde_json::to_value(actions).map_err(|e| (ErrorCode::InternalError, e.to_string()))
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
