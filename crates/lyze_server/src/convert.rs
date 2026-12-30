use std::collections::HashMap;
use std::path::{Path, PathBuf};

use gen_lsp_types::{
    ActiveParameter, Code, CodeAction, CodeActionKind, CompletionItem, CompletionItemKind,
    Diagnostic, DiagnosticRelatedInformation, DiagnosticSeverity, DocumentSymbol, Documentation,
    InlayHint, InlayHintKind, Label, Location, MarkupContent, MarkupKind, Message,
    ParameterInformation, ParameterInformationLabel, Position, Range, SignatureHelp,
    SignatureInformation, SymbolKind, TextEdit, Uri, WorkspaceEdit,
};
use lyze_db::{LineCol, PositionEncoding, SourceLineIndex};
use lyze_hir::TextSpan;
use lyze_ide::{
    CodeAction as IdeCodeAction, CodeActionKind as IdeCodeActionKind,
    CompletionItem as IdeCompletionItem, CompletionKind as IdeCompletionKind,
    Diagnostic as IdeDiagnostic, DocumentSymbol as IdeDocumentSymbol, InlayHint as IdeInlayHint,
    InlayHintKind as IdeInlayHintKind, Location as IdeLocation, Severity,
    SignatureHelpResult as IdeSignatureHelp, SymbolKind as IdeSymbolKind,
};
use url::Url;

pub(crate) fn uri_to_path(uri: &Uri) -> Option<PathBuf> {
    let url = Url::parse(&uri.0).ok()?;
    url.to_file_path().ok()
}

pub(crate) fn path_to_uri(path: &Path) -> Option<Uri> {
    let abs = if path.is_absolute() {
        path.to_path_buf()
    } else {
        std::env::current_dir().ok()?.join(path)
    };
    Url::from_file_path(abs).ok().map(|u| Uri(u.to_string()))
}

pub(crate) fn byte_offset_to_pos(
    idx: &SourceLineIndex,
    offset: u32,
    encoding: PositionEncoding,
    text: &str,
) -> Position {
    let lc = idx.line_col(offset, encoding, text);
    Position {
        line: lc.line,
        character: lc.col,
    }
}

pub(crate) fn pos_to_byte_offset(
    idx: &SourceLineIndex,
    pos: Position,
    encoding: PositionEncoding,
    text: &str,
) -> u32 {
    idx.offset(
        LineCol {
            line: pos.line,
            col: pos.character,
        },
        encoding,
        text,
    )
}

pub(crate) fn text_span_to_range(
    idx: &SourceLineIndex,
    span: TextSpan,
    encoding: PositionEncoding,
    text: &str,
) -> Range {
    Range {
        start: byte_offset_to_pos(idx, span.start, encoding, text),
        end: byte_offset_to_pos(idx, span.end, encoding, text),
    }
}

pub(crate) fn to_lsp_diagnostic(
    diag: &IdeDiagnostic,
    idx: &SourceLineIndex,
    encoding: PositionEncoding,
    text: &str,
    uri: &Uri,
) -> Diagnostic {
    let severity = match diag.severity {
        Severity::Error => DiagnosticSeverity::Error,
        Severity::Warning => DiagnosticSeverity::Warning,
    };

    let related_information = if diag.labels.is_empty() {
        None
    } else {
        let items: Vec<DiagnosticRelatedInformation> = diag
            .labels
            .iter()
            .filter_map(|label| {
                let message = label.message.as_ref()?.clone();
                Some(DiagnosticRelatedInformation {
                    location: Location {
                        uri: uri.clone(),
                        range: text_span_to_range(idx, label.span, encoding, text),
                    },
                    message,
                })
            })
            .collect();
        (!items.is_empty()).then_some(items)
    };

    Diagnostic {
        range: text_span_to_range(idx, diag.span, encoding, text),
        severity: Some(severity),
        code: Some(Code::String(diag.code.to_string())),
        code_description: None,
        source: Some("lyze".to_string()),
        message: Message::String(diag.message.clone()),
        tags: None,
        related_information,
        data: None,
    }
}

pub(crate) fn diagnostics_result_id(diagnostics: &[IdeDiagnostic]) -> String {
    let mut hash: u64 = 0xcbf29ce484222325;
    for diag in diagnostics {
        fnv1a(&mut hash, diag.code.as_bytes());
        fnv1a(
            &mut hash,
            &[match diag.severity {
                Severity::Error => 1,
                Severity::Warning => 2,
            }],
        );
        fnv1a(&mut hash, diag.message.as_bytes());
        fnv1a(&mut hash, &diag.span.start.to_le_bytes());
        fnv1a(&mut hash, &diag.span.end.to_le_bytes());
        for label in &diag.labels {
            fnv1a(&mut hash, &label.span.start.to_le_bytes());
            fnv1a(&mut hash, &label.span.end.to_le_bytes());
            match &label.message {
                Some(msg) => {
                    fnv1a(&mut hash, &[1]);
                    fnv1a(&mut hash, msg.as_bytes());
                }
                None => fnv1a(&mut hash, &[0]),
            }
        }
    }
    format!("{hash:016x}")
}

fn fnv1a(hash: &mut u64, bytes: &[u8]) {
    for &b in bytes {
        *hash ^= u64::from(b);
        *hash = hash.wrapping_mul(0x100000001b3);
    }
}

pub(crate) fn to_lsp_location(
    loc: &IdeLocation,
    idx: &SourceLineIndex,
    encoding: PositionEncoding,
    text: &str,
) -> Option<Location> {
    let uri = path_to_uri(&loc.path)?;
    Some(Location {
        uri,
        range: text_span_to_range(idx, loc.span, encoding, text),
    })
}

pub(crate) fn to_lsp_inlay_hint(
    hint: &IdeInlayHint,
    idx: &SourceLineIndex,
    encoding: PositionEncoding,
    text: &str,
) -> InlayHint {
    let kind = match hint.kind {
        IdeInlayHintKind::Type => InlayHintKind::Type,
    };
    InlayHint {
        position: byte_offset_to_pos(idx, hint.offset, encoding, text),
        label: Label::String(hint.label.clone()),
        kind: Some(kind),
        text_edits: None,
        tooltip: None,
        padding_left: None,
        padding_right: None,
        data: None,
    }
}

pub(crate) fn to_lsp_completion_item(item: &IdeCompletionItem) -> CompletionItem {
    let kind = match item.kind {
        IdeCompletionKind::Property => CompletionItemKind::Property,
        IdeCompletionKind::Method => CompletionItemKind::Method,
        IdeCompletionKind::Function => CompletionItemKind::Function,
        IdeCompletionKind::Variable => CompletionItemKind::Variable,
        IdeCompletionKind::Class => CompletionItemKind::Class,
        IdeCompletionKind::File => CompletionItemKind::File,
    };
    CompletionItem {
        label: item.label.clone(),
        kind: Some(kind),
        detail: item.detail.clone(),
        documentation: item.documentation.as_ref().map(|doc| {
            Documentation::MarkupContent(MarkupContent {
                kind: MarkupKind::Markdown,
                value: doc.clone(),
            })
        }),
        ..Default::default()
    }
}

pub(crate) fn to_lsp_document_symbol(
    sym: &IdeDocumentSymbol,
    idx: &SourceLineIndex,
    encoding: PositionEncoding,
    text: &str,
) -> DocumentSymbol {
    let kind = match sym.kind {
        IdeSymbolKind::Function => SymbolKind::Function,
        IdeSymbolKind::Class => SymbolKind::Class,
        IdeSymbolKind::Variable => SymbolKind::Variable,
    };
    let range = text_span_to_range(idx, sym.span, encoding, text);
    #[allow(deprecated)]
    DocumentSymbol {
        name: sym.name.clone(),
        detail: None,
        kind,
        tags: None,
        deprecated: None,
        range,
        selection_range: range,
        children: None,
    }
}

pub(crate) fn to_lsp_signature_help(sig_help: &IdeSignatureHelp) -> SignatureHelp {
    let signatures = sig_help
        .signatures
        .iter()
        .map(|s| SignatureInformation {
            label: s.label.clone(),
            documentation: s.documentation.as_ref().map(|d| {
                Documentation::MarkupContent(MarkupContent {
                    kind: MarkupKind::Markdown,
                    value: d.clone(),
                })
            }),
            parameters: Some(
                s.params
                    .iter()
                    .map(|p| ParameterInformation {
                        label: ParameterInformationLabel::String(p.label.clone()),
                        documentation: None,
                    })
                    .collect(),
            ),
            active_parameter: None,
        })
        .collect();

    SignatureHelp {
        signatures,
        active_signature: Some(sig_help.active_signature),
        active_parameter: Some(ActiveParameter::Int(sig_help.active_parameter)),
    }
}

pub(crate) fn to_lsp_code_action(
    action: &IdeCodeAction,
    uri: &Uri,
    idx: &SourceLineIndex,
    encoding: PositionEncoding,
    text: &str,
) -> CodeAction {
    let kind = match action.kind {
        IdeCodeActionKind::QuickFix => CodeActionKind::QuickFix,
        IdeCodeActionKind::Refactor => CodeActionKind::Refactor,
    };
    let text_edits: Vec<TextEdit> = action
        .edits
        .iter()
        .map(|e| TextEdit {
            range: text_span_to_range(idx, e.span, encoding, text),
            new_text: e.new_text.clone(),
        })
        .collect();
    let mut changes = HashMap::new();
    changes.insert(uri.clone(), text_edits);
    CodeAction {
        title: action.title.clone(),
        kind: Some(kind),
        diagnostics: None,
        is_preferred: Some(action.is_preferred),
        disabled: None,
        edit: Some(WorkspaceEdit {
            changes: Some(changes),
            document_changes: None,
            change_annotations: None,
        }),
        command: None,
        data: None,
        tags: None,
    }
}
