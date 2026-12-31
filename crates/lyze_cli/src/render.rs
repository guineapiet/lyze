use std::fmt;
use std::io::{IsTerminal, Write};
use std::sync::Arc;

use lyze_check::{CheckOptions, Diagnostic, EpistemicStats, Severity, infer_file_units};
use lyze_db::{PositionEncoding, RootDatabase, line_index};
use miette::{
    Diagnostic as MietteDiagnostic, GraphicalReportHandler, GraphicalTheme, LabeledSpan,
    NamedSource, Report, Severity as MietteSeverity, SourceCode,
};
use serde::Serialize;

use crate::{FileCheckResult, explain};

#[derive(Debug, Serialize)]
struct JsonDiagnostic {
    path: String,
    code: &'static str,
    severity: &'static str,
    message: String,
    line: u32,
    col: u32,
    column: u32,
    end_line: u32,
    end_col: u32,
    start: u32,
    end: u32,
    help: Option<String>,
}

#[derive(Debug, Serialize)]
struct JsonCheckWithStats {
    diagnostics: Vec<JsonDiagnostic>,
    epistemic_stats: EpistemicStats,
}

#[derive(Debug, Serialize)]
struct JsonTypeDumpFile {
    file: String,
    bindings: Vec<JsonBindingType>,
    exprs: Vec<JsonExprType>,
    diagnostics: Vec<JsonDiagnostic>,
}

#[derive(Debug, Serialize)]
struct JsonBindingType {
    name: String,
    span: [u32; 2],
    init_ty: String,
    life_ty: String,
}

#[derive(Debug, Serialize)]
struct JsonExprType {
    line: u32,
    col: u32,
    span: [u32; 2],
    ty: String,
}

#[derive(Debug)]
struct RenderableDiagnostic {
    message: String,
    code: &'static str,
    severity: MietteSeverity,
    help: Option<String>,
    source: NamedSource<Arc<str>>,
    labels: Vec<LabeledSpan>,
}

impl fmt::Display for RenderableDiagnostic {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.message)
    }
}

impl std::error::Error for RenderableDiagnostic {}

impl MietteDiagnostic for RenderableDiagnostic {
    fn code<'a>(&'a self) -> Option<Box<dyn fmt::Display + 'a>> {
        Some(Box::new(self.code))
    }

    fn severity(&self) -> Option<MietteSeverity> {
        Some(self.severity)
    }

    fn help<'a>(&'a self) -> Option<Box<dyn fmt::Display + 'a>> {
        self.help
            .as_deref()
            .map(|h| Box::new(h) as Box<dyn fmt::Display + 'a>)
    }

    fn source_code(&self) -> Option<&dyn SourceCode> {
        Some(&self.source)
    }

    fn labels(&self) -> Option<Box<dyn Iterator<Item = LabeledSpan> + '_>> {
        if self.labels.is_empty() {
            None
        } else {
            Some(Box::new(self.labels.iter().cloned()))
        }
    }
}

pub(crate) fn render_human(
    results: &[FileCheckResult],
    max_diagnostics: Option<usize>,
    quiet: bool,
    error_count: usize,
    warning_count: usize,
    stats: Option<&EpistemicStats>,
    proof_stats: Option<&EpistemicStats>,
) -> std::io::Result<()> {
    let stdout = std::io::stdout();
    let handler = if stdout.is_terminal() {
        GraphicalReportHandler::new()
    } else {
        GraphicalReportHandler::new_themed(GraphicalTheme::unicode_nocolor())
    };
    let mut handle = stdout.lock();

    let limit = max_diagnostics.unwrap_or(usize::MAX);
    let mut shown = 0usize;
    let total = error_count + warning_count;

    'outer: for res in results {
        let display_path = res.path.display().to_string();
        for diag in &res.diagnostics {
            if shown >= limit {
                break 'outer;
            }
            if diag_has_long_line(&res.text, diag, 4096) {
                let (line, col) = line_col_1based(&res.text, diag.span.start);
                let sev = match diag.severity {
                    Severity::Error => "error",
                    Severity::Warning => "warning",
                };
                writeln!(
                    handle,
                    "{display_path}:{line}:{col}: {sev}[{}]: {}",
                    diag.code, diag.message
                )?;
                shown += 1;
                continue;
            }
            let report = build_miette_report(&display_path, &res.text, diag);
            let mut rendered = String::new();
            if handler
                .render_report(&mut rendered, report.as_ref())
                .is_ok()
            {
                write!(handle, "{rendered}")?;
            } else {
                writeln!(handle, "{display_path}: [{}] {}", diag.code, diag.message)?;
            }
            shown += 1;
        }
    }

    if !quiet {
        let file_count = results.len();
        if total == 0 {
            writeln!(handle, "Checked {file_count} file(s): no errors.")?;
        } else if shown < total {
            writeln!(
                handle,
                "Found {error_count} error(s) and {warning_count} warning(s) in {file_count} file(s) (showing {shown} of {total})."
            )?;
        } else {
            writeln!(
                handle,
                "Found {error_count} error(s) and {warning_count} warning(s) in {file_count} file(s)."
            )?;
        }
    }
    if let Some(proof) = proof_stats
        && !quiet
    {
        writeln!(
            handle,
            "Verified {} proof certificate(s) ({} obligation(s), {} violation(s)).",
            proof.proof_units, proof.proof_obligations, proof.proof_violations
        )?;
    }
    if let Some(epistemic) = stats {
        writeln!(handle, "{}", explain::format_epistemic_line(epistemic))?;
    }

    Ok(())
}

fn diag_has_long_line(text: &str, diag: &Diagnostic, max_len: usize) -> bool {
    if source_line_exceeds(text, diag.span.start, max_len)
        || source_line_exceeds(text, diag.span.end, max_len)
    {
        return true;
    }
    diag.labels.iter().any(|l| {
        source_line_exceeds(text, l.span.start, max_len)
            || source_line_exceeds(text, l.span.end, max_len)
    })
}

fn source_line_exceeds(text: &str, offset: u32, max_len: usize) -> bool {
    let bytes = text.as_bytes();
    let pos = (offset as usize).min(bytes.len());
    let start = bytes[..pos]
        .iter()
        .rposition(|&b| b == b'\n')
        .map_or(0, |i| i + 1);
    let end = bytes[pos..]
        .iter()
        .position(|&b| b == b'\n')
        .map_or(bytes.len(), |i| pos + i);
    end.saturating_sub(start) > max_len
}

fn line_col_1based(text: &str, offset: u32) -> (usize, usize) {
    let bytes = text.as_bytes();
    let pos = (offset as usize).min(bytes.len());
    let mut line = 1usize;
    let mut line_start = 0usize;
    for (i, &b) in bytes[..pos].iter().enumerate() {
        if b == b'\n' {
            line += 1;
            line_start = i + 1;
        }
    }
    let col = pos - line_start + 1;
    (line, col)
}

fn build_miette_report(display_path: &str, text: &Arc<str>, diag: &Diagnostic) -> Report {
    let text_len = text.len();
    let has_primary = diag.labels.iter().any(|label| label.span == diag.span);
    let mut labels = Vec::with_capacity(diag.labels.len() + usize::from(!has_primary));
    if !has_primary {
        labels.push(to_labeled_span(
            diag.span.start,
            diag.span.end,
            text_len,
            None,
        ));
    }
    for label in &diag.labels {
        labels.push(to_labeled_span(
            label.span.start,
            label.span.end,
            text_len,
            label.message.clone(),
        ));
    }

    let severity = match diag.severity {
        Severity::Error => MietteSeverity::Error,
        Severity::Warning => MietteSeverity::Warning,
    };

    Report::new(RenderableDiagnostic {
        message: diag.message.clone(),
        code: diag.code,
        severity,
        help: diag.help.clone(),
        source: NamedSource::new(display_path, Arc::clone(text)),
        labels,
    })
}

fn to_labeled_span(start: u32, end: u32, text_len: usize, message: Option<String>) -> LabeledSpan {
    let s = (start as usize).min(text_len);
    let e = (end as usize).min(text_len).max(s);
    LabeledSpan::new_with_span(message.filter(|m| !m.is_empty()), (s, e - s))
}

pub(crate) fn render_json(
    db: &RootDatabase,
    results: &[FileCheckResult],
    max_diagnostics: Option<usize>,
    stats: Option<&EpistemicStats>,
) -> std::io::Result<()> {
    let limit = max_diagnostics.unwrap_or(usize::MAX);
    let mut items = Vec::new();

    'outer: for res in results {
        if res.diagnostics.is_empty() {
            continue;
        }
        let idx = line_index(db, res.file);
        let display_path = res.path.display().to_string();

        for diag in &res.diagnostics {
            if items.len() >= limit {
                break 'outer;
            }
            let start_pos = idx.line_col(diag.span.start, PositionEncoding::Utf16, &res.text);
            let end_pos = idx.line_col(diag.span.end, PositionEncoding::Utf16, &res.text);
            let severity = match diag.severity {
                Severity::Error => "error",
                Severity::Warning => "warning",
            };
            items.push(JsonDiagnostic {
                path: display_path.clone(),
                code: diag.code,
                severity,
                message: diag.message.clone(),
                line: start_pos.line + 1,
                col: start_pos.col + 1,
                column: start_pos.col + 1,
                end_line: end_pos.line + 1,
                end_col: end_pos.col + 1,
                start: diag.span.start,
                end: diag.span.end,
                help: diag.help.clone(),
            });
        }
    }

    let stdout = std::io::stdout();
    let mut handle = stdout.lock();
    if let Some(epistemic_stats) = stats {
        let payload = JsonCheckWithStats {
            diagnostics: items,
            epistemic_stats: epistemic_stats.clone(),
        };
        serde_json::to_writer_pretty(&mut handle, &payload).map_err(json_write_err)?;
    } else {
        serde_json::to_writer_pretty(&mut handle, &items).map_err(json_write_err)?;
    }
    writeln!(handle)
}

pub(crate) fn json_write_err(err: serde_json::Error) -> std::io::Error {
    if err.io_error_kind() == Some(std::io::ErrorKind::BrokenPipe) {
        std::io::Error::from(std::io::ErrorKind::BrokenPipe)
    } else {
        std::io::Error::other(err)
    }
}

pub(crate) fn render_json_types(
    db: &RootDatabase,
    results: &[FileCheckResult],
    options: CheckOptions,
    max_diagnostics: Option<usize>,
) -> std::io::Result<()> {
    let limit = max_diagnostics.unwrap_or(usize::MAX);
    let mut dump = Vec::with_capacity(results.len());

    for res in results {
        let idx = line_index(db, res.file);
        let display_path = res.path.display().to_string();
        let units = infer_file_units(db, res.file, options);
        let mut bindings = Vec::new();
        let mut exprs = Vec::new();

        for unit in &units {
            let store = &unit.inference.store;
            for (i, binding) in unit.hir.bindings.iter().enumerate() {
                let span = unit
                    .source_map
                    .binding_spans
                    .get(i)
                    .copied()
                    .unwrap_or_else(|| lyze_hir::TextSpan::new(0, 0))
                    .offset_by(unit.base_offset);
                let init_ty = unit
                    .inference
                    .binding_init_types
                    .get(i)
                    .map_or_else(|| "unknown".to_string(), |&t| store.display(t));
                let life_ty = unit
                    .inference
                    .binding_types
                    .get(i)
                    .map_or_else(|| "unknown".to_string(), |&t| store.display(t));
                bindings.push(JsonBindingType {
                    name: binding.name.to_string(),
                    span: [span.start, span.end],
                    init_ty,
                    life_ty,
                });
            }
            for (i, &ty_id) in unit.inference.expr_types.iter().enumerate() {
                let Some(raw_span) = unit.source_map.expr_spans.get(i).copied() else {
                    continue;
                };
                let span = raw_span.offset_by(unit.base_offset);
                let pos = idx.line_col(span.start, PositionEncoding::Utf16, &res.text);
                exprs.push(JsonExprType {
                    line: pos.line + 1,
                    col: pos.col + 1,
                    span: [span.start, span.end],
                    ty: store.display(ty_id),
                });
            }
        }

        let mut diagnostics = Vec::new();
        for diag in res.diagnostics.iter().take(limit) {
            let start_pos = idx.line_col(diag.span.start, PositionEncoding::Utf16, &res.text);
            let end_pos = idx.line_col(diag.span.end, PositionEncoding::Utf16, &res.text);
            let severity = match diag.severity {
                Severity::Error => "error",
                Severity::Warning => "warning",
            };
            diagnostics.push(JsonDiagnostic {
                path: display_path.clone(),
                code: diag.code,
                severity,
                message: diag.message.clone(),
                line: start_pos.line + 1,
                col: start_pos.col + 1,
                column: start_pos.col + 1,
                end_line: end_pos.line + 1,
                end_col: end_pos.col + 1,
                start: diag.span.start,
                end: diag.span.end,
                help: diag.help.clone(),
            });
        }

        dump.push(JsonTypeDumpFile {
            file: display_path,
            bindings,
            exprs,
            diagnostics,
        });
    }

    let stdout = std::io::stdout();
    let mut handle = stdout.lock();
    serde_json::to_writer_pretty(&mut handle, &dump).map_err(json_write_err)?;
    writeln!(handle)
}
