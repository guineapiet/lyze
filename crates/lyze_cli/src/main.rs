use std::collections::HashSet;
use std::fmt;
use std::io::{IsTerminal, Write};
use std::path::PathBuf;
use std::process::ExitCode;
use std::sync::Arc;

use clap::{Parser, Subcommand, ValueEnum};
use ignore::WalkBuilder;
use lyze_check::{CheckOptions, Diagnostic, Severity, check_file_with_options};
use lyze_db::{Durability, FileKind, PositionEncoding, RootDatabase, SourceFile, line_index};
use miette::{
    Diagnostic as MietteDiagnostic, GraphicalReportHandler, GraphicalTheme, LabeledSpan,
    NamedSource, Report, Severity as MietteSeverity, SourceCode,
};
use rayon::prelude::*;
use serde::Serialize;

const EXIT_CLEAN: u8 = 0;
const EXIT_DIAGNOSTICS: u8 = 1;
const EXIT_FATAL: u8 = 2;

#[derive(Debug, Parser)]
#[command(
    name = "lyze",
    version,
    about = "Fast JavaScript and HTML-embedded-JS analyzer and LSP"
)]
struct Cli {
    #[command(subcommand)]
    command: Command,
}

#[derive(Debug, Subcommand)]
enum Command {
    #[command(about = "Check JavaScript and HTML files for errors")]
    Check(CheckArgs),
    #[command(about = "Run the Language Server Protocol (LSP) server over stdio")]
    Lsp,
}

#[derive(Debug, Parser)]
struct CheckArgs {
    #[arg(default_value = ".", help = "Paths to files or directories to check")]
    paths: Vec<PathBuf>,

    #[arg(
        long,
        value_enum,
        default_value_t = OutputFormat::Human,
        help = "Output format for diagnostics"
    )]
    format: OutputFormat,

    #[arg(long, help = "Enable strict checking mode")]
    strict: bool,

    #[arg(short, long, help = "Suppress summary lines")]
    quiet: bool,

    #[arg(long, help = "Treat warnings as errors (exit code 1)")]
    deny_warnings: bool,

    #[arg(long, help = "Maximum number of diagnostics to emit")]
    max_diagnostics: Option<usize>,
}

#[derive(Copy, Clone, Debug, Eq, PartialEq, ValueEnum)]
enum OutputFormat {
    Human,
    Json,
}

#[derive(Debug)]
struct DiscoveredFile {
    path: PathBuf,
    kind: FileKind,
}

#[derive(Debug)]
struct FileCheckResult {
    file: SourceFile,
    path: PathBuf,
    text: Arc<str>,
    diagnostics: Vec<Diagnostic>,
}

#[derive(Debug, Serialize)]
struct JsonDiagnostic {
    path: String,
    code: &'static str,
    severity: &'static str,
    message: String,
    line: u32,
    col: u32,
    end_line: u32,
    end_col: u32,
    start: u32,
    end: u32,
    help: Option<String>,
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

fn main() -> ExitCode {
    let cli = Cli::parse();
    let code = match cli.command {
        Command::Check(args) => run_check(&args),
        Command::Lsp => match lyze_server::run_stdio() {
            Ok(()) => EXIT_CLEAN,
            Err(err) => {
                eprintln!("error: {err}");
                EXIT_FATAL
            }
        },
    };
    ExitCode::from(code)
}

fn run_check(args: &CheckArgs) -> u8 {
    let discovered = match discover_files(&args.paths) {
        Ok(files) => files,
        Err(msg) => {
            eprintln!("error: {msg}");
            return EXIT_FATAL;
        }
    };

    let mut db = RootDatabase::new();
    if let Some(root) = detect_workspace_root(&args.paths) {
        db.set_workspace_root(root);
    }
    let mut loaded: Vec<(PathBuf, SourceFile, Arc<str>)> = Vec::with_capacity(discovered.len());

    for entry in discovered {
        let text = match std::fs::read_to_string(&entry.path) {
            Ok(text) => Arc::<str>::from(text),
            Err(err) => {
                eprintln!("error: failed to read '{}': {err}", entry.path.display());
                return EXIT_FATAL;
            }
        };
        let file = db.set_file(
            entry.path.clone(),
            entry.kind,
            Arc::clone(&text),
            Durability::LOW,
        );
        loaded.push((entry.path, file, text));
    }

    let options = CheckOptions {
        strict: args.strict,
    };
    let snapshot = db.snapshot();
    let results: Vec<FileCheckResult> = loaded
        .into_par_iter()
        .map_with(snapshot.clone(), |worker_db, (path, file, text)| {
            let diagnostics = check_file_with_options(worker_db, file, options);
            FileCheckResult {
                file,
                path,
                text,
                diagnostics,
            }
        })
        .collect();

    let (mut error_count, mut warning_count) = (0usize, 0usize);
    for res in &results {
        for diag in &res.diagnostics {
            match diag.severity {
                Severity::Error => error_count += 1,
                Severity::Warning => warning_count += 1,
            }
        }
    }

    let render_result = match args.format {
        OutputFormat::Human => render_human(
            &results,
            args.max_diagnostics,
            args.quiet,
            error_count,
            warning_count,
        ),
        OutputFormat::Json => render_json(&snapshot, &results, args.max_diagnostics),
    };

    if let Err(err) = render_result {
        eprintln!("error: failed to write output: {err}");
        return EXIT_FATAL;
    }

    if error_count > 0 || (args.deny_warnings && warning_count > 0) {
        EXIT_DIAGNOSTICS
    } else {
        EXIT_CLEAN
    }
}

fn detect_workspace_root(paths: &[PathBuf]) -> Option<PathBuf> {
    let first = paths.first()?;
    let abs = std::fs::canonicalize(first).unwrap_or_else(|_| first.clone());
    let base = if abs.is_dir() {
        abs
    } else {
        abs.parent()?.to_path_buf()
    };
    for ancestor in base.ancestors() {
        if ancestor.join("jsconfig.json").is_file()
            || ancestor.join("package.json").is_file()
            || ancestor.join(".git").exists()
        {
            return Some(ancestor.to_path_buf());
        }
    }
    Some(base)
}

fn discover_files(paths: &[PathBuf]) -> Result<Vec<DiscoveredFile>, String> {
    let mut seen: HashSet<PathBuf> = HashSet::new();
    let mut files: Vec<DiscoveredFile> = Vec::new();

    for path in paths {
        let metadata = std::fs::metadata(path)
            .map_err(|err| format!("cannot access '{}': {err}", path.display()))?;

        if metadata.is_file() {
            let Some(kind) = FileKind::from_path(path) else {
                return Err(format!("unsupported file extension: '{}'", path.display()));
            };
            push_unique(path.clone(), kind, &mut seen, &mut files);
            continue;
        }

        if metadata.is_dir() {
            for entry in WalkBuilder::new(path)
                .filter_entry(|entry| entry.depth() == 0 || entry.file_name() != "node_modules")
                .build()
            {
                let entry = entry
                    .map_err(|err| format!("failed while walking '{}': {err}", path.display()))?;
                if !entry.file_type().is_some_and(|ft| ft.is_file()) {
                    continue;
                }
                let entry_path = entry.into_path();
                if let Some(kind) = FileKind::from_path(&entry_path)
                    && (kind.is_js_like() || kind.is_html())
                {
                    push_unique(entry_path, kind, &mut seen, &mut files);
                }
            }
            continue;
        }

        return Err(format!("unsupported path type: '{}'", path.display()));
    }

    files.sort_by(|a, b| a.path.cmp(&b.path));
    Ok(files)
}

fn push_unique(
    path: PathBuf,
    kind: FileKind,
    seen: &mut HashSet<PathBuf>,
    out: &mut Vec<DiscoveredFile>,
) {
    let key = std::fs::canonicalize(&path).unwrap_or_else(|_| path.clone());
    if seen.insert(key) {
        out.push(DiscoveredFile { path, kind });
    }
}

fn render_human(
    results: &[FileCheckResult],
    max_diagnostics: Option<usize>,
    quiet: bool,
    error_count: usize,
    warning_count: usize,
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

    Ok(())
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

fn render_json(
    db: &RootDatabase,
    results: &[FileCheckResult],
    max_diagnostics: Option<usize>,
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
            let start_pos = idx.line_col(diag.span.start, PositionEncoding::Utf8, &res.text);
            let end_pos = idx.line_col(diag.span.end, PositionEncoding::Utf8, &res.text);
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
    serde_json::to_writer_pretty(&mut handle, &items).map_err(std::io::Error::other)?;
    writeln!(handle)
}
