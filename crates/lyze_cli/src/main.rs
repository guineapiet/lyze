mod deps;
mod explain;

use std::collections::{BTreeMap, HashSet};
use std::fmt;
use std::io::{IsTerminal, Write};
use std::path::{Component, Path, PathBuf};
use std::process::ExitCode;
use std::sync::Arc;
use std::sync::mpsc;
use std::time::Duration;

use clap::{Parser, Subcommand, ValueEnum};
use ignore::WalkBuilder;
use lyze_check::{
    CheckOptions, Diagnostic, EpistemicStats, Severity, check_file_with_options,
    check_file_with_options_and_stats, infer_file_units,
};
use lyze_db::{
    Durability, FileKind, PositionEncoding, RootDatabase, SourceFile, canonicalize_or_normalize,
    line_index,
};
use miette::{
    Diagnostic as MietteDiagnostic, GraphicalReportHandler, GraphicalTheme, LabeledSpan,
    NamedSource, Report, Severity as MietteSeverity, SourceCode,
};
use notify::RecursiveMode;
use notify_debouncer_mini::DebouncedEventBatch;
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
    #[command(about = "Explain inferred types, flow timeline, and epistemic stats")]
    Explain(explain::ExplainArgs),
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

    #[arg(long, help = "Watch files and re-check incrementally on changes")]
    watch: bool,

    #[arg(long, help = "Verify internal compiler invariants after checking")]
    verify_invariants: bool,

    #[arg(
        long,
        help = "Include inferred binding and expression types in JSON output"
    )]
    dump_types: bool,

    #[arg(long, help = "Print epistemic type-coverage statistics")]
    stats: bool,
}

#[derive(Copy, Clone, Debug, Eq, PartialEq, ValueEnum)]
enum OutputFormat {
    Human,
    Json,
    Sarif,
}

#[derive(Debug)]
struct DiscoveredFile {
    path: PathBuf,
    kind: FileKind,
    from_dir: bool,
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

#[derive(Debug, Serialize)]
struct SarifLog {
    #[serde(rename = "$schema")]
    schema: &'static str,
    version: &'static str,
    runs: Vec<SarifRun>,
}

#[derive(Debug, Serialize)]
struct SarifRun {
    tool: SarifTool,
    results: Vec<SarifResult>,
}

#[derive(Debug, Serialize)]
struct SarifTool {
    driver: SarifDriver,
}

#[derive(Debug, Serialize)]
struct SarifDriver {
    name: &'static str,
    version: &'static str,
}

#[derive(Debug, Serialize)]
struct SarifResult {
    #[serde(rename = "ruleId")]
    rule_id: &'static str,
    level: &'static str,
    message: SarifMessage,
    locations: Vec<SarifLocation>,
}

#[derive(Debug, Serialize)]
struct SarifMessage {
    text: String,
}

#[derive(Debug, Serialize)]
struct SarifLocation {
    #[serde(rename = "physicalLocation")]
    physical_location: SarifPhysicalLocation,
}

#[derive(Debug, Serialize)]
struct SarifPhysicalLocation {
    #[serde(rename = "artifactLocation")]
    artifact_location: SarifArtifactLocation,
    region: SarifRegion,
}

#[derive(Debug, Serialize)]
struct SarifArtifactLocation {
    uri: String,
}

#[derive(Debug, Serialize)]
struct SarifRegion {
    #[serde(rename = "startLine")]
    start_line: u32,
    #[serde(rename = "startColumn")]
    start_column: u32,
    #[serde(rename = "endLine")]
    end_line: u32,
    #[serde(rename = "endColumn")]
    end_column: u32,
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
        Command::Explain(args) => explain::run_explain(&args),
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
    let mut loaded: BTreeMap<PathBuf, (SourceFile, Arc<str>)> = BTreeMap::new();

    for entry in discovered {
        let text = match std::fs::read_to_string(&entry.path) {
            Ok(text) => Arc::<str>::from(text),
            Err(err) if entry.from_dir && err.kind() == std::io::ErrorKind::InvalidData => {
                eprintln!(
                    "warning: skipping non-UTF-8 file '{}': {err}",
                    entry.path.display()
                );
                continue;
            }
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
        loaded.insert(canonicalize_or_normalize(&entry.path), (file, text));
    }

    let target_files: Vec<SourceFile> = loaded.values().map(|(f, _)| *f).collect();
    deps::load_reachable_dependencies(&mut db, &target_files);

    let (error_count, warning_count) = match check_and_render(&db, &loaded, args) {
        Ok(counts) => counts,
        Err(err) => {
            eprintln!("error: failed to write output: {err}");
            return EXIT_FATAL;
        }
    };

    if args.watch {
        return run_watch(args, &mut db, &mut loaded);
    }

    if error_count > 0 || (args.deny_warnings && warning_count > 0) {
        EXIT_DIAGNOSTICS
    } else {
        EXIT_CLEAN
    }
}

fn check_and_render(
    db: &RootDatabase,
    loaded: &BTreeMap<PathBuf, (SourceFile, Arc<str>)>,
    args: &CheckArgs,
) -> std::io::Result<(usize, usize)> {
    let options = CheckOptions {
        strict: args.strict,
        verify_invariants: args.verify_invariants,
    };
    let entries: Vec<(PathBuf, SourceFile, Arc<str>)> = loaded
        .iter()
        .map(|(path, (file, text))| (path.clone(), *file, Arc::clone(text)))
        .collect();
    let snapshot = db.snapshot();
    let collect_stats = args.stats;
    let results_with_stats: Vec<(FileCheckResult, EpistemicStats)> = entries
        .into_par_iter()
        .map_with(snapshot.clone(), |worker_db, (path, file, text)| {
            let (diagnostics, stats) = if collect_stats {
                check_file_with_options_and_stats(worker_db, file, options)
            } else {
                (
                    check_file_with_options(worker_db, file, options),
                    EpistemicStats::default(),
                )
            };
            (
                FileCheckResult {
                    file,
                    path,
                    text,
                    diagnostics,
                },
                stats,
            )
        })
        .collect();

    let mut total_stats = EpistemicStats::default();
    let mut results = Vec::with_capacity(results_with_stats.len());
    for (res, stats) in results_with_stats {
        if collect_stats {
            total_stats.merge(&stats);
        }
        results.push(res);
    }

    let (mut error_count, mut warning_count) = (0usize, 0usize);
    for res in &results {
        for diag in &res.diagnostics {
            match diag.severity {
                Severity::Error => error_count += 1,
                Severity::Warning => warning_count += 1,
            }
        }
    }

    match args.format {
        OutputFormat::Human => render_human(
            &results,
            args.max_diagnostics,
            args.quiet,
            error_count,
            warning_count,
            collect_stats.then_some(&total_stats),
        )?,
        OutputFormat::Json if args.dump_types => {
            render_json_types(&snapshot, &results, options, args.max_diagnostics)?
        }
        OutputFormat::Json => render_json(
            &snapshot,
            &results,
            args.max_diagnostics,
            collect_stats.then_some(&total_stats),
        )?,
        OutputFormat::Sarif => render_sarif(&snapshot, &results, args.max_diagnostics)?,
    }

    Ok((error_count, warning_count))
}

fn is_watch_candidate(path: &Path) -> Option<FileKind> {
    if path.components().any(|component| {
        matches!(
            component,
            Component::Normal(name) if name == "node_modules" || name == ".git"
        )
    }) {
        return None;
    }
    let kind = FileKind::from_path(path)?;
    if kind.is_js_like() || kind.is_html() {
        Some(kind)
    } else {
        None
    }
}

fn apply_watch_updates(db: &mut RootDatabase, changed_paths: &[PathBuf]) -> bool {
    let mut seen: HashSet<PathBuf> = HashSet::new();
    let mut updated = false;

    for raw_path in changed_paths {
        let Some(kind) = is_watch_candidate(raw_path) else {
            continue;
        };
        let path = canonicalize_or_normalize(raw_path);
        if !seen.insert(path.clone()) {
            continue;
        }
        match std::fs::read_to_string(&path) {
            Ok(text) => {
                db.set_file(path, kind, Arc::<str>::from(text), Durability::LOW);
                updated = true;
            }
            Err(err) if err.kind() == std::io::ErrorKind::NotFound => {
                if db.file_for_path(&path).is_some() {
                    db.set_file(path, kind, Arc::<str>::from(""), Durability::LOW);
                    updated = true;
                }
            }
            Err(_) => {}
        }
    }

    updated
}

fn sync_loaded_from_paths(
    db: &RootDatabase,
    loaded: &mut BTreeMap<PathBuf, (SourceFile, Arc<str>)>,
    changed_paths: &[PathBuf],
) {
    for raw_path in changed_paths {
        if is_watch_candidate(raw_path).is_none() {
            continue;
        }
        let path = canonicalize_or_normalize(raw_path);
        if !path.is_file() {
            loaded.remove(&path);
            continue;
        }
        if let Some(file) = db.file_for_path(&path) {
            let text = file.text(db).clone();
            loaded.insert(path, (file, text));
        }
    }
}

fn run_watch(
    args: &CheckArgs,
    db: &mut RootDatabase,
    loaded: &mut BTreeMap<PathBuf, (SourceFile, Arc<str>)>,
) -> u8 {
    let (tx, rx) = mpsc::channel();
    let mut debouncer = match notify_debouncer_mini::new_debouncer(Duration::from_millis(150), tx) {
        Ok(debouncer) => debouncer,
        Err(err) => {
            eprintln!("error: failed to start file watcher: {err}");
            return EXIT_FATAL;
        }
    };

    for path in &args.paths {
        if let Err(err) = debouncer.watcher().watch(path, RecursiveMode::Recursive) {
            eprintln!("error: failed to watch '{}': {err}", path.display());
            return EXIT_FATAL;
        }
    }

    if !args.quiet {
        eprintln!("Watching for changes...");
    }

    while let Ok(result) = rx.recv() {
        let batch = match result {
            Ok(batch) => batch,
            Err(err) => {
                eprintln!("error: watch error: {err}");
                continue;
            }
        };
        let changed_paths: Vec<PathBuf> = match batch {
            DebouncedEventBatch::Events(events) => {
                events.into_iter().map(|event| event.path).collect()
            }
            DebouncedEventBatch::Rescan => match discover_files(&args.paths) {
                Ok(discovered) => {
                    let mut paths: Vec<PathBuf> = discovered.into_iter().map(|e| e.path).collect();
                    paths.extend(loaded.keys().cloned());
                    paths
                }
                Err(err) => {
                    eprintln!("error: failed to rescan watched paths: {err}");
                    continue;
                }
            },
            _ => continue,
        };
        if !apply_watch_updates(db, &changed_paths) {
            continue;
        }
        sync_loaded_from_paths(db, loaded, &changed_paths);
        if let Err(err) = check_and_render(db, loaded, args) {
            eprintln!("error: failed to write output: {err}");
            return EXIT_FATAL;
        }
    }

    EXIT_CLEAN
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
            push_unique(path.clone(), kind, false, &mut seen, &mut files);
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
                    push_unique(entry_path, kind, true, &mut seen, &mut files);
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
    from_dir: bool,
    seen: &mut HashSet<PathBuf>,
    out: &mut Vec<DiscoveredFile>,
) {
    let key = std::fs::canonicalize(&path).unwrap_or_else(|_| path.clone());
    if seen.insert(key) {
        out.push(DiscoveredFile {
            path,
            kind,
            from_dir,
        });
    }
}

fn render_human(
    results: &[FileCheckResult],
    max_diagnostics: Option<usize>,
    quiet: bool,
    error_count: usize,
    warning_count: usize,
    stats: Option<&EpistemicStats>,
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
    if let Some(epistemic) = stats {
        writeln!(handle, "{}", explain::format_epistemic_line(epistemic))?;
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
        serde_json::to_writer_pretty(&mut handle, &payload).map_err(std::io::Error::other)?;
    } else {
        serde_json::to_writer_pretty(&mut handle, &items).map_err(std::io::Error::other)?;
    }
    writeln!(handle)
}

fn render_json_types(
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
    serde_json::to_writer_pretty(&mut handle, &dump).map_err(std::io::Error::other)?;
    writeln!(handle)
}

fn to_sarif_uri(path: &Path) -> String {
    let raw = path.to_string_lossy().replace('\\', "/");
    raw.strip_prefix("./").unwrap_or(&raw).to_string()
}

fn render_sarif(
    db: &RootDatabase,
    results: &[FileCheckResult],
    max_diagnostics: Option<usize>,
) -> std::io::Result<()> {
    let limit = max_diagnostics.unwrap_or(usize::MAX);
    let mut sarif_results = Vec::new();

    'outer: for res in results {
        if res.diagnostics.is_empty() {
            continue;
        }
        let idx = line_index(db, res.file);
        let uri = to_sarif_uri(&res.path);

        for diag in &res.diagnostics {
            if sarif_results.len() >= limit {
                break 'outer;
            }
            let start_pos = idx.line_col(diag.span.start, PositionEncoding::Utf16, &res.text);
            let end_pos = idx.line_col(diag.span.end, PositionEncoding::Utf16, &res.text);
            let level = match diag.severity {
                Severity::Error => "error",
                Severity::Warning => "warning",
            };
            sarif_results.push(SarifResult {
                rule_id: diag.code,
                level,
                message: SarifMessage {
                    text: diag.message.clone(),
                },
                locations: vec![SarifLocation {
                    physical_location: SarifPhysicalLocation {
                        artifact_location: SarifArtifactLocation { uri: uri.clone() },
                        region: SarifRegion {
                            start_line: start_pos.line + 1,
                            start_column: start_pos.col + 1,
                            end_line: end_pos.line + 1,
                            end_column: end_pos.col + 1,
                        },
                    },
                }],
            });
        }
    }

    let log = SarifLog {
        schema: "https://json.schemastore.org/sarif-2.1.0.json",
        version: "2.1.0",
        runs: vec![SarifRun {
            tool: SarifTool {
                driver: SarifDriver {
                    name: "lyze",
                    version: env!("CARGO_PKG_VERSION"),
                },
            },
            results: sarif_results,
        }],
    };

    let stdout = std::io::stdout();
    let mut handle = stdout.lock();
    serde_json::to_writer_pretty(&mut handle, &log).map_err(std::io::Error::other)?;
    writeln!(handle)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::{SystemTime, UNIX_EPOCH};

    #[test]
    fn apply_watch_updates_reloads_js_and_html_and_ignores_filtered_paths() {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let dir =
            std::env::temp_dir().join(format!("lyze_watch_unit_{}_{nanos}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();

        let js_path = dir.join("app.js");
        let html_path = dir.join("index.html");
        let nm_path = dir.join("node_modules/pkg/ignored.js");
        let css_path = dir.join("styles.css");

        std::fs::write(&js_path, "const x = ;\n").unwrap();
        std::fs::write(&html_path, "<script>const y = ;</script>\n").unwrap();
        std::fs::create_dir_all(nm_path.parent().unwrap()).unwrap();
        std::fs::write(&nm_path, "const bad = ;\n").unwrap();
        std::fs::write(&css_path, "body { color: red; }\n").unwrap();

        let mut db = RootDatabase::new();
        let js_file = db.set_file(
            js_path.clone(),
            FileKind::Js,
            Arc::<str>::from("const x = ;\n"),
            Durability::LOW,
        );
        let html_file = db.set_file(
            html_path.clone(),
            FileKind::Html,
            Arc::<str>::from("<script>const y = ;</script>\n"),
            Durability::LOW,
        );

        let options = CheckOptions::default();
        assert!(!check_file_with_options(&db.snapshot(), js_file, options).is_empty());
        assert!(!check_file_with_options(&db.snapshot(), html_file, options).is_empty());

        assert!(!apply_watch_updates(
            &mut db,
            &[nm_path.clone(), css_path.clone()],
        ));
        assert!(db.file_for_path(&nm_path).is_none());
        assert!(db.file_for_path(&css_path).is_none());

        std::fs::write(&js_path, "export const x = 1;\n").unwrap();
        std::fs::write(
            &html_path,
            "<script type=\"module\">export const y = 2;</script>\n",
        )
        .unwrap();

        assert!(apply_watch_updates(
            &mut db,
            &[js_path.clone(), html_path.clone(), nm_path, css_path],
        ));

        let snap = db.snapshot();
        assert!(check_file_with_options(&snap, js_file, options).is_empty());
        assert!(check_file_with_options(&snap, html_file, options).is_empty());
        drop(snap);

        std::fs::remove_file(&js_path).unwrap();
        assert!(apply_watch_updates(&mut db, std::slice::from_ref(&js_path)));
        assert_eq!(js_file.text(&db).as_ref(), "");

        let _ = std::fs::remove_dir_all(&dir);
    }
}
