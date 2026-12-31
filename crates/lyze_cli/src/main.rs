mod args;
mod explain;
mod render;
mod sarif;
mod watch;

use std::collections::{BTreeMap, HashSet};
use std::path::PathBuf;
use std::process::ExitCode;
use std::sync::Arc;

use clap::Parser;
use ignore::WalkBuilder;
use lyze_check::{
    CheckOptions, Diagnostic, EpistemicStats, Severity, check_file_with_options,
    check_file_with_options_and_stats, hydrate_reachable_dependencies,
};
use lyze_db::{Durability, FileKind, RootDatabase, SourceFile, canonicalize_or_normalize};
use rayon::prelude::*;

use crate::args::{CheckArgs, Cli, Command, OutputFormat};

#[global_allocator]
static GLOBAL: mimalloc::MiMalloc = mimalloc::MiMalloc;

const EXIT_CLEAN: u8 = 0;
const EXIT_DIAGNOSTICS: u8 = 1;
const EXIT_FATAL: u8 = 2;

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
    hydrate_reachable_dependencies(&mut db, &target_files);

    let (error_count, warning_count) = match check_and_render(&db, &loaded, args) {
        Ok(counts) => counts,
        Err(err) if err.kind() == std::io::ErrorKind::BrokenPipe => return EXIT_CLEAN,
        Err(err) => {
            eprintln!("error: failed to write output: {err}");
            return EXIT_FATAL;
        }
    };

    if args.watch {
        return watch::run_watch(args, &mut db, &mut loaded);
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
        certified: args.certified,
        strict: args.strict || args.certified,
        strict_null: args.strict_null || args.certified,
        strict_throws: args.strict_throws || args.certified,
        verify_invariants: args.verify_invariants || args.verify_proofs || args.certified,
    };
    let entries: Vec<(PathBuf, SourceFile, Arc<str>)> = loaded
        .iter()
        .map(|(path, (file, text))| (path.clone(), *file, Arc::clone(text)))
        .collect();
    let snapshot = db.snapshot();
    let collect_stats = args.stats;
    let show_proof_summary = args.verify_proofs || args.certified;
    let need_stats = collect_stats || show_proof_summary;
    let results_with_stats: Vec<(FileCheckResult, EpistemicStats)> = entries
        .into_par_iter()
        .map_with(snapshot.clone(), |worker_db, (path, file, text)| {
            let (diagnostics, stats) = if need_stats {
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
        if need_stats {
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
        OutputFormat::Human => render::render_human(
            &results,
            args.max_diagnostics,
            args.quiet,
            error_count,
            warning_count,
            collect_stats.then_some(&total_stats),
            show_proof_summary.then_some(&total_stats),
        )?,
        OutputFormat::Json if args.dump_types => {
            render::render_json_types(&snapshot, &results, options, args.max_diagnostics)?
        }
        OutputFormat::Json => render::render_json(
            &snapshot,
            &results,
            args.max_diagnostics,
            collect_stats.then_some(&total_stats),
        )?,
        OutputFormat::Sarif => sarif::render_sarif(&snapshot, &results, args.max_diagnostics)?,
    }

    Ok((error_count, warning_count))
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
                .filter_entry(|entry| {
                    if entry.depth() == 0 {
                        return true;
                    }
                    let name = entry.file_name();
                    name != "node_modules"
                        && name != "dist"
                        && name != "build"
                        && name != "out"
                        && name != ".next"
                        && name != "coverage"
                })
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
