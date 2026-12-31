use std::path::PathBuf;

use clap::{Parser, Subcommand, ValueEnum};

use crate::explain;

#[derive(Debug, Parser)]
#[command(
    name = "lyze",
    version,
    about = "Fast JavaScript and HTML-embedded-JS analyzer and LSP"
)]
pub(crate) struct Cli {
    #[command(subcommand)]
    pub(crate) command: Command,
}

#[derive(Debug, Subcommand)]
pub(crate) enum Command {
    #[command(about = "Check JavaScript and HTML files for errors")]
    Check(CheckArgs),
    #[command(about = "Explain inferred types, flow timeline, and epistemic stats")]
    Explain(explain::ExplainArgs),
    #[command(about = "Run the Language Server Protocol (LSP) server over stdio")]
    Lsp,
}

#[derive(Debug, Parser)]
pub(crate) struct CheckArgs {
    #[arg(default_value = ".", help = "Paths to files or directories to check")]
    pub(crate) paths: Vec<PathBuf>,

    #[arg(
        long,
        value_enum,
        default_value_t = OutputFormat::Human,
        help = "Output format for diagnostics"
    )]
    pub(crate) format: OutputFormat,

    #[arg(long, help = "Enable strict checking mode")]
    pub(crate) strict: bool,

    #[arg(long, help = "Enable strict null and undefined checking")]
    pub(crate) strict_null: bool,

    #[arg(long, help = "Enable strict ambient throw warnings")]
    pub(crate) strict_throws: bool,

    #[arg(short, long, help = "Suppress summary lines")]
    pub(crate) quiet: bool,

    #[arg(long, help = "Treat warnings as errors (exit code 1)")]
    pub(crate) deny_warnings: bool,

    #[arg(long, help = "Maximum number of diagnostics to emit")]
    pub(crate) max_diagnostics: Option<usize>,

    #[arg(long, help = "Watch files and re-check incrementally on changes")]
    pub(crate) watch: bool,

    #[arg(long, help = "Verify internal compiler invariants after checking")]
    pub(crate) verify_invariants: bool,

    #[arg(long, help = "Verify independent small-TCB proof certificates")]
    pub(crate) verify_proofs: bool,

    #[arg(
        long,
        help = "Enforce certified soundness envelope and proof verification"
    )]
    pub(crate) certified: bool,

    #[arg(
        long,
        help = "Include inferred binding and expression types in JSON output"
    )]
    pub(crate) dump_types: bool,

    #[arg(long, help = "Print epistemic type-coverage statistics")]
    pub(crate) stats: bool,
}

#[derive(Copy, Clone, Debug, Eq, PartialEq, ValueEnum)]
pub(crate) enum OutputFormat {
    Human,
    Json,
    Sarif,
}
