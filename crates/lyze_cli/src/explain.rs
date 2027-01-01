use std::io::Write;
use std::path::PathBuf;
use std::sync::Arc;

use clap::Parser;
use lyze_check::{CheckOptions, EpistemicStats, ExplainReport, explain_file, infer_file_units};
use lyze_db::{Durability, FileKind, PositionEncoding, RootDatabase, SourceFile, line_index};
use lyze_types::{ExportedTy, FnSig, ThrowKind, Ty, TypeId, TypeStore};

use crate::{EXIT_CLEAN, EXIT_FATAL, OutputFormat, detect_workspace_root};

#[derive(Debug, Parser)]
pub(crate) struct ExplainArgs {
    #[arg(help = "Target file path, optionally with :line:col (e.g. app.js:42:15)")]
    pub(crate) target: String,

    #[arg(help = "Optional 1-based line number")]
    pub(crate) line: Option<u32>,

    #[arg(help = "Optional 1-based column number")]
    pub(crate) col: Option<u32>,

    #[arg(long, help = "Enable strict checking mode")]
    pub(crate) strict: bool,

    #[arg(long, help = "Enable strict null and undefined checking")]
    pub(crate) strict_null: bool,

    #[arg(long, help = "Enable strict ambient throw warnings")]
    pub(crate) strict_throws: bool,

    #[arg(
        long,
        value_enum,
        default_value_t = OutputFormat::Human,
        help = "Output format"
    )]
    pub(crate) format: OutputFormat,

    #[arg(long, help = "Alias for --format json")]
    pub(crate) json: bool,
}

fn parse_target_location(
    target: &str,
    arg_line: Option<u32>,
    arg_col: Option<u32>,
) -> Result<(PathBuf, Option<(u32, u32)>), String> {
    if let Some(line) = arg_line {
        return Ok((PathBuf::from(target), Some((line, arg_col.unwrap_or(1)))));
    }

    let path = PathBuf::from(target);
    if path.exists() {
        return Ok((path, None));
    }

    let mut parts = target.rsplitn(3, ':');
    let p1 = parts.next();
    let p2 = parts.next();
    let p3 = parts.next();
    if let (Some(col_s), Some(line_s), Some(rest)) = (p1, p2, p3)
        && let (Ok(line), Ok(col)) = (line_s.parse::<u32>(), col_s.parse::<u32>())
    {
        return Ok((PathBuf::from(rest), Some((line, col))));
    }
    if let (Some(line_s), Some(rest)) = (p1, p2)
        && let Ok(line) = line_s.parse::<u32>()
    {
        return Ok((PathBuf::from(rest), Some((line, 1))));
    }

    Ok((path, None))
}

pub(crate) fn run_explain(args: &ExplainArgs) -> u8 {
    let (path, loc) = match parse_target_location(&args.target, args.line, args.col) {
        Ok(parsed) => parsed,
        Err(msg) => {
            eprintln!("error: {msg}");
            return EXIT_FATAL;
        }
    };

    let Some(kind) = FileKind::from_path(&path) else {
        eprintln!("error: unsupported file extension: '{}'", path.display());
        return EXIT_FATAL;
    };

    let text = match std::fs::read_to_string(&path) {
        Ok(text) => Arc::<str>::from(text),
        Err(err) => {
            eprintln!("error: failed to read '{}': {err}", path.display());
            return EXIT_FATAL;
        }
    };

    let mut db = RootDatabase::new();
    if let Some(root) = detect_workspace_root(std::slice::from_ref(&path)) {
        db.set_workspace_root(root);
    }
    let file = db.set_file(path.clone(), kind, text, Durability::LOW);
    lyze_check::hydrate_reachable_dependencies(&mut db, &[file]);

    let options = CheckOptions {
        certified: false,
        strict: args.strict,
        strict_null: args.strict_null,
        strict_throws: args.strict_throws,
        verify_invariants: false,
    };
    let mut report = explain_file(&db.snapshot(), file, loc, options);
    enrich_explain_report(&db.snapshot(), file, options, &mut report);

    let as_json = args.json || matches!(args.format, OutputFormat::Json);
    let res = if as_json {
        render_explain_json(&report)
    } else {
        render_explain_human(&report)
    };
    if let Err(err) = res {
        if err.kind() == std::io::ErrorKind::BrokenPipe {
            return EXIT_CLEAN;
        }
        eprintln!("error: failed to write output: {err}");
        return EXIT_FATAL;
    }

    EXIT_CLEAN
}

fn render_explain_json(report: &ExplainReport) -> std::io::Result<()> {
    let stdout = std::io::stdout();
    let mut handle = stdout.lock();
    serde_json::to_writer_pretty(&mut handle, report).map_err(crate::render::json_write_err)?;
    writeln!(handle)
}

fn render_explain_human(report: &ExplainReport) -> std::io::Result<()> {
    let stdout = std::io::stdout();
    let mut out = stdout.lock();

    if let (Some(line), Some(col)) = (report.line, report.col) {
        writeln!(out, "Explain {}:{line}:{col}", report.path)?;
    } else {
        writeln!(out, "Explain {}", report.path)?;
    }

    if let Some(pt) = &report.point {
        writeln!(
            out,
            "  node: {} `{}` ({}:{}-{}:{})",
            pt.hir_kind, pt.snippet, pt.span_line, pt.span_col, pt.span_end_line, pt.span_end_col
        )?;
        writeln!(out, "  flow_type: {}", pt.flow_type)?;
        if let Some(kind) = &pt.binding_kind {
            writeln!(out, "  binding_kind: {kind}")?;
        }
        if let Some(init) = &pt.init_type {
            writeln!(out, "  init_type: {init}")?;
        }
        if let Some(life) = &pt.lifecycle_type {
            writeln!(out, "  lifecycle_type: {life}")?;
        }
        let a = &pt.type_anatomy;
        let mut anatomy_parts = vec![format!("id={}", a.type_id), format!("kind={}", a.kind)];
        if !a.nominal_chain.is_empty() {
            anatomy_parts.push(format!("nominal={}", a.nominal_chain.join(" -> ")));
        }
        if let Some(open) = a.open {
            anatomy_parts.push(format!("open={open}"));
        }
        if let Some(reason) = &a.dynamic_reason {
            anatomy_parts.push(format!("dynamic_reason={reason}"));
        }
        if let Some(detail) = &a.domain_detail {
            anatomy_parts.push(detail.clone());
        }
        writeln!(out, "  anatomy: {}", anatomy_parts.join(" "))?;
        if let Some(call) = &a.callable {
            let mut cparts = vec![
                format!("arity={}", call.arity),
                format!("call_kind={}", call.call_kind),
                format!("has_summary={}", call.has_summary),
            ];
            if let Some(t) = &call.this_ty {
                cparts.push(format!("this={t}"));
            }
            if !call.throws.is_empty() {
                cparts.push(format!("throws=[{}]", call.throws.join(", ")));
            }
            if !call.rejects.is_empty() {
                cparts.push(format!("rejects=[{}]", call.rejects.join(", ")));
            }
            writeln!(out, "  callable: {}", cparts.join(" "))?;
        }
        if let Some(sum) = &pt.summary_detail {
            writeln!(out, "  summary: {sum}")?;
        }
        if !pt.flow_timeline.is_empty() {
            writeln!(out, "  flow_timeline:")?;
            for ev in &pt.flow_timeline {
                writeln!(
                    out,
                    "    {}:{} {} -> {} `{}`",
                    ev.line, ev.col, ev.kind, ev.ty, ev.snippet
                )?;
            }
        }
        if !pt.diagnostics.is_empty() {
            writeln!(out, "  diagnostics:")?;
            for d in &pt.diagnostics {
                writeln!(
                    out,
                    "    {}:{} [{} {}] {}",
                    d.line, d.col, d.severity, d.code, d.message
                )?;
            }
        }
    } else if report.mode == "point" {
        writeln!(out, "  (no expression or binding at target location)")?;
    } else {
        if !report.file_bindings.is_empty() {
            writeln!(out, "  bindings:")?;
            for b in &report.file_bindings {
                let flag = if b.is_dynamic_or_unknown {
                    " [dyn/unk]"
                } else {
                    ""
                };
                writeln!(
                    out,
                    "    L{} {} {}: {} (init: {}){flag}",
                    b.line, b.kind, b.name, b.lifecycle_type, b.init_type
                )?;
            }
        }
        if !report.unknown_hotspots.is_empty() {
            writeln!(out, "  unknown_hotspots:")?;
            for h in &report.unknown_hotspots {
                writeln!(out, "    {}:{} {} `{}`", h.line, h.col, h.ty, h.snippet)?;
            }
        }
    }

    writeln!(out, "  {}", format_epistemic_line(&report.stats))?;
    Ok(())
}

fn enrich_explain_report(
    db: &dyn lyze_db::Db,
    file: SourceFile,
    options: CheckOptions,
    report: &mut ExplainReport,
) {
    let units = infer_file_units(db, file, options);
    let text = file.text(db);
    let idx = line_index(db, file);

    if let Some(pt) = &mut report.point {
        for unit in &units {
            let store = &unit.inference.store;
            let mut matched = false;
            for (bidx, &raw_span) in unit.source_map.binding_spans.iter().enumerate() {
                let span = raw_span.offset_by(unit.base_offset);
                let s = idx.line_col(span.start, PositionEncoding::Utf16, text);
                let e = idx.line_col(span.end, PositionEncoding::Utf16, text);
                if s.line + 1 == pt.span_line
                    && s.col + 1 == pt.span_col
                    && e.line + 1 == pt.span_end_line
                    && e.col + 1 == pt.span_end_col
                {
                    if let Some(&init_id) = unit.inference.binding_init_types.get(bidx) {
                        pt.init_type = Some(format_ty_for_explain(store, init_id));
                    }
                    if let Some(&life_id) = unit.inference.binding_types.get(bidx) {
                        let formatted = format_ty_for_explain(store, life_id);
                        pt.lifecycle_type = Some(formatted.clone());
                        if pt.hir_kind == "binding" {
                            pt.flow_type = formatted;
                        }
                    }
                    matched = true;
                    break;
                }
            }
            if matched {
                break;
            }
            for (eidx, &raw_span) in unit.source_map.expr_spans.iter().enumerate() {
                let span = raw_span.offset_by(unit.base_offset);
                let s = idx.line_col(span.start, PositionEncoding::Utf16, text);
                let e = idx.line_col(span.end, PositionEncoding::Utf16, text);
                if s.line + 1 == pt.span_line
                    && s.col + 1 == pt.span_col
                    && e.line + 1 == pt.span_end_line
                    && e.col + 1 == pt.span_end_col
                    && let Some(&ty_id) = unit.inference.expr_types.get(eidx)
                {
                    pt.flow_type = format_ty_for_explain(store, ty_id);
                    break;
                }
            }
        }
        return;
    }

    let mut binding_idx = 0usize;
    for unit in &units {
        let store = &unit.inference.store;
        for decl in &unit.hir.top_level_decls {
            let Some(summary) = report.file_bindings.get_mut(binding_idx) else {
                break;
            };
            binding_idx += 1;
            let bidx = decl.binding.0 as usize;
            if let Some(&init_id) = unit.inference.binding_init_types.get(bidx) {
                summary.init_type = format_ty_for_explain(store, init_id);
            }
            if let Some(&life_id) = unit.inference.binding_types.get(bidx) {
                summary.lifecycle_type = format_ty_for_explain(store, life_id);
            }
        }
    }
}

fn format_ty_for_explain(store: &TypeStore, ty: TypeId) -> String {
    if let Ty::Callable(c) = store.get(ty) {
        if !c.call_sigs.is_empty() {
            let first = format_fn_sig_for_explain(store, &c.call_sigs[0]);
            if c.call_sigs.len() == 1 {
                return first;
            }
            return format!("{first} (+{} overloads)", c.call_sigs.len() - 1);
        }
        if !c.ctor_sigs.is_empty() {
            let first = format_fn_sig_for_explain(store, &c.ctor_sigs[0]);
            if c.ctor_sigs.len() == 1 {
                return first;
            }
            return format!("{first} (+{} overloads)", c.ctor_sigs.len() - 1);
        }
    }
    store.display(ty)
}

fn format_fn_sig_for_explain(store: &TypeStore, sig: &FnSig) -> String {
    let mut parts: Vec<String> = sig
        .params
        .iter()
        .enumerate()
        .map(|(i, p)| {
            let opt = if p.optional { "?" } else { "" };
            let pty = format_explain_param_ty(store, sig, i, p.ty);
            format!("{}{opt}: {pty}", p.name)
        })
        .collect();
    if let Some(rest) = sig.rest_param {
        parts.push(format!("...rest: {}[]", store.display(rest)));
    }
    let mut out = format!("({}) => {}", parts.join(", "), store.display(sig.ret));
    let throw_names = explain_throw_names(store, sig);
    if !throw_names.is_empty() {
        out.push_str(" throws ");
        out.push_str(&throw_names.join(" | "));
    }
    let reject_names = explain_reject_names(store, sig);
    if !reject_names.is_empty() {
        out.push_str(" rejects ");
        out.push_str(&reject_names.join(" | "));
    }
    out
}

fn format_explain_param_ty(store: &TypeStore, sig: &FnSig, idx: usize, ty: TypeId) -> String {
    if let Some(summary) = &sig.summary
        && let Some(Some(exp)) = summary.inferred_params.get(idx)
        && (matches!(store.get(ty), Ty::Dynamic(_))
            || matches!(
                (store.get(ty), exp),
                (Ty::Number, ExportedTy::RefinedNumber(_))
                    | (Ty::String, ExportedTy::RefinedString(_))
                    | (Ty::BigInt, ExportedTy::RefinedBigInt(_))
            ))
    {
        return match exp {
            ExportedTy::String => "string".to_string(),
            ExportedTy::Number => "number".to_string(),
            ExportedTy::Boolean => "boolean".to_string(),
            ExportedTy::BigInt => "bigint".to_string(),
            ExportedTy::Symbol => "symbol".to_string(),
            ExportedTy::Undefined => "undefined".to_string(),
            ExportedTy::Null => "null".to_string(),
            ExportedTy::RefinedNumber(nd) => nd.display(false),
            ExportedTy::RefinedString(sd) => sd.display(),
            ExportedTy::RefinedBigInt(bd) => bd.display(),
            _ => {
                let mut tmp = store.clone();
                let id = lyze_types::import_ty(&mut tmp, exp);
                tmp.display(id)
            }
        };
    }
    store.display(ty)
}

fn explain_throw_names(store: &TypeStore, sig: &FnSig) -> Vec<String> {
    if let Some(summary) = &sig.summary {
        let mut names: Vec<String> = summary
            .throws
            .iter()
            .filter(|gt| matches!(gt.kind, ThrowKind::DomainFailure))
            .map(|gt| gt.err_shape.display_name().to_string())
            .collect();
        names.sort();
        names.dedup();
        if !names.is_empty() {
            return names;
        }
    }
    let mut names: Vec<String> = sig
        .throws
        .iter()
        .chain(sig.ambient_throws.iter())
        .map(|&t| {
            if let Ty::Object(obj) = store.get(t)
                && let Some(nom) = obj.nominal
            {
                return store.nominal_name(nom).to_string();
            }
            store.display(t)
        })
        .collect();
    names.sort();
    names.dedup();
    names
}

fn explain_reject_names(store: &TypeStore, sig: &FnSig) -> Vec<String> {
    let mut names: Vec<String> = sig
        .rejects
        .iter()
        .map(|&t| {
            if let Ty::Object(obj) = store.get(t)
                && let Some(nom) = obj.nominal
            {
                return store.nominal_name(nom).to_string();
            }
            store.display(t)
        })
        .collect();
    names.sort();
    names.dedup();
    names
}

pub(crate) fn format_epistemic_line(stats: &EpistemicStats) -> String {
    let pct = |n: u64| -> f64 {
        if stats.total_exprs == 0 {
            0.0
        } else {
            (n as f64 / stats.total_exprs as f64) * 100.0
        }
    };
    let reasons = if stats.dynamic_by_reason.is_empty() {
        String::new()
    } else {
        let items: Vec<String> = stats
            .dynamic_by_reason
            .iter()
            .map(|(k, v)| format!("{k}={v}"))
            .collect();
        format!(" ({})", items.join(", "))
    };
    format!(
        "epistemic: exprs={} concrete={:.1}% tainted={:.1}% dynamic={:.1}%{} any={:.1}% unknown={:.1}% error={:.1}% never={:.1}%",
        stats.total_exprs,
        pct(stats.concrete),
        pct(stats.tainted),
        pct(stats.dynamic_total),
        reasons,
        pct(stats.any),
        pct(stats.unknown),
        pct(stats.error),
        pct(stats.never),
    )
}
