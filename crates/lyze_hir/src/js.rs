use std::sync::Arc;

use lyze_db::{Db, FileKind, JsUnit, ScriptId, SourceFile};
use lyze_syntax::{JsParseMode, ScriptKind, SyntaxDiagnostic, parse_js_with_parse_flag};

use crate::hir::{HirSourceMap, HirUnit};
use crate::html::{html_script_body, html_structure};
use crate::lower::lower_program;

#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct LoweredUnit {
    hir: Arc<HirUnit>,
    source_map: Arc<HirSourceMap>,
    syntax_diagnostics: Arc<[SyntaxDiagnostic]>,
}

pub fn unit_parse_mode(db: &dyn Db, unit: JsUnit) -> Option<JsParseMode> {
    match unit {
        JsUnit::Embedded { host, script } => {
            let structure = html_structure(db, host);
            let desc = structure.scripts.get(script.0 as usize)?;
            match desc.kind {
                ScriptKind::Classic => Some(JsParseMode::Script),
                ScriptKind::Module => Some(JsParseMode::Module),
                ScriptKind::ImportMap | ScriptKind::SpeculationRules | ScriptKind::Data => None,
            }
        }
        JsUnit::Standalone(file) => match file.kind(db) {
            FileKind::Dts => Some(JsParseMode::Dts),
            FileKind::Jsx => Some(JsParseMode::JsxModule),
            FileKind::Js => {
                let ext = file.path(db).extension().and_then(|e| e.to_str());
                if ext.is_some_and(|e| e.eq_ignore_ascii_case("cjs")) {
                    Some(JsParseMode::Script)
                } else if ext.is_some_and(|e| e.eq_ignore_ascii_case("mjs")) {
                    Some(JsParseMode::Module)
                } else {
                    Some(JsParseMode::Unambiguous)
                }
            }
            FileKind::Html => None,
        },
    }
}

pub fn unit_hir(db: &dyn Db, unit: JsUnit) -> Arc<HirUnit> {
    match unit {
        JsUnit::Standalone(file) => standalone_hir(db, file).clone(),
        JsUnit::Embedded { host, script } => embedded_hir(db, host, script).clone(),
    }
}

pub fn unit_source_map(db: &dyn Db, unit: JsUnit) -> Arc<HirSourceMap> {
    match unit {
        JsUnit::Standalone(file) => standalone_source_map(db, file).clone(),
        JsUnit::Embedded { host, script } => embedded_source_map(db, host, script).clone(),
    }
}

pub fn unit_syntax_diagnostics(db: &dyn Db, unit: JsUnit) -> Arc<[SyntaxDiagnostic]> {
    match unit {
        JsUnit::Standalone(file) => standalone_syntax_diagnostics(db, file).clone(),
        JsUnit::Embedded { host, script } => embedded_syntax_diagnostics(db, host, script).clone(),
    }
}

#[salsa::tracked]
fn lower_standalone_raw(db: &dyn Db, file: SourceFile) -> Arc<LoweredUnit> {
    let Some(mode) = unit_parse_mode(db, JsUnit::Standalone(file)) else {
        return Arc::new(LoweredUnit::default());
    };
    let source = file.text(db);
    let (hir, source_map, syntax_diagnostics) =
        parse_js_with_parse_flag(source, mode, |program, diags, has_parse_errors| {
            let (hir, source_map) = lower_program(program, source, mode, has_parse_errors);
            (hir, source_map, Arc::from(diags))
        });
    Arc::new(LoweredUnit {
        hir: Arc::new(hir),
        source_map: Arc::new(source_map),
        syntax_diagnostics,
    })
}

#[salsa::tracked]
fn lower_embedded_raw(db: &dyn Db, host: SourceFile, script: ScriptId) -> Arc<LoweredUnit> {
    let Some(mode) = unit_parse_mode(db, JsUnit::Embedded { host, script }) else {
        return Arc::new(LoweredUnit::default());
    };
    let Some(body) = html_script_body(db, host, script) else {
        return Arc::new(LoweredUnit::default());
    };
    let (hir, source_map, syntax_diagnostics) =
        parse_js_with_parse_flag(body, mode, |program, diags, has_parse_errors| {
            let (hir, source_map) = lower_program(program, body, mode, has_parse_errors);
            (hir, source_map, Arc::from(diags))
        });
    Arc::new(LoweredUnit {
        hir: Arc::new(hir),
        source_map: Arc::new(source_map),
        syntax_diagnostics,
    })
}

#[salsa::tracked]
fn standalone_hir(db: &dyn Db, file: SourceFile) -> Arc<HirUnit> {
    lower_standalone_raw(db, file).hir.clone()
}

#[salsa::tracked]
fn embedded_hir(db: &dyn Db, host: SourceFile, script: ScriptId) -> Arc<HirUnit> {
    lower_embedded_raw(db, host, script).hir.clone()
}

#[salsa::tracked]
fn standalone_source_map(db: &dyn Db, file: SourceFile) -> Arc<HirSourceMap> {
    lower_standalone_raw(db, file).source_map.clone()
}

#[salsa::tracked]
fn embedded_source_map(db: &dyn Db, host: SourceFile, script: ScriptId) -> Arc<HirSourceMap> {
    lower_embedded_raw(db, host, script).source_map.clone()
}

#[salsa::tracked]
fn standalone_syntax_diagnostics(db: &dyn Db, file: SourceFile) -> Arc<[SyntaxDiagnostic]> {
    lower_standalone_raw(db, file).syntax_diagnostics.clone()
}

#[salsa::tracked]
fn embedded_syntax_diagnostics(
    db: &dyn Db,
    host: SourceFile,
    script: ScriptId,
) -> Arc<[SyntaxDiagnostic]> {
    lower_embedded_raw(db, host, script)
        .syntax_diagnostics
        .clone()
}

#[cfg(test)]
#[path = "js_tests.rs"]
mod tests;
