use std::sync::Arc;

use lyze_db::{Db, FileKind, JsUnit, ScriptId, SourceFile};
use lyze_syntax::{JsParseMode, ScriptKind, SyntaxDiagnostic, parse_js_diagnostics};

use crate::html::{html_script_body, html_structure};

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

pub fn unit_syntax_diagnostics(db: &dyn Db, unit: JsUnit) -> Arc<[SyntaxDiagnostic]> {
    match unit {
        JsUnit::Standalone(file) => standalone_syntax_diagnostics(db, file).clone(),
        JsUnit::Embedded { host, script } => embedded_syntax_diagnostics(db, host, script).clone(),
    }
}

#[salsa::tracked]
fn standalone_syntax_diagnostics(db: &dyn Db, file: SourceFile) -> Arc<[SyntaxDiagnostic]> {
    let Some(mode) = unit_parse_mode(db, JsUnit::Standalone(file)) else {
        return Arc::from([]);
    };
    Arc::from(parse_js_diagnostics(file.text(db), mode))
}

#[salsa::tracked]
fn embedded_syntax_diagnostics(
    db: &dyn Db,
    host: SourceFile,
    script: ScriptId,
) -> Arc<[SyntaxDiagnostic]> {
    let Some(mode) = unit_parse_mode(db, JsUnit::Embedded { host, script }) else {
        return Arc::from([]);
    };
    let Some(body) = html_script_body(db, host, script) else {
        return Arc::from([]);
    };
    Arc::from(parse_js_diagnostics(body, mode))
}
