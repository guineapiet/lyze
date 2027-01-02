use std::sync::Arc;

use lyze_db::{Db, ScriptId, SourceFile};
use lyze_syntax::{
    HtmlDomElement, HtmlParseResult, HtmlSourceMap, HtmlStructure, ImportMapData,
    ImportMapDiagnostic, ImportMapParseResult, ImportMapSourceMap, SyntaxDiagnostic, parse_html,
    parse_importmap,
};

#[salsa::tracked]
fn parse_html_raw(db: &dyn Db, file: SourceFile) -> Arc<HtmlParseResult> {
    if !file.kind(db).is_html() {
        return Arc::new(HtmlParseResult::default());
    }
    Arc::new(parse_html(file.text(db)))
}

#[salsa::tracked]
pub fn html_structure(db: &dyn Db, file: SourceFile) -> Arc<HtmlStructure> {
    Arc::new(parse_html_raw(db, file).structure.clone())
}

#[salsa::tracked]
pub fn html_dom_elements(db: &dyn Db, file: SourceFile) -> Arc<[HtmlDomElement]> {
    Arc::from(parse_html_raw(db, file).dom_elements.as_slice())
}

#[salsa::tracked]
pub fn html_script_body(db: &dyn Db, file: SourceFile, script: ScriptId) -> Option<Arc<str>> {
    parse_html_raw(db, file)
        .script_bodies
        .get(script.0 as usize)
        .and_then(Clone::clone)
}

#[salsa::tracked]
pub fn html_source_map(db: &dyn Db, file: SourceFile) -> Arc<HtmlSourceMap> {
    Arc::new(parse_html_raw(db, file).source_map.clone())
}

#[salsa::tracked]
pub fn html_syntax_diagnostics(db: &dyn Db, file: SourceFile) -> Arc<[SyntaxDiagnostic]> {
    Arc::from(parse_html_raw(db, file).diagnostics.as_slice())
}

#[salsa::tracked]
fn parse_importmap_raw(
    db: &dyn Db,
    file: SourceFile,
    script: ScriptId,
) -> Arc<ImportMapParseResult> {
    let Some(body) = html_script_body(db, file, script) else {
        return Arc::new(ImportMapParseResult::default());
    };
    Arc::new(parse_importmap(body))
}

#[salsa::tracked]
pub fn html_importmap_data(db: &dyn Db, file: SourceFile, script: ScriptId) -> Arc<ImportMapData> {
    Arc::new(parse_importmap_raw(db, file, script).data.clone())
}

#[salsa::tracked]
pub fn html_importmap_source_map(
    db: &dyn Db,
    file: SourceFile,
    script: ScriptId,
) -> Arc<ImportMapSourceMap> {
    Arc::new(parse_importmap_raw(db, file, script).source_map.clone())
}

#[salsa::tracked]
pub fn html_importmap_diagnostics(
    db: &dyn Db,
    file: SourceFile,
    script: ScriptId,
) -> Arc<[ImportMapDiagnostic]> {
    Arc::from(parse_importmap_raw(db, file, script).diagnostics.as_slice())
}
