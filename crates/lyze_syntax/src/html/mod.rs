mod emitter;
#[cfg(test)]
mod tests;

use std::sync::Arc;

use html5gum::Tokenizer;

use crate::span::{SyntaxDiagnostic, TextSpan};

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct BaseHref {
    pub value: Box<str>,
    pub before_script_index: u32,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum ScriptKind {
    Classic,
    Module,
    ImportMap,
    SpeculationRules,
    Data,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ScriptDescriptor {
    pub index: u32,
    pub kind: ScriptKind,
    pub src: Option<Box<str>>,
    pub defer: bool,
    pub async_: bool,
    pub nomodule: bool,
    pub is_inline: bool,
    pub in_template: bool,
}

pub type HtmlDomAttr = (Box<str>, Option<Box<str>>);

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct HtmlDomElement {
    pub tag: Box<str>,
    pub parent: Option<u32>,
    pub id: Option<Box<str>>,
    pub classes: Box<[Box<str>]>,
    pub attrs: Box<[HtmlDomAttr]>,
    pub before_script_index: u32,
}

#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct HtmlStructure {
    pub base_href: Option<BaseHref>,
    pub scripts: Vec<ScriptDescriptor>,
    pub element_ids: Vec<(Box<str>, Box<str>, u32)>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ScriptSpans {
    pub tag_span: TextSpan,
    pub src_value_span: Option<TextSpan>,
    pub type_value_span: Option<TextSpan>,
    pub body_span: Option<TextSpan>,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct HtmlSourceMap {
    pub base_href_span: Option<TextSpan>,
    pub scripts: Vec<ScriptSpans>,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct HtmlParseResult {
    pub structure: HtmlStructure,
    pub dom_elements: Vec<HtmlDomElement>,
    pub script_bodies: Vec<Option<Arc<str>>>,
    pub source_map: HtmlSourceMap,
    pub diagnostics: Vec<SyntaxDiagnostic>,
}

pub fn parse_html(html: &str) -> HtmlParseResult {
    let mut result = HtmlParseResult::default();
    let emitter = emitter::ScriptEmitter::new(html, &mut result);
    let _ = Tokenizer::new_with_emitter(html, emitter).finish();
    result
}

pub(super) fn classify_script_type(raw_type: Option<&str>) -> ScriptKind {
    let Some(raw) = raw_type else {
        return ScriptKind::Classic;
    };
    let trimmed = raw.trim_matches(is_html_whitespace);
    if trimmed.is_empty() {
        return ScriptKind::Classic;
    }
    if trimmed.eq_ignore_ascii_case("module") {
        return ScriptKind::Module;
    }
    if trimmed.eq_ignore_ascii_case("importmap") {
        return ScriptKind::ImportMap;
    }
    if trimmed.eq_ignore_ascii_case("speculationrules") {
        return ScriptKind::SpeculationRules;
    }

    let essence = trimmed.split_once(';').map_or(trimmed, |(before, _)| {
        before.trim_end_matches(is_html_whitespace)
    });

    if is_js_mime_essence(essence) {
        ScriptKind::Classic
    } else {
        ScriptKind::Data
    }
}

fn is_js_mime_essence(essence: &str) -> bool {
    const JS_MIME_TYPES: &[&str] = &[
        "application/ecmascript",
        "application/javascript",
        "application/x-ecmascript",
        "application/x-javascript",
        "text/ecmascript",
        "text/javascript",
        "text/javascript1.0",
        "text/javascript1.1",
        "text/javascript1.2",
        "text/javascript1.3",
        "text/javascript1.4",
        "text/javascript1.5",
        "text/jscript",
        "text/livescript",
        "text/x-ecmascript",
        "text/x-javascript",
    ];
    JS_MIME_TYPES
        .iter()
        .any(|mime| essence.eq_ignore_ascii_case(mime))
}

#[inline]
fn is_html_whitespace(c: char) -> bool {
    matches!(c, ' ' | '\t' | '\n' | '\r' | '\x0c')
}
