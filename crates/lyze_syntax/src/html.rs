use std::convert::Infallible;
use std::sync::Arc;

use html5gum::{Emitter, Error as HtmlError, State, Tokenizer, naive_next_state};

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
    pub script_bodies: Vec<Option<Arc<str>>>,
    pub source_map: HtmlSourceMap,
    pub diagnostics: Vec<SyntaxDiagnostic>,
}

pub fn parse_html(html: &str) -> HtmlParseResult {
    let mut result = HtmlParseResult::default();
    let emitter = ScriptEmitter::new(html, &mut result);
    let _ = Tokenizer::new_with_emitter(html, emitter).finish();
    result
}

fn classify_script_type(raw_type: Option<&str>) -> ScriptKind {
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

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
enum TagKind {
    Start,
    End,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
enum TrackedTag {
    None,
    Script,
    Base,
    Template,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
enum TrackedAttr {
    None,
    Src,
    Type,
    Href,
    Id,
}

#[derive(Default)]
struct OpenScript {
    index: usize,
    tag_start: usize,
    body_start: usize,
    is_inline: bool,
}

#[derive(Default)]
struct ScriptAttrs {
    has_src: bool,
    src: Vec<u8>,
    src_span: Option<TextSpan>,
    has_type: bool,
    type_val: Vec<u8>,
    type_span: Option<TextSpan>,
    defer: bool,
    async_: bool,
    nomodule: bool,
}

impl ScriptAttrs {
    fn clear(&mut self) {
        self.has_src = false;
        self.src.clear();
        self.src_span = None;
        self.has_type = false;
        self.type_val.clear();
        self.type_span = None;
        self.defer = false;
        self.async_ = false;
        self.nomodule = false;
    }
}

#[derive(Default)]
struct BaseAttrs {
    has_href: bool,
    href: Vec<u8>,
    href_span: Option<TextSpan>,
}

impl BaseAttrs {
    fn clear(&mut self) {
        self.has_href = false;
        self.href.clear();
        self.href_span = None;
    }
}

struct ScriptEmitter<'a> {
    html: &'a str,
    position: usize,
    current_taglike_start: usize,
    tag_kind: Option<TagKind>,
    tag_name: Vec<u8>,
    last_start_tag: Vec<u8>,
    tracked_tag: TrackedTag,

    attr_name: Vec<u8>,
    tracked_attr: TrackedAttr,
    attr_value_start: usize,
    attr_value_end: usize,
    attr_value_had_bytes: bool,
    attr_is_duplicate: bool,
    has_id: bool,
    id_val: Vec<u8>,
    script_attrs: ScriptAttrs,
    base_attrs: BaseAttrs,

    template_depth: usize,
    open_script: Option<OpenScript>,

    out: &'a mut HtmlParseResult,
}

impl<'a> ScriptEmitter<'a> {
    fn new(html: &'a str, out: &'a mut HtmlParseResult) -> Self {
        Self {
            html,
            position: 0,
            current_taglike_start: 0,
            tag_kind: None,
            tag_name: Vec::new(),
            last_start_tag: Vec::new(),
            tracked_tag: TrackedTag::None,
            attr_name: Vec::new(),
            tracked_attr: TrackedAttr::None,
            attr_value_start: 0,
            attr_value_end: 0,
            attr_value_had_bytes: false,
            attr_is_duplicate: false,
            has_id: false,
            id_val: Vec::new(),
            script_attrs: ScriptAttrs::default(),
            base_attrs: BaseAttrs::default(),
            template_depth: 0,
            open_script: None,
            out,
        }
    }

    fn classify_current_tag(&mut self) {
        if self.tracked_tag != TrackedTag::None || self.tag_kind != Some(TagKind::Start) {
            return;
        }
        if self.tag_name.eq_ignore_ascii_case(b"script") {
            self.tracked_tag = TrackedTag::Script;
            self.script_attrs.clear();
        } else if self.tag_name.eq_ignore_ascii_case(b"base") {
            self.tracked_tag = TrackedTag::Base;
            self.base_attrs.clear();
        } else if self.tag_name.eq_ignore_ascii_case(b"template") {
            self.tracked_tag = TrackedTag::Template;
        }
    }

    fn finish_current_attr(&mut self) {
        if !self.attr_name.is_empty() {
            self.classify_current_attr();
        }
        if !self.attr_is_duplicate {
            let value_span = self.current_attr_value_span();
            match (self.tracked_tag, self.tracked_attr) {
                (TrackedTag::Script, TrackedAttr::Src) => {
                    self.script_attrs.src_span = Some(value_span);
                }
                (TrackedTag::Script, TrackedAttr::Type) => {
                    self.script_attrs.type_span = Some(value_span);
                }
                (TrackedTag::Base, TrackedAttr::Href) => {
                    self.base_attrs.href_span = Some(value_span);
                }
                _ => {}
            }
        }
        self.attr_name.clear();
        self.tracked_attr = TrackedAttr::None;
        self.attr_value_had_bytes = false;
        self.attr_is_duplicate = false;
    }

    fn current_attr_value_span(&self) -> TextSpan {
        let start = to_u32(self.attr_value_start);
        let end = if self.attr_value_had_bytes {
            to_u32(self.attr_value_end)
        } else {
            start
        };
        TextSpan::new(start, end)
    }

    fn classify_current_attr(&mut self) {
        if self.template_depth == 0
            && self.tracked_tag != TrackedTag::Template
            && self.attr_name.eq_ignore_ascii_case(b"id")
        {
            if self.has_id {
                self.attr_is_duplicate = true;
            } else {
                self.has_id = true;
                self.tracked_attr = TrackedAttr::Id;
            }
            self.attr_name.clear();
            return;
        }
        match self.tracked_tag {
            TrackedTag::Script => {
                if self.attr_name.eq_ignore_ascii_case(b"src") {
                    if self.script_attrs.has_src {
                        self.attr_is_duplicate = true;
                    } else {
                        self.script_attrs.has_src = true;
                        self.tracked_attr = TrackedAttr::Src;
                    }
                } else if self.attr_name.eq_ignore_ascii_case(b"type") {
                    if self.script_attrs.has_type {
                        self.attr_is_duplicate = true;
                    } else {
                        self.script_attrs.has_type = true;
                        self.tracked_attr = TrackedAttr::Type;
                    }
                } else if self.attr_name.eq_ignore_ascii_case(b"defer") {
                    self.script_attrs.defer = true;
                } else if self.attr_name.eq_ignore_ascii_case(b"async") {
                    self.script_attrs.async_ = true;
                } else if self.attr_name.eq_ignore_ascii_case(b"nomodule") {
                    self.script_attrs.nomodule = true;
                }
            }
            TrackedTag::Base => {
                if self.attr_name.eq_ignore_ascii_case(b"href") {
                    if self.base_attrs.has_href {
                        self.attr_is_duplicate = true;
                    } else {
                        self.base_attrs.has_href = true;
                        self.tracked_attr = TrackedAttr::Href;
                    }
                }
            }
            TrackedTag::None | TrackedTag::Template => {}
        }
        self.attr_name.clear();
    }

    fn finalize_open_script(&mut self, body_end: usize, tag_end: usize) {
        let Some(open) = self.open_script.take() else {
            return;
        };
        if let Some(spans) = self.out.source_map.scripts.get_mut(open.index) {
            spans.tag_span = TextSpan::new(to_u32(open.tag_start), to_u32(tag_end));
            if open.is_inline {
                let start = open.body_start.min(self.html.len());
                let end = body_end.min(self.html.len()).max(start);
                spans.body_span = Some(TextSpan::new(to_u32(start), to_u32(end)));
                if let Some(slot) = self.out.script_bodies.get_mut(open.index) {
                    let slice = self.html.get(start..end).unwrap_or("");
                    *slot = Some(Arc::from(slice));
                }
            }
        }
    }
}

#[inline]
fn to_u32(v: usize) -> u32 {
    u32::try_from(v).unwrap_or(u32::MAX)
}

#[inline]
fn bytes_to_box_str(bytes: &[u8]) -> Box<str> {
    String::from_utf8_lossy(bytes).into_owned().into_boxed_str()
}

impl Emitter for ScriptEmitter<'_> {
    type Token = Infallible;

    fn set_last_start_tag(&mut self, last_start_tag: Option<&[u8]>) {
        self.last_start_tag.clear();
        if let Some(tag) = last_start_tag {
            self.last_start_tag.extend_from_slice(tag);
        }
    }

    fn emit_eof(&mut self) {
        let eof = self.html.len();
        if let Some(open) = &self.open_script {
            let start = to_u32(open.tag_start);
            self.finalize_open_script(eof, eof);
            self.out.diagnostics.push(SyntaxDiagnostic::new(
                "Unclosed `<script>` tag",
                TextSpan::new(start, to_u32(eof)),
            ));
        }
    }

    fn emit_error(&mut self, error: HtmlError) {
        let pos = to_u32(self.position.min(self.html.len()));
        if matches!(error, HtmlError::EofInTag) {
            let start = to_u32(self.current_taglike_start.min(self.html.len()));
            self.out.diagnostics.push(SyntaxDiagnostic::new(
                "Unclosed HTML tag at end of file",
                TextSpan::new(start, pos),
            ));
        }
    }

    #[inline]
    fn should_emit_errors(&mut self) -> bool {
        true
    }

    #[inline]
    fn pop_token(&mut self) -> Option<Self::Token> {
        None
    }

    #[inline]
    fn emit_string(&mut self, _c: &[u8]) {}

    fn init_start_tag(&mut self) {
        self.tag_kind = Some(TagKind::Start);
        self.tag_name.clear();
        self.tracked_tag = TrackedTag::None;
        self.attr_name.clear();
        self.tracked_attr = TrackedAttr::None;
        self.attr_is_duplicate = false;
        self.attr_value_had_bytes = false;
        self.has_id = false;
        self.id_val.clear();
    }

    fn init_end_tag(&mut self) {
        self.tag_kind = Some(TagKind::End);
        self.tag_name.clear();
        self.tracked_tag = TrackedTag::None;
        self.attr_name.clear();
        self.tracked_attr = TrackedAttr::None;
    }

    #[inline]
    fn init_comment(&mut self) {}

    fn emit_current_tag(&mut self) -> Option<State> {
        self.classify_current_tag();
        self.finish_current_attr();

        let next_state = match self.tag_kind {
            Some(TagKind::Start) => {
                self.last_start_tag.clear();
                self.last_start_tag.extend_from_slice(&self.tag_name);

                if self.template_depth == 0
                    && self.tracked_tag != TrackedTag::Template
                    && self.has_id
                    && !self.id_val.is_empty()
                {
                    let id_str = bytes_to_box_str(&self.id_val);
                    let tag_lower = String::from_utf8_lossy(&self.tag_name)
                        .to_ascii_lowercase()
                        .into_boxed_str();
                    let before_script_index = to_u32(self.out.structure.scripts.len());
                    self.out
                        .structure
                        .element_ids
                        .push((id_str, tag_lower, before_script_index));
                }

                match self.tracked_tag {
                    TrackedTag::Script => {
                        let index = self.out.structure.scripts.len();
                        let kind_owned = self
                            .script_attrs
                            .has_type
                            .then(|| String::from_utf8_lossy(&self.script_attrs.type_val));
                        let kind = classify_script_type(kind_owned.as_deref());
                        let src = self
                            .script_attrs
                            .has_src
                            .then(|| bytes_to_box_str(&self.script_attrs.src));
                        let is_inline = src.is_none();

                        self.out.structure.scripts.push(ScriptDescriptor {
                            index: to_u32(index),
                            kind,
                            src,
                            defer: self.script_attrs.defer,
                            async_: self.script_attrs.async_,
                            nomodule: self.script_attrs.nomodule,
                            is_inline,
                            in_template: self.template_depth > 0,
                        });
                        self.out.script_bodies.push(None);
                        self.out.source_map.scripts.push(ScriptSpans {
                            tag_span: TextSpan::new(
                                to_u32(self.current_taglike_start),
                                to_u32(self.position),
                            ),
                            src_value_span: self.script_attrs.src_span,
                            type_value_span: self.script_attrs.type_span,
                            body_span: None,
                        });

                        self.open_script = Some(OpenScript {
                            index,
                            tag_start: self.current_taglike_start,
                            body_start: self.position,
                            is_inline,
                        });
                    }
                    TrackedTag::Base => {
                        if self.template_depth == 0
                            && self.out.structure.base_href.is_none()
                            && self.base_attrs.has_href
                        {
                            self.out.structure.base_href = Some(BaseHref {
                                value: bytes_to_box_str(&self.base_attrs.href),
                                before_script_index: to_u32(self.out.structure.scripts.len()),
                            });
                            self.out.source_map.base_href_span = self.base_attrs.href_span;
                        }
                    }
                    TrackedTag::Template => {
                        self.template_depth += 1;
                    }
                    TrackedTag::None => {}
                }

                naive_next_state(&self.last_start_tag)
            }
            Some(TagKind::End) => {
                if self.open_script.is_some() && self.tag_name.eq_ignore_ascii_case(b"script") {
                    self.finalize_open_script(self.current_taglike_start, self.position);
                } else if self.tag_name.eq_ignore_ascii_case(b"template") {
                    self.template_depth = self.template_depth.saturating_sub(1);
                }
                self.last_start_tag.clear();
                None
            }
            None => None,
        };

        self.tag_kind = None;
        self.tracked_tag = TrackedTag::None;
        self.tracked_attr = TrackedAttr::None;
        next_state
    }

    #[inline]
    fn emit_current_comment(&mut self) {}
    #[inline]
    fn emit_current_doctype(&mut self) {}
    #[inline]
    fn emit_current_processing_instruction(&mut self) {}
    #[inline]
    fn set_self_closing(&mut self) {}
    #[inline]
    fn set_force_quirks(&mut self) {}

    fn push_tag_name(&mut self, s: &[u8]) {
        if self.tag_kind.is_some() {
            self.tag_name.extend_from_slice(s);
        }
    }

    #[inline]
    fn push_comment(&mut self, _s: &[u8]) {}
    #[inline]
    fn push_doctype_name(&mut self, _s: &[u8]) {}
    #[inline]
    fn init_doctype(&mut self) {}
    #[inline]
    fn init_processing_instruction(&mut self) {}

    fn init_attribute(&mut self) {
        self.classify_current_tag();
        self.finish_current_attr();
        self.attr_value_start = self.position;
        self.attr_value_end = self.position;
        self.attr_value_had_bytes = false;
        self.attr_is_duplicate = false;
    }

    fn init_attribute_value(&mut self) {
        if !self.attr_name.is_empty() {
            self.classify_current_attr();
        }
        self.attr_value_start = self.position;
        self.attr_value_end = self.position;
        self.attr_value_had_bytes = false;
    }

    fn push_attribute_name(&mut self, s: &[u8]) {
        if matches!(self.tracked_tag, TrackedTag::Script | TrackedTag::Base)
            || (self.template_depth == 0 && self.tracked_tag != TrackedTag::Template)
        {
            self.attr_name.extend_from_slice(s);
        }
    }

    fn push_attribute_value(&mut self, s: &[u8]) {
        if !self.attr_name.is_empty() {
            self.classify_current_attr();
        }
        self.attr_value_end = self.position;
        self.attr_value_had_bytes = true;
        if self.attr_is_duplicate {
            return;
        }
        if self.tracked_attr == TrackedAttr::Id {
            self.id_val.extend_from_slice(s);
            return;
        }
        match (self.tracked_tag, self.tracked_attr) {
            (TrackedTag::Script, TrackedAttr::Src) => {
                self.script_attrs.src.extend_from_slice(s);
            }
            (TrackedTag::Script, TrackedAttr::Type) => {
                self.script_attrs.type_val.extend_from_slice(s);
            }
            (TrackedTag::Base, TrackedAttr::Href) => {
                self.base_attrs.href.extend_from_slice(s);
            }
            _ => {}
        }
    }

    #[inline]
    fn set_doctype_public_identifier(&mut self, _value: &[u8]) {}
    #[inline]
    fn set_doctype_system_identifier(&mut self, _value: &[u8]) {}
    #[inline]
    fn push_doctype_public_identifier(&mut self, _s: &[u8]) {}
    #[inline]
    fn push_doctype_system_identifier(&mut self, _s: &[u8]) {}
    #[inline]
    fn push_processing_instruction_target(&mut self, _value: &[u8]) {}
    #[inline]
    fn push_processing_instruction_data(&mut self, _value: &[u8]) {}

    #[inline]
    fn start_open_tag(&mut self) {
        self.current_taglike_start = self.position.saturating_sub(1);
    }

    fn current_is_appropriate_end_tag_token(&mut self) -> bool {
        !self.last_start_tag.is_empty()
            && self.tag_kind == Some(TagKind::End)
            && self.last_start_tag.eq_ignore_ascii_case(&self.tag_name)
    }

    #[inline]
    fn move_position(&mut self, offset: isize) {
        self.position = self.position.saturating_add_signed(offset);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn slice(s: &str, span: TextSpan) -> &str {
        &s[span.start as usize..span.end as usize]
    }

    #[test]
    fn classifies_script_types_per_whatwg() {
        let html = concat!(
            "<script>1</script>",
            "<script type=\"\">2</script>",
            "<script type=\"   \">3</script>",
            "<script type=\"text/javascript\">4</script>",
            "<script type=\"application/javascript\">5</script>",
            "<script TYPE=\"Text/JavaScript; charset=utf-8\">6</script>",
            "<script type=\"text/jscript\">7</script>",
            "<script type=\"module\">8</script>",
            "<script type=\"MODULE\">9</script>",
            "<script type=\"importmap\">{}</script>",
            "<script type=\"speculationrules\">{}</script>",
            "<script type=\"application/ld+json\">{}</script>",
            "<script type=\"text/template\"><p>hi</p></script>",
        );
        let parsed = parse_html(html);
        let kinds: Vec<ScriptKind> = parsed.structure.scripts.iter().map(|s| s.kind).collect();
        assert_eq!(
            kinds,
            vec![
                ScriptKind::Classic,
                ScriptKind::Classic,
                ScriptKind::Classic,
                ScriptKind::Classic,
                ScriptKind::Classic,
                ScriptKind::Classic,
                ScriptKind::Classic,
                ScriptKind::Module,
                ScriptKind::Module,
                ScriptKind::ImportMap,
                ScriptKind::SpeculationRules,
                ScriptKind::Data,
                ScriptKind::Data,
            ]
        );
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    }

    #[test]
    fn attributes_entities_spans_and_flags() {
        let html =
            r#"<script src="./a.js?x=1&amp;y=2" defer async nomodule type="module"></script>"#;
        let parsed = parse_html(html);
        assert_eq!(parsed.structure.scripts.len(), 1);
        let script = &parsed.structure.scripts[0];
        assert_eq!(script.kind, ScriptKind::Module);
        assert_eq!(script.src.as_deref(), Some("./a.js?x=1&y=2"));
        assert!(script.defer);
        assert!(script.async_);
        assert!(script.nomodule);
        assert!(!script.is_inline);
        assert!(!script.in_template);
        assert!(parsed.script_bodies[0].is_none());

        let spans = &parsed.source_map.scripts[0];
        assert_eq!(slice(html, spans.tag_span), html);
        assert_eq!(
            slice(html, spans.src_value_span.unwrap()),
            "./a.js?x=1&amp;y=2"
        );
        assert_eq!(slice(html, spans.type_value_span.unwrap()), "module");
        assert!(spans.body_span.is_none());
    }

    #[test]
    fn base_href_ordering_first_wins_and_template_ignored() {
        let html = concat!(
            "<template><base href=\"/ignored/\"></template>",
            "<base target=\"_blank\">",
            "<script type=\"importmap\">{}</script>",
            "<base href=\"/sub/?a=1&amp;b=2\">",
            "<base href=\"/later/\">",
        );
        let parsed = parse_html(html);
        let base = parsed.structure.base_href.as_ref().expect("base_href");
        assert_eq!(&*base.value, "/sub/?a=1&b=2");
        assert_eq!(base.before_script_index, 1);
        assert_eq!(
            slice(html, parsed.source_map.base_href_span.unwrap()),
            "/sub/?a=1&amp;b=2"
        );

        let before = "<base href=\"/root/\"><script>let x = 1;</script>";
        let parsed_before = parse_html(before);
        assert_eq!(
            parsed_before
                .structure
                .base_href
                .unwrap()
                .before_script_index,
            0
        );
    }

    #[test]
    fn template_nesting_tracks_in_template() {
        let html = concat!(
            "<template>",
            "<script>let a = 1;</script>",
            "<template><script>let b = 2;</script></template>",
            "<script>let c = 3;</script>",
            "</template>",
            "<script>let d = 4;</script>",
        );
        let parsed = parse_html(html);
        let flags: Vec<bool> = parsed
            .structure
            .scripts
            .iter()
            .map(|s| s.in_template)
            .collect();
        assert_eq!(flags, vec![true, true, true, false]);
    }

    #[test]
    fn comments_and_rawtext_style_do_not_emit_scripts() {
        let html = concat!(
            "<!-- <script>bad()</script> -->",
            "<style>.x { content: \"<script>fake()</script>\"; }</style>",
            "<script>const ok = 1;</script>",
        );
        let parsed = parse_html(html);
        assert_eq!(parsed.structure.scripts.len(), 1);
        assert_eq!(parsed.script_bodies[0].as_deref(), Some("const ok = 1;"));
    }

    #[test]
    fn double_escaped_script_data_state() {
        let body = "<!-- <script>const inside = 1;</script> -->\nconst after = 2;";
        let html = format!("<script>{body}</script>");
        let parsed = parse_html(&html);
        assert_eq!(parsed.structure.scripts.len(), 1);
        assert_eq!(parsed.script_bodies[0].as_deref(), Some(body));
        assert_eq!(
            slice(&html, parsed.source_map.scripts[0].body_span.unwrap()),
            body
        );
    }

    #[test]
    fn literal_nul_preserves_exact_byte_offsets() {
        let body = "const a = '\0'; const b = 2;";
        let html = format!("<div>hi</div><script>{body}</script>");
        let parsed = parse_html(&html);
        assert_eq!(parsed.structure.scripts.len(), 1);
        let body_span = parsed.source_map.scripts[0].body_span.unwrap();
        assert_eq!(slice(&html, body_span), body);
        assert_eq!(parsed.script_bodies[0].as_deref(), Some(body));
    }

    #[test]
    fn unclosed_script_and_unclosed_quote_recover_without_panicking() {
        let unclosed_script = "<p>x</p><script>const x = 1; x.";
        let parsed = parse_html(unclosed_script);
        assert_eq!(parsed.structure.scripts.len(), 1);
        assert_eq!(parsed.script_bodies[0].as_deref(), Some("const x = 1; x."));
        let body_span = parsed.source_map.scripts[0].body_span.unwrap();
        assert_eq!(slice(unclosed_script, body_span), "const x = 1; x.");
        assert!(!parsed.diagnostics.is_empty());

        let unclosed_quote = "<script src=\"./app";
        let parsed_quote = parse_html(unclosed_quote);
        assert!(parsed_quote.structure.scripts.is_empty());
        assert!(!parsed_quote.diagnostics.is_empty());
    }

    #[test]
    fn early_cutoff_on_surrounding_markup_edit() {
        let v1 = "<div>a</div><script type=\"module\">export const n = 1;</script>";
        let v2 = "<section class=\"x\">\n  <p>hello</p>\n</section><script type=\"module\">export const n = 1;</script>";
        let p1 = parse_html(v1);
        let p2 = parse_html(v2);

        assert_eq!(p1.structure, p2.structure);
        assert_eq!(p1.script_bodies, p2.script_bodies);
        assert_ne!(
            p1.source_map.scripts[0].body_span,
            p2.source_map.scripts[0].body_span
        );
        assert_eq!(
            slice(v1, p1.source_map.scripts[0].body_span.unwrap()),
            slice(v2, p2.source_map.scripts[0].body_span.unwrap())
        );
    }
}
