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
    let html = r#"<script src="./a.js?x=1&amp;y=2" defer async nomodule type="module"></script>"#;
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
