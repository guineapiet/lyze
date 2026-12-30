use super::*;

fn slice(s: &str, span: TextSpan) -> &str {
    &s[span.start as usize..span.end as usize]
}

#[test]
fn parses_valid_full_importmap_with_exact_spans() {
    let json = r#"{
  "imports": {
    "lit": "https://esm.sh/lit@3",
    "pkg/": "./vendor/pkg/"
  },
  "scopes": {
    "/app/": {
      "lit": "./local/lit.js"
    }
  },
  "integrity": {
    "./local/lit.js": "sha384-abc123"
  }
}"#;
    let result = parse_importmap(json);
    assert!(result.diagnostics.is_empty(), "{:?}", result.diagnostics);

    assert_eq!(result.data.imports.len(), 2);
    assert_eq!(&*result.data.imports[0].0, "lit");
    assert_eq!(&*result.data.imports[0].1, "https://esm.sh/lit@3");
    assert_eq!(&*result.data.imports[1].0, "pkg/");
    assert_eq!(&*result.data.imports[1].1, "./vendor/pkg/");

    assert_eq!(slice(json, result.source_map.import_spans[0].0), "\"lit\"");
    assert_eq!(
        slice(json, result.source_map.import_spans[0].1),
        "\"https://esm.sh/lit@3\""
    );
    assert_eq!(slice(json, result.source_map.import_spans[1].0), "\"pkg/\"");
    assert_eq!(
        slice(json, result.source_map.import_spans[1].1),
        "\"./vendor/pkg/\""
    );

    assert_eq!(result.data.scopes.len(), 1);
    assert_eq!(&*result.data.scopes[0].0, "/app/");
    assert_eq!(result.data.scopes[0].1.len(), 1);
    assert_eq!(&*result.data.scopes[0].1[0].0, "lit");
    assert_eq!(&*result.data.scopes[0].1[0].1, "./local/lit.js");

    assert_eq!(slice(json, result.source_map.scope_spans[0].0), "\"/app/\"");
    assert_eq!(
        slice(json, result.source_map.scope_spans[0].1[0].0),
        "\"lit\""
    );
    assert_eq!(
        slice(json, result.source_map.scope_spans[0].1[0].1),
        "\"./local/lit.js\""
    );

    assert_eq!(result.data.integrity.len(), 1);
    assert_eq!(&*result.data.integrity[0].0, "./local/lit.js");
    assert_eq!(&*result.data.integrity[0].1, "sha384-abc123");
    assert_eq!(
        slice(json, result.source_map.integrity_spans[0].0),
        "\"./local/lit.js\""
    );
    assert_eq!(
        slice(json, result.source_map.integrity_spans[0].1),
        "\"sha384-abc123\""
    );
}

#[test]
fn decodes_json_escapes_and_surrogate_pairs() {
    let json = r#"{"imports":{"a\nb\/c\"d\\e\t\b\f":"./\u0061\uD83D\uDE00.js"}}"#;
    let result = parse_importmap(json);
    assert!(result.diagnostics.is_empty(), "{:?}", result.diagnostics);
    assert_eq!(&*result.data.imports[0].0, "a\nb/c\"d\\e\t\u{0008}\u{000C}");
    assert_eq!(&*result.data.imports[0].1, "./a\u{1F600}.js");
}

#[test]
fn invalid_and_truncated_json_emit_errors_without_panicking() {
    let cases = [
        "",
        "{ \"imports\": { \"a\": \"./a.js",
        "{ \"imports\": { \"a\": \"./a.js\" \"b\": \"./b.js\" } }",
        "{ \"imports\": { \"a\": \"./a.js\", } }",
        "{ \"imports\": {} } trailing",
        "{\"imports\": {\"a\": \"\\u12\"}}",
        "{\"imports\": {\"a\": 01}}",
        "{\"imports\": true}",
    ];
    for input in cases {
        let result = parse_importmap(input);
        assert!(
            result
                .diagnostics
                .iter()
                .any(|d| d.severity == ImportMapDiagnosticSeverity::Error),
            "expected error for input: {input:?}, got {:?}",
            result.diagnostics
        );
    }
}

#[test]
fn deeply_nested_brackets_hit_depth_cap_gracefully() {
    let nested_arrays = "[".repeat(200) + &"]".repeat(200);
    let result = parse_importmap(&nested_arrays);
    assert!(
        result
            .diagnostics
            .iter()
            .any(|d| d.severity == ImportMapDiagnosticSeverity::Error)
    );

    let nested_objects = "{\"a\":".repeat(200) + "1" + &"}".repeat(200);
    let result_obj = parse_importmap(&nested_objects);
    assert!(
        result_obj
            .diagnostics
            .iter()
            .any(|d| d.severity == ImportMapDiagnosticSeverity::Error)
    );
}

#[test]
fn rejects_non_object_root_and_top_level_sections() {
    for root in ["[]", "\"str\"", "42", "null", "true"] {
        let result = parse_importmap(root);
        assert_eq!(
            result.diagnostics.len(),
            1,
            "{root}: {:?}",
            result.diagnostics
        );
        assert_eq!(
            result.diagnostics[0].severity,
            ImportMapDiagnosticSeverity::Error
        );
        assert_eq!(slice(root, result.diagnostics[0].span), root);
    }

    let sections = r#"{"imports":[],"scopes":"bad","integrity":123}"#;
    let result = parse_importmap(sections);
    assert_eq!(result.diagnostics.len(), 3, "{:?}", result.diagnostics);
    assert!(
        result
            .diagnostics
            .iter()
            .all(|d| d.severity == ImportMapDiagnosticSeverity::Error)
    );
    assert_eq!(slice(sections, result.diagnostics[0].span), "[]");
    assert_eq!(slice(sections, result.diagnostics[1].span), "\"bad\"");
    assert_eq!(slice(sections, result.diagnostics[2].span), "123");
}

#[test]
fn warns_and_skips_trailing_slash_mismatch_and_empty_key() {
    let json = r#"{"imports":{"pkg/":"./vendor/pkg","":"./empty.js","ok":"./ok.js","bad":123}}"#;
    let result = parse_importmap(json);

    assert_eq!(result.data.imports.len(), 1);
    assert_eq!(&*result.data.imports[0].0, "ok");
    assert_eq!(&*result.data.imports[0].1, "./ok.js");

    assert_eq!(result.diagnostics.len(), 3, "{:?}", result.diagnostics);
    assert!(
        result
            .diagnostics
            .iter()
            .all(|d| d.severity == ImportMapDiagnosticSeverity::Warning)
    );
    assert_eq!(slice(json, result.diagnostics[0].span), "\"./vendor/pkg\"");
    assert_eq!(slice(json, result.diagnostics[1].span), "\"\"");
    assert_eq!(slice(json, result.diagnostics[2].span), "123");
}

#[test]
fn warns_on_non_url_like_scope_keys_and_accepts_valid_prefixes() {
    let json = r#"{"scopes":{"bare-scope":{},"./rel/":{},"../up/":{},"https://cdn.example/":{},"file:///x/":{}}}"#;
    let result = parse_importmap(json);
    assert_eq!(result.diagnostics.len(), 1, "{:?}", result.diagnostics);
    assert_eq!(
        result.diagnostics[0].severity,
        ImportMapDiagnosticSeverity::Warning
    );
    assert_eq!(slice(json, result.diagnostics[0].span), "\"bare-scope\"");
}

#[test]
fn warns_on_duplicate_keys_and_unknown_top_level_keys() {
    let json = r#"{"imports":{"lit":"./a.js","lit":"./b.js"},"extra":{"nested":[1,2,3]}}"#;
    let result = parse_importmap(json);
    assert_eq!(result.diagnostics.len(), 2, "{:?}", result.diagnostics);
    assert!(
        result
            .diagnostics
            .iter()
            .all(|d| d.severity == ImportMapDiagnosticSeverity::Warning)
    );
    assert_eq!(slice(json, result.diagnostics[0].span), "\"lit\"");
    assert_eq!(result.diagnostics[0].span.start, 27);
    assert_eq!(slice(json, result.diagnostics[1].span), "\"extra\"");
}

#[test]
fn diagnostic_offset_by_shifts_span() {
    let diag = ImportMapDiagnostic {
        severity: ImportMapDiagnosticSeverity::Warning,
        message: "msg".to_string(),
        span: TextSpan::new(2, 7),
    };
    let shifted = diag.offset_by(10);
    assert_eq!(shifted.span, TextSpan::new(12, 17));
    assert_eq!(shifted.severity, ImportMapDiagnosticSeverity::Warning);
    assert_eq!(shifted.message, "msg");
}

#[test]
fn reformatting_whitespace_preserves_importmap_data_for_early_cutoff() {
    let compact = r#"{"imports":{"lit":"./lit.js","pkg/":"./pkg/"},"scopes":{"/app/":{"lit":"./app-lit.js"}},"integrity":{"./lit.js":"sha256-xyz"}}"#;
    let formatted = r#"{
    "imports": {
        "lit":   "./lit.js",
        "pkg/":  "./pkg/"
    },
    "scopes": {
        "/app/": {
            "lit": "./app-lit.js"
        }
    },
    "integrity": {
        "./lit.js": "sha256-xyz"
    }
}"#;
    let a = parse_importmap(compact);
    let b = parse_importmap(formatted);
    assert!(a.diagnostics.is_empty());
    assert!(b.diagnostics.is_empty());
    assert_eq!(a.data, b.data);
    assert_ne!(a.source_map, b.source_map);
}
