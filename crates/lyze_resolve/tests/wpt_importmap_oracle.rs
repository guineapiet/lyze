use std::path::PathBuf;

use lyze_db::{Durability, FileKind, RootDatabase};
use lyze_resolve::{document_import_map, resolve_importmap_specifier};
use url::Url;

fn build_map(html: &str) -> (lyze_resolve::DocumentImportMap, Url) {
    let mut db = RootDatabase::default();
    db.set_workspace_root(PathBuf::from("/proj"));
    let file = db.set_file(
        PathBuf::from("/proj/index.html"),
        FileKind::Html,
        html,
        Durability::LOW,
    );
    let doc_map = (*document_import_map(&db, file)).clone();
    let referrer = Url::parse("file:///proj/index.html").expect("valid referrer url");
    ((*doc_map).clone(), referrer)
}

#[test]
fn wpt_null_tombstone_blocks_shorter_prefix_fallback() {
    let html = r#"
<script type="importmap">
{
  "imports": {
    "pkg/": "./vendor/pkg/",
    "pkg/blocked/": null,
    "exact-blocked": null
  }
}
</script>
"#;
    let (doc_map, referrer) = build_map(html);
    assert_eq!(
        resolve_importmap_specifier(&doc_map.map, &referrer, "pkg/ok.mjs").map(|u| u.to_string()),
        Some("file:///proj/vendor/pkg/ok.mjs".to_string())
    );
    assert_eq!(
        resolve_importmap_specifier(&doc_map.map, &referrer, "pkg/blocked/secret.mjs"),
        None,
        "null tombstone must block fallback to shorter prefix pkg/"
    );
    assert_eq!(
        resolve_importmap_specifier(&doc_map.map, &referrer, "exact-blocked"),
        None,
        "exact null tombstone must block resolution"
    );
}

#[test]
fn wpt_prefix_backtracking_escape_is_rejected() {
    let html = r#"
<script type="importmap">
{
  "imports": {
    "pkg/": "https://example.com/vendor/pkg/"
  }
}
</script>
"#;
    let (doc_map, referrer) = build_map(html);
    assert_eq!(
        resolve_importmap_specifier(&doc_map.map, &referrer, "pkg/sub/a.mjs")
            .map(|u| u.to_string()),
        Some("https://example.com/vendor/pkg/sub/a.mjs".to_string())
    );
    assert_eq!(
        resolve_importmap_specifier(&doc_map.map, &referrer, "pkg/../outside.mjs"),
        None,
        "prefix resolution escaping target prefix via .. must be rejected"
    );
    assert_eq!(
        resolve_importmap_specifier(&doc_map.map, &referrer, "pkg/a/../../outside.mjs"),
        None,
        "nested prefix backtracking escape must be rejected"
    );
}

#[test]
fn wpt_scopes_longest_prefix_precedence_and_null_override() {
    let html = r#"
<script type="importmap">
{
  "imports": {
    "lib": "./v1/lib.mjs"
  },
  "scopes": {
    "/app/": {
      "lib": "./v2/lib.mjs"
    },
    "/app/legacy/": {
      "lib": "./legacy/lib.mjs"
    },
    "/app/blocked/": {
      "lib": null
    }
  }
}
</script>
"#;
    let (doc_map, root_ref) = build_map(html);
    let app_ref = Url::parse("file:///proj/app/main.mjs").unwrap();
    let legacy_ref = Url::parse("file:///proj/app/legacy/main.mjs").unwrap();
    let blocked_ref = Url::parse("file:///proj/app/blocked/main.mjs").unwrap();

    assert_eq!(
        resolve_importmap_specifier(&doc_map.map, &root_ref, "lib").map(|u| u.to_string()),
        Some("file:///proj/v1/lib.mjs".to_string())
    );
    assert_eq!(
        resolve_importmap_specifier(&doc_map.map, &app_ref, "lib").map(|u| u.to_string()),
        Some("file:///proj/v2/lib.mjs".to_string())
    );
    assert_eq!(
        resolve_importmap_specifier(&doc_map.map, &legacy_ref, "lib").map(|u| u.to_string()),
        Some("file:///proj/legacy/lib.mjs".to_string())
    );
    assert_eq!(
        resolve_importmap_specifier(&doc_map.map, &blocked_ref, "lib"),
        None,
        "scope null tombstone must override outer scope and imports"
    );
}

#[test]
fn wpt_base_href_ordering_before_and_after_importmap() {
    let html_before = r#"
<base href="/sub/">
<script type="importmap">
{ "imports": { "m": "./m.mjs" } }
</script>
"#;
    let (map_before, referrer) = build_map(html_before);
    assert_eq!(
        resolve_importmap_specifier(&map_before.map, &referrer, "m").map(|u| u.to_string()),
        Some("file:///proj/sub/m.mjs".to_string())
    );

    let html_after = r#"
<script type="importmap">
{ "imports": { "m": "./m.mjs" } }
</script>
<base href="/sub/">
"#;
    let (map_after, referrer) = build_map(html_after);
    assert_eq!(
        resolve_importmap_specifier(&map_after.map, &referrer, "m").map(|u| u.to_string()),
        Some("file:///proj/m.mjs".to_string())
    );
}

#[test]
fn wpt_multiple_import_maps_first_wins_merge() {
    let html = r#"
<script type="importmap">
{ "imports": { "a": "./a1.mjs", "b": "./b1.mjs" } }
</script>
<script type="importmap">
{ "imports": { "a": "./a2.mjs", "c": "./c2.mjs" } }
</script>
"#;
    let (doc_map, referrer) = build_map(html);
    assert_eq!(
        resolve_importmap_specifier(&doc_map.map, &referrer, "a").map(|u| u.to_string()),
        Some("file:///proj/a1.mjs".to_string())
    );
    assert_eq!(
        resolve_importmap_specifier(&doc_map.map, &referrer, "b").map(|u| u.to_string()),
        Some("file:///proj/b1.mjs".to_string())
    );
    assert_eq!(
        resolve_importmap_specifier(&doc_map.map, &referrer, "c").map(|u| u.to_string()),
        Some("file:///proj/c2.mjs".to_string())
    );
    assert!(
        doc_map
            .merge_warnings
            .iter()
            .any(|w| w.message.contains("shadowed")),
        "expected shadowed warning, got {:?}",
        doc_map.merge_warnings
    );
}

#[test]
fn wpt_post_module_importmap_is_rejected_and_ignored() {
    let html = r#"
<script type="importmap">
{ "imports": { "early": "./early.mjs" } }
</script>
<script type="module">import "early";</script>
<script type="importmap">
{ "imports": { "late": "./late.mjs" } }
</script>
"#;
    let (doc_map, referrer) = build_map(html);
    assert_eq!(
        resolve_importmap_specifier(&doc_map.map, &referrer, "early").map(|u| u.to_string()),
        Some("file:///proj/early.mjs".to_string())
    );
    assert_eq!(
        resolve_importmap_specifier(&doc_map.map, &referrer, "late"),
        None,
        "importmap after <script type=module> must NOT be merged"
    );
    assert!(
        doc_map
            .merge_warnings
            .iter()
            .any(|w| w.message.contains("after a module script")),
        "expected post-module warning, got {:?}",
        doc_map.merge_warnings
    );
}
