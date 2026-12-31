use std::path::{Path, PathBuf};

use lyze_db::{Durability, RootDatabase, normalize_path};
use lyze_resolve::{
    ResolutionResult, ResolveMode, document_import_map, resolve_html_script_src,
    resolve_importmap_specifier, resolve_specifier,
};
use url::Url;

#[test]
fn single_importmap_exact_prefix_scopes_and_longest_prefix_first() {
    let mut db = RootDatabase::new();
    db.set_workspace_root("/app");

    let html = db
        .set_file_from_path(
            "/app/index.html",
            r#"<script type="importmap">
{
  "imports": {
    "lit": "./vendor/lit.js",
    "pkg/": "./vendor/pkg/",
    "pkg/special/": "./vendor/special/"
  },
  "scopes": {
    "/feature/": {
      "lit": "./feature/lit-override.js"
    }
  }
}
</script>"#,
            Durability::LOW,
        )
        .unwrap();

    let lit = db
        .set_file_from_path(
            "/app/vendor/lit.js",
            "export const lit = 1;",
            Durability::LOW,
        )
        .unwrap();
    let pkg_a = db
        .set_file_from_path(
            "/app/vendor/pkg/a.js",
            "export const a = 1;",
            Durability::LOW,
        )
        .unwrap();
    let special_b = db
        .set_file_from_path(
            "/app/vendor/special/b.js",
            "export const b = 1;",
            Durability::LOW,
        )
        .unwrap();
    let override_lit = db
        .set_file_from_path(
            "/app/feature/lit-override.js",
            "export const lit = 2;",
            Durability::LOW,
        )
        .unwrap();
    let feature_mod = db
        .set_file_from_path("/app/feature/main.js", "import 'lit';", Durability::LOW)
        .unwrap();

    let doc_map = document_import_map(&db, html);
    assert!(doc_map.merge_warnings.is_empty());

    assert_eq!(
        resolve_specifier(&db, html, "lit", ResolveMode::Esm, Some(html)),
        ResolutionResult::LocalFile(lit.path(&db).clone())
    );
    assert_eq!(
        resolve_specifier(&db, html, "pkg/a.js", ResolveMode::Esm, Some(html)),
        ResolutionResult::LocalFile(pkg_a.path(&db).clone())
    );
    assert_eq!(
        resolve_specifier(&db, html, "pkg/special/b.js", ResolveMode::Esm, Some(html)),
        ResolutionResult::LocalFile(special_b.path(&db).clone())
    );
    assert_eq!(
        resolve_specifier(&db, feature_mod, "lit", ResolveMode::Esm, Some(html)),
        ResolutionResult::LocalFile(override_lit.path(&db).clone())
    );

    let root_referrer = Url::from_file_path("/app/index.html").unwrap();
    assert_eq!(
        resolve_importmap_specifier(&doc_map.map, &root_referrer, "pkg/special/x.js")
            .unwrap()
            .as_str(),
        "file:///app/vendor/special/x.js"
    );
}

#[test]
fn multiple_importmaps_first_wins_and_emits_merge_warning() {
    let mut db = RootDatabase::new();
    db.set_workspace_root("/app");

    let html = concat!(
        r#"<script type="importmap">{ "imports": { "lit": "./first.js" } }</script>"#,
        "\n",
        r#"<script type="importmap">{ "imports": { "lit": "./second.js", "extra": "./extra.js" } }</script>"#,
    );
    let html_file = db
        .set_file_from_path("/app/index.html", html, Durability::LOW)
        .unwrap();
    db.set_file_from_path("/app/first.js", "export const v = 1;", Durability::LOW);
    db.set_file_from_path("/app/second.js", "export const v = 2;", Durability::LOW);
    db.set_file_from_path("/app/extra.js", "export const e = 3;", Durability::LOW);

    let doc_map = document_import_map(&db, html_file);
    assert_eq!(doc_map.merge_warnings.len(), 1);
    let warn = &doc_map.merge_warnings[0];
    assert!(warn.message.contains("lit"));
    assert_eq!(
        &html[warn.span.start as usize..warn.span.end as usize],
        "\"lit\""
    );

    assert_eq!(
        resolve_specifier(&db, html_file, "lit", ResolveMode::Esm, Some(html_file)),
        ResolutionResult::LocalFile(PathBuf::from("/app/first.js"))
    );
    assert_eq!(
        resolve_specifier(&db, html_file, "extra", ResolveMode::Esm, Some(html_file)),
        ResolutionResult::LocalFile(PathBuf::from("/app/extra.js"))
    );
}

#[test]
fn base_href_before_vs_after_importmap() {
    let mut db = RootDatabase::new();
    db.set_workspace_root("/app");

    db.set_file_from_path("/app/sub/a.js", "export const a = 1;", Durability::LOW);
    db.set_file_from_path("/app/a.js", "export const a = 0;", Durability::LOW);

    let before = db
        .set_file_from_path(
            "/app/before.html",
            r#"<base href="/sub/"><script type="importmap">{ "imports": { "a": "./a.js" } }</script>"#,
            Durability::LOW,
        )
        .unwrap();
    assert_eq!(
        resolve_specifier(&db, before, "a", ResolveMode::Esm, Some(before)),
        ResolutionResult::LocalFile(PathBuf::from("/app/sub/a.js"))
    );

    let after = db
        .set_file_from_path(
            "/app/after.html",
            r#"<script type="importmap">{ "imports": { "a": "./a.js" } }</script><base href="/sub/">"#,
            Durability::LOW,
        )
        .unwrap();
    assert_eq!(
        resolve_specifier(&db, after, "a", ResolveMode::Esm, Some(after)),
        ResolutionResult::LocalFile(PathBuf::from("/app/a.js"))
    );
}

#[test]
fn query_hash_stripping_root_relative_and_external_urls() {
    let mut db = RootDatabase::new();
    db.set_workspace_root("/web");

    let html = db
        .set_file_from_path("/web/pages/index.html", "<html></html>", Durability::LOW)
        .unwrap();
    db.set_file_from_path("/web/pages/foo.js", "export const f = 1;", Durability::LOW);
    db.set_file_from_path(
        "/web/assets/app.js",
        "export const app = 1;",
        Durability::LOW,
    );

    assert_eq!(
        resolve_html_script_src(&db, html, "./foo.js?v=2#frag"),
        ResolutionResult::LocalFile(PathBuf::from("/web/pages/foo.js"))
    );
    assert_eq!(
        resolve_html_script_src(&db, html, "/assets/app.js?cache=bust"),
        ResolutionResult::LocalFile(PathBuf::from("/web/assets/app.js"))
    );
    assert_eq!(
        resolve_specifier(
            &db,
            html,
            "https://esm.sh/preact",
            ResolveMode::Esm,
            Some(html)
        ),
        ResolutionResult::ExternalUrl("https://esm.sh/preact".into())
    );
    assert_eq!(
        resolve_html_script_src(&db, html, "//cdn.example.com/lib.js"),
        ResolutionResult::ExternalUrl("//cdn.example.com/lib.js".into())
    );
    assert_eq!(
        resolve_specifier(&db, html, "unmapped-pkg", ResolveMode::Esm, Some(html)),
        ResolutionResult::Unresolved
    );
}

#[test]
fn html_importmap_propagates_to_external_module() {
    let mut db = RootDatabase::new();
    db.set_workspace_root("/site");

    let html = db
        .set_file_from_path(
            "/site/index.html",
            r#"<script type="importmap">{ "imports": { "ui": "./vendor/ui.js" } }</script><script type="module" src="./src/main.js"></script>"#,
            Durability::LOW,
        )
        .unwrap();
    let main_js = db
        .set_file_from_path(
            "/site/src/main.js",
            "import 'ui'; export const ready = true;",
            Durability::LOW,
        )
        .unwrap();
    db.set_file_from_path(
        "/site/vendor/ui.js",
        "export const button = 'ok';",
        Durability::LOW,
    );

    assert_eq!(
        resolve_specifier(&db, main_js, "ui", ResolveMode::Esm, Some(html)),
        ResolutionResult::LocalFile(PathBuf::from("/site/vendor/ui.js"))
    );
}

#[test]
fn in_memory_oxc_resolver_handles_relative_extensionless_and_package_exports() {
    let mut db = RootDatabase::new();
    db.set_workspace_root("/proj");

    let entry = db
        .set_file_from_path("/proj/src/index.js", "export {};", Durability::LOW)
        .unwrap();
    db.set_file_from_path("/proj/src/util.js", "export const u = 1;", Durability::LOW);
    db.set_virtual_file(
        "/proj/node_modules/my-pkg/package.json",
        r#"{
  "name": "my-pkg",
  "exports": {
    ".": {
      "import": "./dist/esm.js",
      "require": "./dist/cjs.cjs"
    }
  }
}"#,
    );
    db.set_file_from_path(
        "/proj/node_modules/my-pkg/dist/esm.js",
        "export const x = 1;",
        Durability::HIGH,
    );
    db.set_file_from_path(
        "/proj/node_modules/my-pkg/dist/cjs.cjs",
        "module.exports = { x: 1 };",
        Durability::HIGH,
    );

    assert_eq!(
        resolve_specifier(&db, entry, "./util.js", ResolveMode::Esm, None),
        ResolutionResult::LocalFile(PathBuf::from("/proj/src/util.js"))
    );
    assert_eq!(
        resolve_specifier(&db, entry, "./util", ResolveMode::Esm, None),
        ResolutionResult::LocalFile(PathBuf::from("/proj/src/util.js"))
    );
    assert_eq!(
        resolve_specifier(&db, entry, "my-pkg", ResolveMode::Esm, None),
        ResolutionResult::LocalFile(PathBuf::from("/proj/node_modules/my-pkg/dist/esm.js"))
    );
    assert_eq!(
        resolve_specifier(&db, entry, "my-pkg", ResolveMode::Cjs, None),
        ResolutionResult::LocalFile(PathBuf::from("/proj/node_modules/my-pkg/dist/cjs.cjs"))
    );
    assert_eq!(
        normalize_path(Path::new("/proj/src/./sub/../util.js")),
        PathBuf::from("/proj/src/util.js")
    );
}

#[test]
fn jsconfig_paths_auto_discovery_and_node_builtins() {
    let mut db = RootDatabase::new();
    db.set_workspace_root("/app");

    db.set_virtual_file(
        "/app/jsconfig.json",
        r#"{
  "compilerOptions": {
    "baseUrl": ".",
    "paths": {
      "@/*": ["src/*"]
    }
  }
}"#,
    );
    let entry = db
        .set_file_from_path("/app/src/main.js", "export {};", Durability::LOW)
        .unwrap();
    db.set_file_from_path(
        "/app/src/utils/u.js",
        "export const u = 1;",
        Durability::LOW,
    );

    assert_eq!(
        resolve_specifier(&db, entry, "@/utils/u.js", ResolveMode::Esm, None),
        ResolutionResult::LocalFile(PathBuf::from("/app/src/utils/u.js"))
    );
    assert_eq!(
        resolve_specifier(&db, entry, "node:fs", ResolveMode::Esm, None),
        ResolutionResult::NodeBuiltin("fs".into())
    );
    assert_eq!(
        resolve_specifier(&db, entry, "fs", ResolveMode::Esm, None),
        ResolutionResult::NodeBuiltin("fs".into())
    );
    assert_eq!(
        resolve_specifier(&db, entry, "fs/promises", ResolveMode::Esm, None),
        ResolutionResult::NodeBuiltin("fs/promises".into())
    );
    assert_eq!(
        resolve_specifier(&db, entry, "node:does_not_exist", ResolveMode::Esm, None),
        ResolutionResult::Unresolved
    );
    assert_eq!(
        resolve_specifier(&db, entry, "unknown-bare-pkg", ResolveMode::Esm, None),
        ResolutionResult::Unresolved
    );
}
