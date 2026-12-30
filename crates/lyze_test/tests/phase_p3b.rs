use std::path::PathBuf;
use std::sync::Arc;

use lyze_check::{CheckOptions, check_file_with_options};
use lyze_db::{Durability, FileKind, JsUnit, RootDatabase, Setter, SourceFile};
use lyze_types::{InferOptions, TypeDiagCode, infer_unit};

fn infer_js(src: &str, strict: bool) -> lyze_types::UnitInferenceResult {
    let db = RootDatabase::default();
    let file = SourceFile::builder(PathBuf::from("/test.js"), FileKind::Js, Arc::from(src))
        .durability(Durability::LOW)
        .new(&db);
    let hir = lyze_hir::unit_hir(&db, JsUnit::Standalone(file));
    let opts = InferOptions {
        strict,
        ..InferOptions::default()
    };
    infer_unit(&hir, &opts)
}

fn check_html(src: &str, strict: bool) -> Vec<(String, String)> {
    let db = RootDatabase::default();
    let file = SourceFile::builder(PathBuf::from("/index.html"), FileKind::Html, Arc::from(src))
        .durability(Durability::LOW)
        .new(&db);
    check_file_with_options(
        &db,
        file,
        CheckOptions {
            strict,
            ..CheckOptions::default()
        },
    )
    .into_iter()
    .map(|d| (d.code.to_string(), d.message))
    .collect()
}

#[test]
fn p3b_sync_setup_call_definite_outer_writes() {
    let init_below = infer_js(
        "class Camera { constructor() { this.fov = 45; } }
         class Scene { constructor() { this.children = []; } }
         let camera, scene;
         init();
         animate();
         function animate() {
           const f = camera.fov;
           const c = scene.children.length;
           return f + c;
         }
         function init() {
           camera = new Camera();
           scene = new Scene();
         }",
        false,
    );
    assert!(
        !init_below
            .diagnostics
            .iter()
            .any(|d| d.code == TypeDiagCode::NullableAccess),
        "unexpected nullable-access (init below animate): {:?}",
        init_below.diagnostics
    );
    let cam_ty = init_below
        .top_level_types
        .iter()
        .find(|(n, _)| n.as_ref() == "camera")
        .map(|(_, t)| t);
    assert!(
        !matches!(cam_ty, Some(lyze_types::ExportedTy::Union(_))),
        "expected camera to shed undefined, got: {cam_ty:?}"
    );

    let init_above = infer_js(
        "class Camera { constructor() { this.fov = 45; } }
         let camera;
         function init() {
           camera = new Camera();
         }
         function animate() {
           return camera.fov;
         }
         init();
         animate();",
        false,
    );
    assert!(
        !init_above
            .diagnostics
            .iter()
            .any(|d| d.code == TypeDiagCode::NullableAccess),
        "unexpected nullable-access (init above animate): {:?}",
        init_above.diagnostics
    );
}

#[test]
fn p3b_conditional_init_and_read_before_init_stay_sound() {
    let conditional = infer_js(
        "class Camera { constructor() { this.fov = 45; } }
         let camera;
         function init(flag) {
           if (flag) {
             camera = new Camera();
           }
         }
         init(true);
         camera.fov;",
        false,
    );
    assert!(
        conditional
            .diagnostics
            .iter()
            .any(|d| d.code == TypeDiagCode::NullableAccess),
        "expected nullable-access for conditional init: {:?}",
        conditional.diagnostics
    );

    let before_init = infer_js(
        "class Camera { constructor() { this.fov = 45; } }
         let camera;
         function init() {
           camera = new Camera();
         }
         camera.fov;
         init();",
        false,
    );
    assert!(
        before_init
            .diagnostics
            .iter()
            .any(|d| d.code == TypeDiagCode::NullableAccess),
        "expected nullable-access for read before init: {:?}",
        before_init.diagnostics
    );
}

#[test]
fn p3b_class_null_placeholder_lifecycle() {
    let src = "class Foo { draw() { return 1; } }
               class Renderer {
                 constructor() {
                   this.ctx = null;
                 }
                 init() {
                   this.ctx = new Foo();
                 }
               }
               const r = new Renderer();
               r.ctx.draw();";

    let default_res = infer_js(src, false);
    assert!(
        default_res.diagnostics.is_empty(),
        "expected 0 errors in default mode for unannotated null placeholder: {:?}",
        default_res.diagnostics
    );

    let strict_res = infer_js(src, true);
    assert!(
        strict_res
            .diagnostics
            .iter()
            .any(|d| d.code == TypeDiagCode::NullableAccess),
        "expected nullable-access in strict mode for null placeholder: {:?}",
        strict_res.diagnostics
    );
}

#[test]
fn p3b_html_option_a_element_ids_and_template_exclusion() {
    let html = r#"<!doctype html>
<html>
<body>
  <video id="video"></video>
  <input id="filterInput" />
  <template><div id="tpl"></div></template>
  <script type="module">
    const v = document.getElementById("video");
    v.play();
    const inp = document.getElementById("filterInput");
    console.log(inp.value);
    const bad = document.getElementById("typo");
    console.log(bad.textContent);
    const tpl = document.getElementById("tpl");
    console.log(tpl.textContent);
  </script>
</body>
</html>"#;

    let default_diags = check_html(html, false);
    let default_nulls: Vec<_> = default_diags
        .iter()
        .filter(|(c, _)| c == "nullable-access")
        .collect();
    assert_eq!(
        default_nulls.len(),
        2,
        "expected exactly 2 nullable-access (typo + template) in default mode, got: {default_diags:?}"
    );

    let strict_diags = check_html(html, true);
    let strict_nulls: Vec<_> = strict_diags
        .iter()
        .filter(|(c, _)| c == "nullable-access")
        .collect();
    assert_eq!(
        strict_nulls.len(),
        4,
        "expected 4 nullable-access in strict mode, got: {strict_diags:?}"
    );
}

#[test]
fn p3b_html_early_cutoff_on_non_id_markup_edit() {
    let mut db = RootDatabase::default();
    let v1 = "<html><body><p>hello</p><script>const x = 1; console.log(x);</script></body></html>";
    let v2 = "<html><body><p>hello world changed markup!</p><script>const x = 1; console.log(x);</script></body></html>";
    let file = SourceFile::builder(
        PathBuf::from("/cutoff.html"),
        FileKind::Html,
        Arc::from(v1),
    )
    .durability(Durability::LOW)
    .new(&db);

    let s1 = lyze_hir::html_structure(&db, file).clone();
    file.set_text(&mut db).to(Arc::from(v2));
    let s2 = lyze_hir::html_structure(&db, file).clone();
    assert_eq!(s1, s2, "non-id markup edit must keep HtmlStructure equal");
    assert_eq!(s1.element_ids, s2.element_ids);
}
