use std::path::PathBuf;
use std::sync::Arc;

use lyze_check::{CheckOptions, check_file_with_options, hydrate_reachable_dependencies};
use lyze_db::{Durability, FileKind, JsUnit, RootDatabase};
use lyze_hir::unit_hir;
use lyze_types::{InferOptions, infer_unit};

fn infer_js(src: &str, strict: bool) -> lyze_types::UnitInferenceResult {
    let mut db = RootDatabase::new();
    let file = db.set_file(
        PathBuf::from("/test/phase_r6.js"),
        FileKind::Js,
        Arc::from(src),
        Durability::LOW,
    );
    let hir = unit_hir(&db, JsUnit::Standalone(file));
    let opts = InferOptions {
        strict,
        ..InferOptions::default()
    };
    infer_unit(&hir, &opts)
}

#[test]
fn r6_canonical_nominal_lookup_vector3_and_object3d() {
    let src = r#"
class Vector3 {
  constructor() {
    this.x = 0;
    this.y = 0;
    this.z = 0;
  }
  getX() {
    return this.x;
  }
}

class Object3D {
  constructor() {
    this.position = new Vector3();
  }
  readPosX() {
    return this.position.x;
  }
}

export function check(o) {
  const obj = new Object3D();
  const px = obj.position.x;
  return px + obj.readPosX();
}
"#;
    let res = infer_js(src, false);
    assert!(
        res.diagnostics.is_empty(),
        "unexpected diagnostics: {:?}",
        res.diagnostics
    );
    let has_number = res.binding_types.iter().any(|&tid| {
        let d = res.store.display(tid);
        d == "number" || d == "1" || d.starts_with("number")
    });
    assert!(
        has_number,
        "expected concrete number binding type, got: {:?}",
        res.binding_types
            .iter()
            .map(|&t| res.store.display(t))
            .collect::<Vec<_>>()
    );
    let has_vector3 = res
        .expr_types
        .iter()
        .any(|&tid| res.store.display(tid).contains("Vector3"));
    assert!(has_vector3, "expected Vector3 nominal instance type");
}

#[test]
fn r6_imported_ancestor_node_shadows_dom_node_in_jsdoc() {
    let base_src = r#"
export class Node {
  constructor() {
    this.isNode = true;
  }
  build() {
    return "built";
  }
  mul(other) {
    return other;
  }
}

export class UniformNode extends Node {
  constructor(value = 0) {
    super();
    this.value = value;
  }
}
"#;
    let consumer_src = r#"
import { UniformNode } from "./nodes.js";

/**
 * @param {Node} n
 */
export function useNode(n) {
  const a = n.build();
  const b = n.mul(2);
  return { a, b };
}

export const u = new UniformNode(1);
"#;
    let mut db = RootDatabase::new();
    db.set_file(
        PathBuf::from("/test/r6/nodes.js"),
        FileKind::Js,
        Arc::from(base_src),
        Durability::HIGH,
    );
    let consumer = db.set_file(
        PathBuf::from("/test/r6/consumer.js"),
        FileKind::Js,
        Arc::from(consumer_src),
        Durability::LOW,
    );
    let diags = check_file_with_options(&db, consumer, CheckOptions::default());
    assert!(
        diags.is_empty(),
        "expected no diagnostics for imported ancestor Node, got: {diags:?}"
    );
}

#[test]
fn r6_html_template_self_id_registered_children_excluded() {
    let html = r#"<!doctype html>
<html>
<body>
  <template id="tpl"><div><span id="inner"></span></div></template>
  <script type="module">
    const t = document.getElementById("tpl");
    const i = document.getElementById("inner");
    t.content;
    console.log(t, i);
  </script>
</body>
</html>"#;
    let mut db = RootDatabase::new();
    let file = db.set_file(
        PathBuf::from("/test/r6_tpl.html"),
        FileKind::Html,
        Arc::from(html),
        Durability::LOW,
    );
    let structure = lyze_hir::html_structure(&db, file);
    assert!(
        structure
            .element_ids
            .iter()
            .any(|(id, tag, _)| id.as_ref() == "tpl" && tag.as_ref() == "template"),
        "expected <template id=tpl> to be registered, got: {:?}",
        structure.element_ids
    );
    assert!(
        !structure
            .element_ids
            .iter()
            .any(|(id, _, _)| id.as_ref() == "inner"),
        "expected <span id=inner> inside template to be excluded, got: {:?}",
        structure.element_ids
    );

    let units = lyze_check::infer_file_units(&db, file, CheckOptions::default());
    let u = &units[0];
    let t_ty = u
        .hir
        .bindings
        .iter()
        .enumerate()
        .find(|(_, b)| b.name.as_ref() == "t")
        .map(|(idx, _)| u.inference.store.display(u.inference.binding_types[idx]))
        .unwrap_or_default();
    let i_ty = u
        .hir
        .bindings
        .iter()
        .enumerate()
        .find(|(_, b)| b.name.as_ref() == "i")
        .map(|(idx, _)| u.inference.store.display(u.inference.binding_types[idx]))
        .unwrap_or_default();
    assert_eq!(t_ty, "HTMLTemplateElement", "got t_ty={t_ty}");
    assert_eq!(i_ty, "HTMLElement | null", "got i_ty={i_ty}");
}

#[test]
fn r6_window_global_guard_suppresses_unresolved_reference() {
    let src = r#"
if (window.CustomGlobal) {
  CustomGlobal.run();
}
if (globalThis.OtherGlobal !== undefined) {
  OtherGlobal.init();
}
"#;
    let mut db = RootDatabase::new();
    let file = db.set_file(
        PathBuf::from("/test/r6_guard.js"),
        FileKind::Js,
        Arc::from(src),
        Durability::LOW,
    );
    let diags = check_file_with_options(&db, file, CheckOptions::default());
    let unresolved: Vec<_> = diags
        .iter()
        .filter(|d| d.code == "unresolved-reference")
        .collect();
    assert!(
        unresolved.is_empty(),
        "expected no unresolved-reference inside window/globalThis guard, got: {unresolved:?}"
    );
}

#[test]
fn r6_stdlib_and_primitives_completions() {
    let src = r#"
export function check(/** @type {XRWebGLBinding} */ binding, /** @type {GPURenderBundleEncoder} */ encoder) {
  const s = process.stdin;
  const c = "".charCodeAt();
  const j = JSON.stringify({}, null, null);
  clearTimeout(null);
  const f = [1, 2, 3].fill();
  const p = binding.nativeProjectionScaleFactor;
  encoder.finish();
  return { s, c, j, f, p };
}
"#;
    let res = infer_js(src, false);
    assert!(
        res.diagnostics.is_empty(),
        "unexpected diagnostics: {:?}",
        res.diagnostics
    );
}

#[test]
fn r6_shared_hydrate_reachable_dependencies_over_512kb() {
    let tmp = std::env::temp_dir().join(format!("lyze_r6_dep_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(&tmp).expect("create temp dir");

    let mut big_dep = String::from("export const BIG_VALUE = 123;\n");
    while big_dep.len() < 600 * 1024 {
        big_dep.push_str("const _pad = 0;\n");
    }
    let dep_path = tmp.join("big_dep.js");
    std::fs::write(&dep_path, &big_dep).expect("write big_dep.js");

    let entry_src = "import { BIG_VALUE } from './big_dep.js';\nexport const x = BIG_VALUE + 1;\n";
    let entry_path = tmp.join("entry.js");
    std::fs::write(&entry_path, entry_src).expect("write entry.js");

    let mut db = RootDatabase::new();
    let entry = db.set_file(
        entry_path,
        FileKind::Js,
        Arc::from(entry_src),
        Durability::LOW,
    );
    hydrate_reachable_dependencies(&mut db, &[entry]);

    assert!(
        db.file_for_path(&dep_path).is_some(),
        "expected >512 KB dependency to be hydrated by shared hydrate_reachable_dependencies"
    );
    let diags = check_file_with_options(&db, entry, CheckOptions::default());
    assert!(diags.is_empty(), "unexpected diagnostics: {diags:?}");

    let _ = std::fs::remove_dir_all(&tmp);
}
