use std::path::PathBuf;
use std::sync::Arc;

use lyze_check::{CheckOptions, check_file_with_options};
use lyze_db::{Durability, FileKind, JsUnit, RootDatabase};
use lyze_hir::unit_hir;
use lyze_types::{InferOptions, TypeDiagCode, infer_unit};

fn infer_js(src: &str, strict: bool) -> lyze_types::UnitInferenceResult {
    let mut db = RootDatabase::new();
    let file = db.set_file(
        PathBuf::from("/test/phase_z4.js"),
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
fn z4a_inner_fn_push_and_map_empty_array_and_null_callback_slot() {
    let src = r#"
function parseNumbers() {
    const result = [];
    function newNumber(n) {
        result.push(n);
    }
    newNumber(1);
    newNumber(2);
    return result.map((x) => x + 1);
}

function buildGroups(keys) {
    const groups = new Map();
    for (const k of keys) {
        if (!groups.has(k)) {
            groups.set(k, []);
        }
        const list = groups.get(k);
        if (list) {
            list.push(42);
        }
    }
    return groups;
}

class Widget {
    constructor() {
        this.onChange = null;
    }
    notify() {
        if (this.onChange) {
            this.onChange(this);
        }
    }
}

export { parseNumbers, buildGroups, Widget };
"#;
    let res = infer_js(src, false);
    assert!(
        res.diagnostics.is_empty(),
        "inner fn push, Map.set(k, []), and null-init callback slot should have zero errors: {:?}",
        res.diagnostics
    );

    let strict_src = r#"
class WidgetStrict {
    constructor() {
        this.onChange = null;
    }
    notify() {
        if (this.onChange) {
            this.onChange(this);
        }
    }
}
"#;
    let strict_res = infer_js(strict_src, true);
    assert!(
        strict_res
            .diagnostics
            .iter()
            .any(|d| d.code == TypeDiagCode::NotCallable),
        "strict mode should still reject calling null-init callback slot: {:?}",
        strict_res.diagnostics
    );
}

#[test]
fn z4b_stdlib_nominal_expando_preserved_across_export() {
    let mut db = RootDatabase::new();
    let _helper = db.set_file(
        PathBuf::from("/test/z4b_dom.js"),
        FileKind::Js,
        Arc::from(
            r#"
export function createSlider() {
    const el = document.createElement("div");
    el._setValue = function(v) { return v + 1; };
    el._groupId = "main";
    return el;
}
"#,
        ),
        Durability::LOW,
    );
    let consumer = db.set_file(
        PathBuf::from("/test/z4b_use.js"),
        FileKind::Js,
        Arc::from(
            r#"
import { createSlider } from "./z4b_dom.js";
const slider = createSlider();
const next = slider._setValue(1);
const group = slider._groupId;
slider.appendChild(document.createElement("span"));
export { next, group };
"#,
        ),
        Durability::LOW,
    );
    let diags = check_file_with_options(&db, consumer, CheckOptions::default());
    assert!(
        diags.is_empty(),
        "expando properties on HTMLDivElement should survive cross-module export/import: {:?}",
        diags
    );

    let bare_consumer = db.set_file(
        PathBuf::from("/test/z4b_bare.js"),
        FileKind::Js,
        Arc::from(
            r#"
const bare = document.createElement("div");
export const bad = bare._setValue;
"#,
        ),
        Durability::LOW,
    );
    let bare_diags = check_file_with_options(&db, bare_consumer, CheckOptions::default());
    assert!(
        bare_diags.iter().any(|d| d.code == "property-not-found"),
        "canonical HTMLDivElement must not be polluted by expando from another module: {:?}",
        bare_diags
    );
}

#[test]
fn z4c_const_object_mutation_refresh_and_closed_literal_preserved() {
    let src = r#"
const SubData = { _mesh: null };
function setup(mesh) {
    SubData._mesh = mesh;
}
function readMesh() {
    return SubData._mesh;
}
export { setup, readMesh };
"#;
    let res = infer_js(src, false);
    assert!(
        res.diagnostics.is_empty(),
        "const object mutation refresh should not emit false errors: {:?}",
        res.diagnostics
    );

    let closed_src = r#"
const o = { count: 5 };
export const bad = o.missing;
"#;
    let closed_res = infer_js(closed_src, false);
    assert!(
        closed_res
            .diagnostics
            .iter()
            .any(|d| d.code == TypeDiagCode::PropertyNotFound),
        "unmutated closed object literal must still reject missing property: {:?}",
        closed_res.diagnostics
    );
}

#[test]
fn z4c_union_member_write_and_alias_writeback() {
    let src = r#"
class Exporter {
    constructor() {
        this.json = {};
    }
    writeBuffers() {
        const json = this.json;
        json.buffers = [];
        return this.json.buffers.length;
    }
}

/**
 * @param {boolean} flag
 */
function unionWrite(flag) {
    const data = flag ? { a: 1, data: null } : { b: 2, data: null };
    data.data = [1, 2, 3];
    return data.data.length;
}

export { Exporter, unionWrite };
"#;
    let res = infer_js(src, false);
    assert!(
        res.diagnostics.is_empty(),
        "alias writeback and union member write should succeed cleanly: {:?}",
        res.diagnostics
    );
}

#[test]
fn z4d_ternary_flag_implication_positive_and_negative() {
    let src = r#"
/**
 * @param {boolean} useColor
 */
function positive(useColor) {
    const vertex = useColor ? { r: 1, g: 0.5 } : null;
    if (useColor) {
        return vertex.r;
    }
    return 0;
}

/**
 * @param {boolean} useColor
 */
function negativePolarity(useColor) {
    const vertex = useColor ? { r: 1, g: 0.5 } : null;
    if (!useColor) {
        return vertex.r;
    }
    return 0;
}

export { positive, negativePolarity };
"#;
    let res = infer_js(src, false);
    let nullable_errs: Vec<_> = res
        .diagnostics
        .iter()
        .filter(|d| d.code == TypeDiagCode::NullableAccess)
        .collect();
    assert_eq!(
        nullable_errs.len(),
        1,
        "positive flag branch should narrow vertex non-null while !useColor must still flag NullableAccess: {:?}",
        res.diagnostics
    );
}

#[test]
fn z4e_global_access_path_narrowing_positive_and_negative() {
    let src = r#"
function getScriptSrc() {
    return document.currentScript ? document.currentScript.src : undefined;
}
function appendSafe() {
    if (document.body) {
        document.body.appendChild(document.createElement("div"));
    }
}
function unguarded() {
    return document.currentScript.src;
}
export { getScriptSrc, appendSafe, unguarded };
"#;
    let res = infer_js(src, false);
    let nullable_errs: Vec<_> = res
        .diagnostics
        .iter()
        .filter(|d| d.code == TypeDiagCode::NullableAccess)
        .collect();
    assert_eq!(
        nullable_errs.len(),
        1,
        "guarded document.currentScript / document.body should narrow cleanly while unguarded access must still error: {:?}",
        res.diagnostics
    );
}
