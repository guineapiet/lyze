use std::path::PathBuf;
use std::sync::Arc;

use lyze_check::{CheckOptions, Severity, check_file_with_options};
use lyze_db::{Durability, FileKind, JsUnit, RootDatabase, SourceFile};
use lyze_hir::unit_hir;
use lyze_types::{InferOptions, TypeDiagCode, UnitInferenceResult, infer_unit};

fn infer_js(src: &str, opts: InferOptions) -> UnitInferenceResult {
    let db = RootDatabase::default();
    let file = SourceFile::builder(PathBuf::from("/test.js"), FileKind::Js, Arc::from(src))
        .durability(Durability::LOW)
        .new(&db);
    let hir = unit_hir(&db, JsUnit::Standalone(file));
    infer_unit(&hir, &opts)
}

fn check_js(src: &str, strict: bool) -> Vec<lyze_check::Diagnostic> {
    let db = RootDatabase::default();
    let file = SourceFile::builder(PathBuf::from("/test.js"), FileKind::Js, Arc::from(src))
        .durability(Durability::LOW)
        .new(&db);
    check_file_with_options(
        &db,
        file,
        CheckOptions {
            strict,
            verify_invariants: false,
            ..Default::default()
        },
    )
}

#[test]
fn p2_two_phase_class_self_calls_and_return_this() {
    let res = infer_js(
        "class Builder {\n  constructor(x) { this.x = x; }\n  setX(v) { this.x = v; return this; }\n  build() { return this.helper(); }\n  helper() { return this.x; }\n  clone() { return new Builder(this.x); }\n}\nconst b = new Builder(1).setX(2);\nconst v = b.build();\nconst c = b.clone().helper();\n",
        InferOptions::default(),
    );
    assert!(
        res.diagnostics.is_empty(),
        "expected no diagnostics for two-phase class methods, got: {:?}",
        res.diagnostics
    );
}

#[test]
fn p2_cross_module_class_inheritance() {
    let dir = std::env::temp_dir().join("lyze_p2_cross_module_test");
    let _ = std::fs::create_dir_all(&dir);
    let base_path = dir.join("base.js");
    let sub_path = dir.join("sub.js");
    let base_src =
        "export class Base {\n  constructor(x) { this.x = x; }\n  getX() { return this.x; }\n}\n";
    let sub_src = "import { Base } from './base.js';\nexport class Sub extends Base {\n  constructor(x, y) { super(x); this.y = y; }\n  sum() { return this.getX() + this.y; }\n}\nconst s = new Sub(1, 2);\nconst total = s.sum();\n";
    std::fs::write(&base_path, base_src).expect("write base.js");
    std::fs::write(&sub_path, sub_src).expect("write sub.js");

    let db = RootDatabase::default();
    let _base = SourceFile::builder(base_path, FileKind::Js, Arc::from(base_src))
        .durability(Durability::LOW)
        .new(&db);
    let sub = SourceFile::builder(sub_path, FileKind::Js, Arc::from(sub_src))
        .durability(Durability::LOW)
        .new(&db);
    let diags = check_file_with_options(&db, sub, CheckOptions::default());
    let _ = std::fs::remove_dir_all(&dir);
    let errs: Vec<_> = diags
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .collect();
    assert!(
        errs.is_empty(),
        "expected no errors for cross-module inheritance, got: {:?}",
        errs
    );
}

#[test]
fn p2_es5_constructor_prototype_and_static() {
    let res = infer_js(
        "function Foo(x) { this.x = x; }\nFoo.prototype.getX = function() { return this.x; };\nObject.assign(Foo.prototype, { doubleX() { return this.getX() * 2; } });\nFoo.version = 1;\nconst f = new Foo(10);\nconst a = f.getX();\nconst b = f.doubleX();\nconst v = Foo.version;\n",
        InferOptions::default(),
    );
    assert!(
        res.diagnostics.is_empty(),
        "expected no diagnostics for ES5 constructor + prototype + static, got: {:?}",
        res.diagnostics
    );
}

#[test]
fn p2_object_literal_sibling_methods() {
    let res = infer_js(
        "const svc = {\n  value: 1,\n  inc() { return this.get() + 1; },\n  get() { return this.value; },\n};\nconst n = svc.inc();\n",
        InferOptions::default(),
    );
    assert!(
        res.diagnostics.is_empty(),
        "expected no diagnostics for sibling method calls on object literal, got: {:?}",
        res.diagnostics
    );
}

#[test]
fn p2_const_and_import_reassign_variants() {
    let direct = infer_js("const a = 1;\na = 2;\n", InferOptions::default());
    assert!(
        direct
            .diagnostics
            .iter()
            .any(|d| d.code == TypeDiagCode::ConstReassign)
    );

    let inc = infer_js(
        "for (const i = 0; i < 3; i++) {}\n",
        InferOptions::default(),
    );
    assert!(
        inc.diagnostics
            .iter()
            .any(|d| d.code == TypeDiagCode::ConstReassign)
    );

    let destruct = infer_js("const x = 1;\n[x] = [2];\n", InferOptions::default());
    assert!(
        destruct
            .diagnostics
            .iter()
            .any(|d| d.code == TypeDiagCode::ConstReassign)
    );

    let for_of = infer_js(
        "const item = 0;\nfor (item of [1, 2, 3]) {}\n",
        InferOptions::default(),
    );
    assert!(
        for_of
            .diagnostics
            .iter()
            .any(|d| d.code == TypeDiagCode::ConstReassign)
    );

    let for_of_decl = infer_js(
        "for (const item of [1, 2, 3]) {}\n",
        InferOptions::default(),
    );
    assert!(
        !for_of_decl
            .diagnostics
            .iter()
            .any(|d| d.code == TypeDiagCode::ConstReassign)
    );
}

#[test]
fn p2_readonly_and_enum_and_subclass_override() {
    let ro_err = infer_js(
        "class Defaults {\n  constructor() {\n    /** @readonly */\n    this.timeout = 1000;\n  }\n}\nconst d = new Defaults();\nd.timeout = 5000;\n",
        InferOptions::default(),
    );
    assert!(
        ro_err
            .diagnostics
            .iter()
            .any(|d| d.code == TypeDiagCode::ReadonlyAssign),
        "expected ReadonlyAssign on external mutation, got: {:?}",
        ro_err.diagnostics
    );

    let enum_err = infer_js(
        "/** @enum {number} */\nconst HttpStatus = { OK: 200, NOT_FOUND: 404 };\nHttpStatus.OK = 201;\n",
        InferOptions::default(),
    );
    assert!(
        enum_err
            .diagnostics
            .iter()
            .any(|d| d.code == TypeDiagCode::ReadonlyAssign),
        "expected ReadonlyAssign on @enum mutation, got: {:?}",
        enum_err.diagnostics
    );

    let sub_ok = infer_js(
        "class Object3D {\n  constructor() {\n    /** @readonly */\n    this.isObject3D = true;\n  }\n}\nclass Mesh extends Object3D {\n  constructor() {\n    super();\n    this.isObject3D = false;\n  }\n}\n",
        InferOptions::default(),
    );
    assert!(
        !sub_ok
            .diagnostics
            .iter()
            .any(|d| d.code == TypeDiagCode::ReadonlyAssign),
        "subclass constructor override of @readonly should be allowed, got: {:?}",
        sub_ok.diagnostics
    );
}

#[test]
fn p2_super_before_this_direct_and_conditional() {
    let direct = infer_js(
        "class Base { constructor(m) { this.m = m; } }\nclass Sub extends Base {\n  constructor(c, m) {\n    this.c = c;\n    super(m);\n  }\n}\n",
        InferOptions::default(),
    );
    assert!(
        direct
            .diagnostics
            .iter()
            .any(|d| d.code == TypeDiagCode::SuperBeforeThis),
        "expected SuperBeforeThis when this precedes super(), got: {:?}",
        direct.diagnostics
    );

    let cond = infer_js(
        "class Base { constructor(m) { this.m = m; } }\nclass Sub extends Base {\n  constructor(flag, m) {\n    if (flag) { super(m); }\n    this.x = 1;\n  }\n}\n",
        InferOptions::default(),
    );
    assert!(
        cond.diagnostics
            .iter()
            .any(|d| d.code == TypeDiagCode::SuperBeforeThis),
        "expected SuperBeforeThis on conditional super(), got: {:?}",
        cond.diagnostics
    );

    let ok = infer_js(
        "class Base { constructor(m) { this.m = m; } }\nclass Sub extends Base {\n  constructor(c, m) {\n    super(m);\n    this.c = c;\n  }\n}\n",
        InferOptions::default(),
    );
    assert!(
        !ok.diagnostics
            .iter()
            .any(|d| d.code == TypeDiagCode::SuperBeforeThis),
        "expected no SuperBeforeThis when super() precedes this, got: {:?}",
        ok.diagnostics
    );
}

#[test]
fn p2_private_hard_error_and_jsdoc_private_severity() {
    let hard_default = check_js(
        "class Secret {\n  #code = 42;\n}\nconst s = new Secret();\nconst x = s.#code;\n",
        false,
    );
    let hard_diag = hard_default
        .iter()
        .find(|d| matches!(d.code, "private-access" | "js-syntax"))
        .expect("expected private-access or js-syntax for #code");
    assert_eq!(hard_diag.severity, Severity::Error);

    let jsdoc_default = check_js(
        "class Secret {\n  constructor() {\n    /** @private */\n    this.code = 42;\n  }\n}\nconst s = new Secret();\nconst x = s.code;\n",
        false,
    );
    let jd_diag = jsdoc_default
        .iter()
        .find(|d| d.code == "private-access")
        .expect("expected private-access for @private");
    assert_eq!(jd_diag.severity, Severity::Warning);

    let jsdoc_strict = check_js(
        "class Secret {\n  constructor() {\n    /** @private */\n    this.code = 42;\n  }\n}\nconst s = new Secret();\nconst x = s.code;\n",
        true,
    );
    let js_diag = jsdoc_strict
        .iter()
        .find(|d| d.code == "private-access")
        .expect("expected private-access for @private in strict mode");
    assert_eq!(js_diag.severity, Severity::Error);
}

#[test]
fn p2_fn_static_prop_stays_callable_and_readonly_method_write() {
    let fn_static = infer_js(
        "function makeNode(x) { return x; }\nmakeNode.setName = (n) => n;\nconst a = makeNode(1);\nconst b = makeNode.setName('x');\n",
        InferOptions::default(),
    );
    assert!(
        fn_static.diagnostics.is_empty(),
        "expected function with static prop to remain callable, got: {:?}",
        fn_static.diagnostics
    );

    let ro_method = infer_js(
        "class Audio {\n  constructor() {\n    /** @readonly */\n    this.hasPlaybackControl = true;\n  }\n  setNodeSource() { this.hasPlaybackControl = false; }\n}\n",
        InferOptions::default(),
    );
    assert!(
        !ro_method
            .diagnostics
            .iter()
            .any(|d| d.code == TypeDiagCode::ReadonlyAssign),
        "expected internal class method write to @readonly to be allowed, got: {:?}",
        ro_method.diagnostics
    );

    let jsdoc_obj = infer_js(
        "/** @param {Object} cfg */ function useCfg(cfg) { return cfg.tracks; }\nuseCfg({});\n",
        InferOptions::default(),
    );
    assert!(
        jsdoc_obj.diagnostics.is_empty(),
        "expected JSDoc Object to be open, got: {:?}",
        jsdoc_obj.diagnostics
    );
}
