use std::path::PathBuf;
use std::sync::Arc;

use lyze_check::{CheckOptions, check_file_with_options};
use lyze_db::{Durability, FileKind, RootDatabase};

fn default_opts() -> CheckOptions {
    CheckOptions {
        strict: false,
        strict_null: false,
        strict_throws: false,
        verify_invariants: true,
        certified: false,
    }
}

fn check_js(src: &str) -> Vec<(String, String)> {
    let mut db = RootDatabase::new();
    let file = db.set_file(
        PathBuf::from("/test.js"),
        FileKind::Js,
        Arc::<str>::from(src),
        Durability::LOW,
    );
    check_file_with_options(&db, file, default_opts())
        .into_iter()
        .map(|d| (d.code.to_string(), d.message))
        .collect()
}

fn check_multi(files: &[(&str, &str)], entry: &str) -> Vec<(String, String)> {
    let mut db = RootDatabase::new();
    let mut entry_file = None;
    for &(path, src) in files {
        let f = db.set_file(
            PathBuf::from(path),
            FileKind::Js,
            Arc::<str>::from(src),
            Durability::LOW,
        );
        if path == entry {
            entry_file = Some(f);
        }
    }
    let file = entry_file.expect("entry file missing");
    check_file_with_options(&db, file, default_opts())
        .into_iter()
        .map(|d| (d.code.to_string(), d.message))
        .collect()
}

#[test]
fn motivating_repro_both_calls_fail_and_valid_call_passes() {
    let src = r#"
/** @param {number} a */
function requiresNumber(a) {
}

requiresNumber('string');

function checkIfString(a) {
  requiresNumber(a);
}

checkIfString('hello');
checkIfString(42);
"#;
    let diags = check_js(src);
    let mismatches: Vec<_> = diags
        .iter()
        .filter(|(code, _)| code == "type-mismatch")
        .collect();
    assert_eq!(
        mismatches.len(),
        2,
        "expected exactly 2 type-mismatch diagnostics, got: {diags:?}"
    );
}

#[test]
fn hoisted_reverse_order_arrow_wrapper_and_class_ctor() {
    let hoisted = r#"
checkIfString('hello');
function checkIfString(a) {
  requiresNumber(a);
}
/** @param {number} a */
function requiresNumber(a) {}
"#;
    let diags = check_js(hoisted);
    assert!(
        diags
            .iter()
            .any(|(c, m)| c == "type-mismatch" && m.contains("number")),
        "expected hoisted wrapper mismatch, got: {diags:?}"
    );

    let arrow = r#"
/** @param {number} a */
function requiresNumber(a) {}
const wrapArrow = (a) => requiresNumber(a);
wrapArrow('hello');
wrapArrow(1);
"#;
    let diags = check_js(arrow);
    let mismatches: Vec<_> = diags.iter().filter(|(c, _)| c == "type-mismatch").collect();
    assert_eq!(
        mismatches.len(),
        1,
        "expected 1 mismatch for arrow wrapper, got: {diags:?}"
    );

    let ctor = r#"
/** @param {number} a */
function requiresNumber(a) {}
class Box {
  constructor(a) {
    requiresNumber(a);
  }
}
new Box('hello');
new Box(7);
"#;
    let diags = check_js(ctor);
    let mismatches: Vec<_> = diags.iter().filter(|(c, _)| c == "type-mismatch").collect();
    assert_eq!(
        mismatches.len(),
        1,
        "expected 1 mismatch for class ctor wrapper, got: {diags:?}"
    );
}

#[test]
fn cross_file_esm_and_cjs_propagation() {
    let esm_diags = check_multi(
        &[
            (
                "/a.js",
                "/** @param {number} a */\nexport function requiresNumber(a) {}\n",
            ),
            (
                "/b.js",
                "import { requiresNumber } from './a.js';\nexport function checkIfString(a) { requiresNumber(a); }\n",
            ),
            (
                "/c.js",
                "import { checkIfString } from './b.js';\ncheckIfString('hello');\ncheckIfString(9);\n",
            ),
        ],
        "/c.js",
    );
    let esm_mm: Vec<_> = esm_diags
        .iter()
        .filter(|(c, _)| c == "type-mismatch")
        .collect();
    assert_eq!(
        esm_mm.len(),
        1,
        "expected 1 cross-file ESM mismatch, got: {esm_diags:?}"
    );

    let cjs_diags = check_multi(
        &[
            (
                "/a.cjs",
                "/** @param {number} a */\nfunction requiresNumber(a) {}\nmodule.exports = { requiresNumber };\n",
            ),
            (
                "/b.cjs",
                "const { requiresNumber } = require('./a.cjs');\nfunction checkIfString(a) { requiresNumber(a); }\nmodule.exports = { checkIfString };\n",
            ),
            (
                "/c.cjs",
                "const { checkIfString } = require('./b.cjs');\ncheckIfString('hello');\ncheckIfString(9);\n",
            ),
        ],
        "/c.cjs",
    );
    let cjs_mm: Vec<_> = cjs_diags
        .iter()
        .filter(|(c, _)| c == "type-mismatch")
        .collect();
    assert_eq!(
        cjs_mm.len(),
        1,
        "expected 1 cross-file CJS mismatch, got: {cjs_diags:?}"
    );
}

#[test]
fn higher_order_callback_unification() {
    let src = r#"
/** @param {number} a */
function requiresNumber(a) {}
function checkIfString(a) { requiresNumber(a); }

function mustBeString(a) {
  if (typeof a !== 'string') throw new TypeError('must be string');
  return a;
}
function wrapMustBeString(a) {
  return mustBeString(a);
}

['a', 'b'].forEach(requiresNumber);
['a', 'b'].forEach(checkIfString);
[1, 2].forEach(mustBeString);
[1, 2].forEach(wrapMustBeString);
"#;
    let diags = check_js(src);
    let mismatches: Vec<_> = diags.iter().filter(|(c, _)| c == "type-mismatch").collect();
    assert_eq!(
        mismatches.len(),
        4,
        "expected all 4 callback mismatches, got: {diags:?}"
    );
}

fn check_js_errors(src: &str) -> Vec<(String, String)> {
    let mut db = RootDatabase::new();
    let file = db.set_file(
        PathBuf::from("/test.js"),
        FileKind::Js,
        Arc::<str>::from(src),
        Durability::LOW,
    );
    check_file_with_options(&db, file, default_opts())
        .into_iter()
        .filter(|d| d.severity == lyze_check::Severity::Error)
        .map(|d| (d.code.to_string(), d.message))
        .collect()
}

#[test]
fn intra_body_primitive_narrowing_and_return_inference() {
    let src = r#"
/** @param {number} a */
function requiresNumber(a) { return a; }
function doubleIt(a) {
  requiresNumber(a);
  return a + a;
}
/** @type {string} */
const bad = doubleIt(5);
"#;
    let diags = check_js_errors(src);
    assert!(
        diags.iter().any(|(c, m)| c == "type-mismatch"
            && (m.contains("number") || m.contains("10"))
            && m.contains("string")),
        "expected return type mismatch number -> string, got: {diags:?}"
    );
}

#[test]
fn adversarial_negative_preservation_cases() {
    let conditional = r#"
/** @param {number} a */
function requiresNumber(a) { return a; }
function handleBoth(a) {
  if (typeof a === 'number') requiresNumber(a);
}
handleBoth('hello');
"#;
    assert!(
        check_js_errors(conditional).is_empty(),
        "conditional guard must not propagate demand: {:?}",
        check_js_errors(conditional)
    );

    let early_return = r#"
/** @param {number} a */
function requiresNumber(a) { return a; }
function skipWhenFlag(flag, a) {
  if (flag) return;
  requiresNumber(a);
}
skipWhenFlag(true, 'hello');
"#;
    assert!(
        check_js_errors(early_return).is_empty(),
        "post-return call must not propagate demand: {:?}",
        check_js_errors(early_return)
    );

    let short_circuit = r#"
/** @param {number} a */
function requiresNumber(a) { return a; }
function maybe(cond, a) {
  cond && requiresNumber(a);
}
maybe(false, 'hello');
"#;
    assert!(
        check_js_errors(short_circuit).is_empty(),
        "short-circuit call must not propagate demand: {:?}",
        check_js_errors(short_circuit)
    );

    let try_catch = r#"
/** @param {number} a */
function requiresNumber(a) { return a; }
function guarded(a) {
  try {
    requiresNumber(a);
  } catch (e) {}
}
guarded('hello');
"#;
    assert!(
        check_js_errors(try_catch).is_empty(),
        "try-catch call must not propagate demand: {:?}",
        check_js_errors(try_catch)
    );

    let reassigned = r#"
/** @param {number} a */
function requiresNumber(a) { return a; }
function coerce(a) {
  a = Number(a);
  requiresNumber(a);
}
coerce('42');
"#;
    assert!(
        check_js_errors(reassigned).is_empty(),
        "reassigned param must not propagate demand: {:?}",
        check_js_errors(reassigned)
    );

    let open_obj_ok = r#"
/** @param {{ x: number }} p */
function readX(p) { return p.x; }
function sumXY(p) { return readX(p) + p.y; }
sumXY({ x: 1, y: 2 });
"#;
    assert!(
        check_js_errors(open_obj_ok).is_empty(),
        "open structural object extension must pass: {:?}",
        check_js_errors(open_obj_ok)
    );

    let open_obj_bad = r#"
/** @param {{ x: number }} p */
function readX(p) { return p.x; }
function sumXY(p) { return readX(p) + p.y; }
sumXY('bad');
sumXY({});
"#;
    let open_obj_bad_diags = check_js_errors(open_obj_bad);
    assert!(
        open_obj_bad_diags
            .iter()
            .filter(|(c, _)| c == "type-mismatch")
            .count()
            >= 2,
        "invalid open object calls must fail: {open_obj_bad_diags:?}"
    );

    let dom_ok = r#"
/** @param {Node} n */
function consumeNode(n) { return n; }
function mount(el) {
  consumeNode(el);
  el.style.color = 'red';
}
mount(document.createElement('div'));
"#;
    assert!(
        check_js_errors(dom_ok).is_empty(),
        "DOM subtype property access must pass: {:?}",
        check_js_errors(dom_ok)
    );

    let dom_bad = r#"
/** @param {Node} n */
function consumeNode(n) { return n; }
function mount(el) {
  consumeNode(el);
  el.style.color = 'red';
}
mount('not-a-node');
"#;
    let dom_bad_diags = check_js_errors(dom_bad);
    assert!(
        dom_bad_diags.iter().any(|(c, _)| c == "type-mismatch"),
        "invalid DOM arg must fail: {dom_bad_diags:?}"
    );

    let expected_throw = r#"
import assert from 'node:assert';
function mustBeString(a) {
  if (typeof a !== 'string') throw new TypeError('must be string');
  return a;
}
assert.throws(() => mustBeString(1), TypeError);
try {
  mustBeString(1);
} catch (e) {}
"#;
    assert!(
        check_js_errors(expected_throw).is_empty(),
        "expected throw must stay clean: {:?}",
        check_js_errors(expected_throw)
    );
}
