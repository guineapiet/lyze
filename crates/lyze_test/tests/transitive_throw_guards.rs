use std::path::PathBuf;
use std::sync::Arc;

use lyze_check::{CheckOptions, Diagnostic, Severity, check_file_with_options};
use lyze_db::{Durability, FileKind, RootDatabase};

fn check_single(src: &str, strict: bool) -> Vec<Diagnostic> {
    let mut db = RootDatabase::new();
    let f = db.set_file(
        PathBuf::from("/project/index.js"),
        FileKind::Js,
        Arc::<str>::from(src),
        Durability::LOW,
    );
    check_file_with_options(
        &db,
        f,
        CheckOptions {
            strict,
            ..CheckOptions::default()
        },
    )
}

fn check_files(files: &[(&str, &str)], strict: bool) -> Vec<(String, Diagnostic)> {
    let mut db = RootDatabase::new();
    let mut handles = Vec::new();
    for (rel, content) in files {
        let abs = PathBuf::from(format!("/project/{rel}"));
        let f = db.set_file(
            abs,
            FileKind::Js,
            Arc::<str>::from(*content),
            Durability::LOW,
        );
        handles.push(((*rel).to_string(), f));
    }
    let opts = CheckOptions {
        strict,
        ..CheckOptions::default()
    };
    let mut all = Vec::new();
    for (rel, f) in handles {
        for d in check_file_with_options(&db, f, opts) {
            all.push((rel.clone(), d));
        }
    }
    all
}

fn line_of(src: &str, needle: &str) -> usize {
    src.lines()
        .enumerate()
        .find_map(|(i, line)| line.contains(needle).then_some(i + 1))
        .expect("needle not found in source")
}

#[test]
fn motivating_repro_bad_call_always_throws_with_message() {
    let src = r#"
function mustBeString(a) {
  if (typeof a !== 'string') {
    throw new TypeError('must be string');
  }
}

function checkIfString(a) {
  mustBeString(a);
}

checkIfString(1);
"#;
    let diags = check_single(src, false);
    let target_line = line_of(src, "checkIfString(1)");
    let matched: Vec<_> = diags
        .iter()
        .filter(|d| d.severity == Severity::Error && d.code == "always-throws")
        .collect();
    assert!(
        matched
            .iter()
            .any(|d| d.message.contains("TypeError") && d.message.contains("must be string")),
        "expected always-throws TypeError mentioning 'must be string' on line {target_line}, got: {diags:#?}"
    );
}

#[test]
fn motivating_repro_valid_and_unannotated_caller_are_clean() {
    let src = r#"
function mustBeString(a) {
  if (typeof a !== 'string') {
    throw new TypeError('must be string');
  }
}

function checkIfString(a) {
  mustBeString(a);
}

function unannotatedCaller(x) {
  checkIfString(x);
}

checkIfString("hello");
"#;
    let diags = check_single(src, false);
    assert!(
        diags.is_empty(),
        "expected 0 errors and 0 warnings, got: {diags:#?}"
    );
}

#[test]
fn multi_hop_hoisted_reverse_order_and_arrow_wrappers() {
    let src = r#"
function check3(a) {
  check2(a);
}

function check2(a) {
  check1(a);
}

function check1(a) {
  mustBeString(a);
}

function mustBeString(a) {
  if (typeof a !== 'string') {
    throw new TypeError('must be string');
  }
}

const checkArrow = (a) => mustBeString(a);

check3(1);
check3("ok");
checkArrow(1);
checkArrow("ok");
"#;
    let diags = check_single(src, false);
    let always_throws: Vec<_> = diags
        .iter()
        .filter(|d| d.severity == Severity::Error && d.code == "always-throws")
        .collect();
    assert_eq!(
        always_throws.len(),
        2,
        "expected exactly 2 always-throws (check3(1) and checkArrow(1)), got: {diags:#?}"
    );
    assert!(
        always_throws
            .iter()
            .all(|d| d.message.contains("TypeError")),
        "expected TypeError in always-throws diagnostics, got: {always_throws:#?}"
    );
    let warnings: Vec<_> = diags
        .iter()
        .filter(|d| d.severity == Severity::Warning && d.code != "cannot-infer-type")
        .collect();
    assert!(
        warnings.is_empty(),
        "expected 0 warnings, got: {warnings:#?}"
    );
}

#[test]
fn post_call_narrowing_strict_passes() {
    let src = r#"
function mustBeString(a) {
  if (typeof a !== 'string') {
    throw new TypeError('must be string');
  }
}

function checkIfString(a) {
  mustBeString(a);
}

function upper(x) {
  checkIfString(x);
  return x.toUpperCase();
}
"#;
    let diags = check_single(src, true);
    let errors: Vec<_> = diags
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .collect();
    assert!(
        errors.is_empty(),
        "expected 0 errors in strict mode after checkIfString(x), got: {diags:#?}"
    );
}

#[test]
fn post_call_guard_discharge_nonzero() {
    let src = r#"
function divide(a, b) {
  if (b === 0) {
    throw new RangeError('division by zero');
  }
  return a / b;
}

function mustBeNonZero(b) {
  if (typeof b !== 'number') {
    throw new TypeError('num');
  }
  if (b === 0) {
    throw new RangeError('zero');
  }
}

function safeDiv(a, b) {
  if (typeof a !== 'number') {
    return 0;
  }
  mustBeNonZero(b);
  return divide(a, b);
}

safeDiv(10, 0);
"#;
    let diags = check_single(src, false);
    let may_throws: Vec<_> = diags.iter().filter(|d| d.code == "may-throw").collect();
    assert!(
        may_throws.is_empty(),
        "expected 0 may-throw warnings inside safeDiv, got: {diags:#?}"
    );
    let always_throws: Vec<_> = diags
        .iter()
        .filter(|d| d.severity == Severity::Error && d.code == "always-throws")
        .collect();
    assert!(
        always_throws
            .iter()
            .any(|d| d.message.contains("RangeError")),
        "expected always-throws RangeError for safeDiv(10, 0), got: {diags:#?}"
    );
}

#[test]
fn cross_file_esm_transitive_throw_propagation() {
    let diags = check_files(
        &[
            (
                "validators.js",
                r#"
export function mustBeString(a) {
  if (typeof a !== 'string') {
    throw new TypeError('must be string');
  }
}
"#,
            ),
            (
                "wrapper.js",
                r#"
import { mustBeString } from './validators.js';

export function checkIfString(a) {
  mustBeString(a);
}
"#,
            ),
            (
                "app.js",
                r#"
import { checkIfString } from './wrapper.js';

checkIfString(1);
checkIfString("ok");
"#,
            ),
        ],
        false,
    );
    let app_diags: Vec<_> = diags.iter().filter(|(f, _)| f == "app.js").collect();
    assert_eq!(
        app_diags.len(),
        1,
        "expected exactly 1 diagnostic in app.js, got: {diags:#?}"
    );
    assert_eq!(app_diags[0].1.code, "always-throws");
    assert_eq!(app_diags[0].1.severity, Severity::Error);
    assert!(
        app_diags[0].1.message.contains("TypeError"),
        "expected TypeError, got: {app_diags:#?}"
    );
}

#[test]
fn cross_file_cjs_transitive_throw_propagation() {
    let diags = check_files(
        &[
            (
                "validators.cjs",
                r#"
function mustBeString(a) {
  if (typeof a !== 'string') {
    throw new TypeError('must be string');
  }
}
module.exports = { mustBeString };
"#,
            ),
            (
                "wrapper.cjs",
                r#"
const { mustBeString } = require('./validators.cjs');

function checkIfString(a) {
  mustBeString(a);
}
module.exports = { checkIfString };
"#,
            ),
            (
                "app.cjs",
                r#"
const { checkIfString } = require('./wrapper.cjs');

checkIfString(1);
checkIfString("ok");
"#,
            ),
        ],
        false,
    );
    let app_diags: Vec<_> = diags.iter().filter(|(f, _)| f == "app.cjs").collect();
    assert_eq!(
        app_diags.len(),
        1,
        "expected exactly 1 diagnostic in app.cjs, got: {diags:#?}"
    );
    assert_eq!(app_diags[0].1.code, "always-throws");
    assert_eq!(app_diags[0].1.severity, Severity::Error);
    assert!(
        app_diags[0].1.message.contains("TypeError"),
        "expected TypeError, got: {app_diags:#?}"
    );
}

#[test]
fn conditional_guard_and_try_catch_preservation() {
    let src = r#"
function mustBeString(a) {
  if (typeof a !== 'string') {
    throw new TypeError('must be string');
  }
}

function checkWhenFlag(a, flag) {
  if (flag) mustBeString(a);
}

function swallowed(a) {
  try {
    mustBeString(a);
  } catch {}
}

function rethrown(a) {
  try {
    mustBeString(a);
  } catch (e) {
    if (e instanceof RangeError) return;
    throw e;
  }
}

checkWhenFlag(1, false);
checkWhenFlag(1, true);
swallowed(1);
rethrown(1);
"#;
    let diags = check_single(src, false);
    let errors: Vec<_> = diags
        .iter()
        .filter(|d| d.severity == Severity::Error && d.code == "always-throws")
        .collect();
    assert_eq!(
        errors.len(),
        2,
        "expected exactly 2 always-throws (checkWhenFlag(1, true) and rethrown(1)), got: {diags:#?}"
    );
    assert!(
        errors.iter().all(|d| d.message.contains("TypeError")),
        "expected TypeError in errors, got: {errors:#?}"
    );
    let warnings: Vec<_> = diags
        .iter()
        .filter(|d| d.severity == Severity::Warning && d.code != "cannot-infer-type")
        .collect();
    assert!(
        warnings.is_empty(),
        "expected 0 warnings, got: {warnings:#?}"
    );
}

#[test]
fn compound_property_guard_non_empty_string() {
    let src = r#"
function mustBeNonEmpty(s) {
  if (typeof s !== 'string') {
    throw new TypeError('str');
  }
  if (s.length === 0) {
    throw new RangeError('empty');
  }
}

function wrapNonEmpty(s) {
  mustBeNonEmpty(s);
}

wrapNonEmpty("");
wrapNonEmpty("abc");
"#;
    let diags = check_single(src, false);
    assert_eq!(
        diags.len(),
        1,
        "expected exactly 1 diagnostic (wrapNonEmpty(\"\")), got: {diags:#?}"
    );
    assert_eq!(diags[0].code, "always-throws");
    assert_eq!(diags[0].severity, Severity::Error);
    assert!(
        diags[0].message.contains("RangeError"),
        "expected RangeError, got: {diags:#?}"
    );
}
