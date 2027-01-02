use std::path::PathBuf;
use std::sync::Arc;

use lyze_db::{Durability, FileKind, JsUnit, RootDatabase, SourceFile};
use lyze_hir::unit_hir;
use lyze_types::{InferOptions, TypeDiagCode, UnitInferenceResult, infer_unit};

fn infer_js(src: &str) -> UnitInferenceResult {
    let db = RootDatabase::default();
    let file = SourceFile::builder(PathBuf::from("/test.js"), FileKind::Js, Arc::from(src))
        .durability(Durability::LOW)
        .new(&db);
    let hir = unit_hir(&db, JsUnit::Standalone(file));
    infer_unit(&hir, &InferOptions::default())
}

#[test]
fn always_throws_inside_try_catch_is_suppressed() {
    let res = infer_js(
        r#"
function validatePort(port) {
  if (port < 1 || port > 65535) {
    throw new RangeError("port out of range");
  }
  return port;
}
let port = 8080;
try {
  port = validatePort(99999);
} catch (err) {
  port = 8080;
}
if (port !== 8080) {
  throw new Error("unreachable");
}
"#,
    );
    assert!(
        res.diagnostics
            .iter()
            .all(|d| d.code == TypeDiagCode::CannotInferType),
        "expected 0 errors inside try/catch, got: {:?}",
        res.diagnostics
    );

    let res_range = infer_js(
        "try { (1).toFixed(200); } catch (e) { void e; }\ntry { new Array(-1); } catch (e) { void e; }\ntry { Object.freeze({ a: 1 }).a = 2; } catch (e) { void e; }\ntry { [].reduce((a, b) => a + b); } catch (e) { void e; }\n",
    );
    assert!(
        !res_range
            .diagnostics
            .iter()
            .any(|d| d.code == TypeDiagCode::AlwaysThrows),
        "expected no AlwaysThrows inside try/catch, got: {:?}",
        res_range.diagnostics
    );
}

#[test]
fn unconditional_never_helper_suppresses_always_throws_and_narrows() {
    let res = infer_js(
        r#"
function abort(msg) {
  throw new Error(msg);
}
function readName(x) {
  if (!x) abort("missing");
  return x.name;
}
abort("fatal");
readName({ name: "ok" });
"#,
    );
    assert!(
        !res.diagnostics
            .iter()
            .any(|d| d.code == TypeDiagCode::AlwaysThrows),
        "unconditional never helper must not emit AlwaysThrows: {:?}",
        res.diagnostics
    );
    assert!(
        !res.diagnostics
            .iter()
            .any(|d| d.code == TypeDiagCode::NullableAccess),
        "post-call unreachable must preserve narrowing: {:?}",
        res.diagnostics
    );
}

#[test]
fn sync_wrappers_propagate_builtin_throws() {
    let json_buggy = infer_js(
        "function loadConfig(raw) { return JSON.parse(raw); }\nconst cfg = loadConfig('{bad');\nvoid cfg;\n",
    );
    assert!(
        json_buggy
            .diagnostics
            .iter()
            .any(|d| d.code == TypeDiagCode::MayThrow && d.message.contains("SyntaxError")),
        "expected MayThrow SyntaxError, got: {:?}",
        json_buggy.diagnostics
    );

    let json_fixed = infer_js(
        "function loadConfig(raw) { try { return JSON.parse(raw); } catch (err) { return {}; } }\nconst cfg = loadConfig('{bad');\nvoid cfg;\n",
    );
    assert!(
        !json_fixed
            .diagnostics
            .iter()
            .any(|d| d.code == TypeDiagCode::MayThrow),
        "expected no MayThrow when wrapper catches, got: {:?}",
        json_fixed.diagnostics
    );

    let uri_buggy = infer_js(
        "function decodeQuery(raw) { return decodeURIComponent(raw); }\nconst v = decodeQuery('%E0');\nvoid v;\n",
    );
    assert!(
        uri_buggy
            .diagnostics
            .iter()
            .any(|d| d.code == TypeDiagCode::MayThrow && d.message.contains("URIError")),
        "expected MayThrow URIError, got: {:?}",
        uri_buggy.diagnostics
    );

    let url_buggy = infer_js(
        "function parseEndpoint(raw) { return new URL(raw); }\nconst u = parseEndpoint('bad');\nvoid u;\n",
    );
    assert!(
        url_buggy
            .diagnostics
            .iter()
            .any(|d| d.code == TypeDiagCode::MayThrow && d.message.contains("TypeError")),
        "expected MayThrow TypeError, got: {:?}",
        url_buggy.diagnostics
    );
}

#[test]
fn pure_nan_arithmetic_detection_and_precision() {
    let bad = infer_js(
        "const a = '100px' / 2;\nconst b = 0 / 0;\nconst c = Infinity - Infinity;\nconst d = undefined * 2;\nvoid a; void b; void c; void d;\n",
    );
    let nan_count = bad
        .diagnostics
        .iter()
        .filter(|d| d.code == TypeDiagCode::NanArithmetic)
        .count();
    assert_eq!(
        nan_count, 4,
        "expected 4 nan-arithmetic errors, got: {:?}",
        bad.diagnostics
    );

    let clean = infer_js(
        "const ok1 = '100' / 2;\nconst ok2 = ' 0x10 ' * 2;\nconst ok3 = NaN + 1;\nconst ok4 = NaN * 2;\nfunction scale(input) { return input.value * 2; }\nvoid ok1; void ok2; void ok3; void ok4;\nconst el = document.createElement('input');\nscale(el);\n",
    );
    assert!(
        !clean
            .diagnostics
            .iter()
            .any(|d| d.code == TypeDiagCode::NanArithmetic),
        "expected 0 nan-arithmetic diagnostics on valid/dynamic strings, got: {:?}",
        clean.diagnostics
    );
}
