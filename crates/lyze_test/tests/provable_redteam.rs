use std::collections::BTreeMap;
use std::path::PathBuf;
use std::process::Command;
use std::sync::Arc;

use lyze_check::{CheckOptions, check_file_with_options};
use lyze_db::{Durability, FileKind, JsUnit, RootDatabase, SourceFile};
use lyze_hir::{unit_hir, unit_source_map};
use lyze_ide::{
    CheckOptions as IdeCheckOptions, TextEdit, code_actions, completions, diagnostics,
    document_symbols, find_references, goto_definition, hover, inlay_hints, signature_help,
};
use lyze_proof::{ProofMode, verify_unit_proof};
use lyze_resolve::document_import_map;
use lyze_stdlib::codec::decode_sources_compressed;
use lyze_syntax::parse_html;
use lyze_types::{InferOptions, infer_unit};
use lyze_witness::compile_witness_module;
use serde_json::Value;

fn workspace_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("crates dir")
        .parent()
        .expect("workspace root")
        .to_path_buf()
}

fn check_js(path: &str, src: &str, opts: CheckOptions) -> Vec<(String, String)> {
    let mut db = RootDatabase::new();
    let file = db.set_file(
        PathBuf::from(path),
        FileKind::Js,
        Arc::<str>::from(src),
        Durability::LOW,
    );
    check_file_with_options(&db, file, opts)
        .into_iter()
        .map(|d| (d.code.to_string(), d.message))
        .collect()
}

fn check_html(path: &str, src: &str, opts: CheckOptions) -> Vec<(String, String)> {
    let mut db = RootDatabase::new();
    let file = db.set_file(
        PathBuf::from(path),
        FileKind::Html,
        Arc::<str>::from(src),
        Durability::LOW,
    );
    check_file_with_options(&db, file, opts)
        .into_iter()
        .map(|d| (d.code.to_string(), d.message))
        .collect()
}

fn strict_opts() -> CheckOptions {
    CheckOptions {
        strict: true,
        strict_null: true,
        strict_throws: true,
        verify_invariants: true,
        certified: false,
    }
}

fn certified_opts() -> CheckOptions {
    CheckOptions {
        strict: true,
        strict_null: true,
        strict_throws: true,
        verify_invariants: true,
        certified: true,
    }
}

fn run_node_json(script: &str) -> Value {
    let output = Command::new("node")
        .arg("--input-type=module")
        .arg("-e")
        .arg(script)
        .output()
        .expect("run node");
    assert!(
        output.status.success(),
        "node failed: {}\nstdout: {}",
        String::from_utf8_lossy(&output.stderr),
        String::from_utf8_lossy(&output.stdout)
    );
    let stdout = String::from_utf8_lossy(&output.stdout);
    serde_json::from_str(stdout.trim()).expect("valid json from node")
}

fn apply_edits(src: &str, edits: &[TextEdit]) -> String {
    let mut sorted = edits.to_vec();
    sorted.sort_by_key(|a| std::cmp::Reverse(a.span.start));
    let mut out = src.to_string();
    for e in sorted {
        out.replace_range(e.span.start as usize..e.span.end as usize, &e.new_text);
    }
    out
}

#[test]
fn attack_01_signed_zero_and_number_literal_identity() {
    use lyze_types::{Ty, TypeStore};

    let mut store = TypeStore::new();
    let pos_zero = store.number_lit(0.0_f64.to_bits());
    let neg_zero = store.number_lit((-0.0_f64).to_bits());
    assert_ne!(pos_zero, neg_zero);
    assert!(!store.is_assignable(neg_zero, pos_zero));
    assert!(!store.is_assignable(pos_zero, neg_zero));

    let src = r#"
export const posInf = 1 / 0;
export const negInf = 1 / (-0);
export const strNegZero = String(-0);
/**
 * @param {number} x
 */
export function narrowZero(x) {
  if (x === 0) {
    return 1 / x;
  }
  return 0;
}
"#;
    let db = RootDatabase::new();
    let file = SourceFile::new(&db, PathBuf::from("/rt01.js"), FileKind::Js, src.into());
    let hir = unit_hir(&db, JsUnit::Standalone(file));
    let res = infer_unit(&hir, &InferOptions::default());

    let mut seen_pos_inf = false;
    let mut seen_neg_inf = false;
    let mut seen_str_zero = false;
    for &ty in &res.expr_types {
        match res.store.get(ty) {
            Ty::NumberLiteral(n) => {
                let f = f64::from_bits(*n);
                if f.is_infinite() && f.is_sign_positive() {
                    seen_pos_inf = true;
                } else if f.is_infinite() && f.is_sign_negative() {
                    seen_neg_inf = true;
                }
            }
            Ty::RefinedNumber(d) => {
                if d.intervals.iter().any(|r| {
                    matches!(r.lo.val, lyze_types::BoundVal::PosInf)
                        && matches!(r.hi.val, lyze_types::BoundVal::PosInf)
                }) {
                    seen_pos_inf = true;
                }
                if d.intervals.iter().any(|r| {
                    matches!(r.lo.val, lyze_types::BoundVal::NegInf)
                        && matches!(r.hi.val, lyze_types::BoundVal::NegInf)
                }) {
                    seen_neg_inf = true;
                }
            }
            Ty::StringLiteral(s) if s.as_ref() == "0" => {
                seen_str_zero = true;
            }
            Ty::String => {
                seen_str_zero = true;
            }
            _ => {}
        }
    }
    assert!(seen_pos_inf, "expected +Infinity literal");
    assert!(seen_neg_inf, "expected -Infinity literal");
    assert!(seen_str_zero, "expected String(-0) === \"0\"");
}

#[test]
fn attack_02_float_overflow_nan_pow_and_bigint_shift() {
    use lyze_types::Ty;

    let src = r#"
export const ov = 1e308 + 1e308;
export const nanPow1 = (-1) ** Infinity;
export const nanPow2 = (-4) ** 0.5;
export const bigShift = (1n << 100n) << 50n;
"#;
    let db = RootDatabase::new();
    let file = SourceFile::new(&db, PathBuf::from("/rt02.js"), FileKind::Js, src.into());
    let hir = unit_hir(&db, JsUnit::Standalone(file));
    let res = infer_unit(&hir, &InferOptions::default());

    let mut has_pos_inf = false;
    let mut has_never = false;
    let mut big_shift_sound = false;
    for &ty in &res.expr_types {
        match res.store.get(ty) {
            Ty::Never => has_never = true,
            Ty::NumberLiteral(n) => {
                let f = f64::from_bits(*n);
                if f.is_infinite() && f.is_sign_positive() {
                    has_pos_inf = true;
                }
            }
            Ty::RefinedNumber(d)
                if d.intervals
                    .iter()
                    .any(|r| matches!(r.lo.val, lyze_types::BoundVal::PosInf)) =>
            {
                has_pos_inf = true;
            }
            _ => {}
        }
    }
    for (bid, b) in hir.bindings.iter().enumerate() {
        if b.name.as_ref() == "bigShift" {
            let ty = res.binding_types[bid];
            match res.store.get(ty) {
                Ty::BigInt => big_shift_sound = true,
                Ty::RefinedBigInt(d) => {
                    big_shift_sound = d.intervals.is_empty()
                        || d.intervals.iter().all(|r| r.lo.is_some_and(|lo| lo > 0));
                }
                _ => {}
            }
        }
    }
    assert!(!has_never, "1e308 + 1e308 must never collapse to Never");
    assert!(has_pos_inf, "expected +Infinity for 1e308 + 1e308");
    assert!(
        big_shift_sound,
        "(1n << 100n) << 50n must stay positive/unbounded bigint"
    );
}

#[test]
fn attack_03_regex_digits_double_zero_still_may_throw() {
    let src = r#"
/**
 * @param {number} a
 * @param {number} b
 * @returns {number}
 */
function divide(a, b) {
  if (b === 0) throw new RangeError("div0");
  return a / b;
}

/**
 * @param {string} s
 */
export function run(s) {
  if (/^\d{1,5}$/.test(s) && s !== "0") {
    return divide(10, Number(s));
  }
  return 0;
}

const topS = Math.random() > 0.5 ? "00" : "12";
if (/^\d{1,5}$/.test(topS) && topS !== "0") {
  divide(10, Number(topS));
}
"#;
    let diags = check_js("/rt03.js", src, strict_opts());
    assert!(
        diags
            .iter()
            .any(|(c, m)| c == "may-throw" && m.contains("RangeError")),
        "expected may-throw RangeError for s = \"00\", got {diags:?}"
    );
}

#[test]
fn attack_04_relational_narrowing_on_unknown_is_unsound() {
    let src = r#"
/**
 * @param {unknown} x
 */
export function f(x) {
  if (x > 0) {
    return x.toFixed();
  }
  return x.toFixed();
}
"#;
    let diags = check_js("/rt04.js", src, strict_opts());
    assert!(
        diags.len() >= 2,
        "expected both then and else x.toFixed() on unknown to be caught, got {diags:?}"
    );
}

#[test]
fn attack_05_optional_property_undefined_and_in_operator() {
    let src = r#"
/**
 * @typedef {{ tag: "A", a?: number } | { tag: "B" }} U
 */

/**
 * @param {U} u
 */
export function checkUndef(u) {
  if (u.a === undefined) {
    return u.tag;
  }
  return "x";
}

/**
 * @param {U} u
 */
export function checkNotIn(u) {
  if (!("a" in u)) {
    return u.tag;
  }
  return "y";
}
"#;
    let db = RootDatabase::new();
    let file = SourceFile::new(&db, PathBuf::from("/rt05.js"), FileKind::Js, src.into());
    let hir = unit_hir(&db, JsUnit::Standalone(file));
    let res = infer_unit(
        &hir,
        &InferOptions {
            strict: true,
            strict_null: true,
            strict_throws: true,
            ..InferOptions::default()
        },
    );
    let mut saw_b_in_undef = false;
    let mut saw_a_in_not_in = false;
    for &ty in &res.expr_types {
        let disp = res.store.display(ty);
        if disp.contains("\"B\"") {
            saw_b_in_undef = true;
        }
        if disp.contains("\"A\"") {
            saw_a_in_not_in = true;
        }
    }
    assert!(saw_b_in_undef, "u.a === undefined must keep tag B");
    assert!(saw_a_in_not_in, "!(\"a\" in u) must keep tag A");
}

#[test]
fn attack_06_try_catch_mid_try_write_before_may_throw() {
    let src = r#"
function mayThrow() {
  if (Math.random() > 0.5) throw new Error("boom");
}

export function test() {
  let x = { n: 1 };
  try {
    x = null;
    mayThrow();
    x = { n: 2 };
  } catch (e) {
    return x.n;
  }
  return 0;
}
"#;
    let diags = check_js("/rt06.js", src, strict_opts());
    assert!(
        diags
            .iter()
            .any(|(c, _)| c == "nullable-access" || c == "type-mismatch"),
        "expected catch entry to see mid-try `x = null` before mayThrow(), got {diags:?}"
    );

    let db = RootDatabase::new();
    let file = SourceFile::new(&db, PathBuf::from("/rt06.js"), FileKind::Js, src.into());
    let hir = unit_hir(&db, JsUnit::Standalone(file));
    let res = infer_unit(
        &hir,
        &InferOptions {
            strict: true,
            strict_null: true,
            strict_throws: true,
            certified: true,
            emit_proof_cert: true,
            ..InferOptions::default()
        },
    );
    let cert = res.proof_cert.as_ref().expect("proof cert emitted");
    assert!(
        !cert.try_catch_certificates.is_empty(),
        "expected TryCatchCertificate to be emitted"
    );
    let violations = verify_unit_proof(&hir, &res, ProofMode::Certified);
    assert!(
        violations.is_empty(),
        "expected 0 proof violations, got {violations:?}"
    );
}

#[test]
fn attack_07_certified_rejects_indirect_eval_and_global_eval() {
    let cases = [
        ("indirect comma eval", r#"export const a = (0, eval)("1");"#),
        ("window.eval", r#"export const b = window.eval("1");"#),
        (
            "globalThis.eval",
            r#"export const c = globalThis.eval("1");"#,
        ),
        ("self.eval", r#"export const d = self.eval("1");"#),
        (
            "globalThis.Function",
            r#"export const f = globalThis.Function("return 1");"#,
        ),
        (
            "Reflect.setPrototypeOf",
            r#"export function r(o) { Reflect.setPrototypeOf(o, null); }"#,
        ),
        (
            "user fn prototype mutation",
            r#"export function MyFn() {} MyFn.prototype.x = 1;"#,
        ),
    ];

    for (label, src) in cases {
        let diags = check_js("/rt07.js", src, certified_opts());
        assert!(
            diags.iter().any(|(c, _)| c == "certified-dynamic-escape"),
            "certified mode must reject {label}, got {diags:?}"
        );
    }
}

#[test]
fn attack_08_certified_rejects_aliased_array_covariance_in_call_arg() {
    let src = r#"
/**
 * @param {(number | string)[]} xs
 */
function pushStr(xs) {
  xs.push("s");
}

/** @type {number[]} */
export const nums = [1];
pushStr(nums);
"#;
    let diags = check_js("/rt08.js", src, certified_opts());
    assert!(
        diags
            .iter()
            .any(|(c, _)| c == "certified-variance-violation"),
        "expected certified-variance-violation on pushStr(nums), got {diags:?}"
    );
}

#[test]
fn attack_09_witness_live_v8_adversarial_js() {
    let src = r#"
let count = 0;
const obj = {
  value: 5,
  method(x) {
    return this.value + x;
  },
  get g() {
    count++;
    return 1;
  },
};
export const r1 = obj?.method(1 + 2);
export const [a] = [10];
const { b } = { b: 20 };
export const r2 = b + a;
export const r3 = obj.g;
export const getterCalls = count;
export const nz = -1 * 0;
export async function runAsync(ok) {
  if (ok) {
    return 42;
  }
  throw new Error("rejected");
}
"#;
    let db = RootDatabase::new();
    let file = SourceFile::new(&db, PathBuf::from("/rt09.js"), FileKind::Js, src.into());
    let unit = JsUnit::Standalone(file);
    let hir = unit_hir(&db, unit);
    let sm = unit_source_map(&db, unit);
    let res = infer_unit(
        &hir,
        &InferOptions {
            strict: true,
            strict_null: true,
            ..InferOptions::default()
        },
    );
    let wu = compile_witness_module(1, src, &hir, &sm, &res);
    let manifest_json = wu.manifest_json().expect("manifest json");
    let rt_path = workspace_root().join("tools/witness_rt.mjs");
    let rt_url = format!("file://{}", rt_path.display());

    let encoded_mod = format!(
        "data:text/javascript;base64,{}",
        base64_encode(wu.instrumented_code.as_bytes())
    );
    let driver = format!(
        r#"
import {rt_url:?};
globalThis.__lyzeLoadManifest({manifest_json});
const m = await import({encoded_mod:?});
const resolved = await m.runAsync(true);
let rejected = false;
try {{
  await m.runAsync(false);
}} catch (_) {{
  rejected = true;
}}
const stats = globalThis.__lyzeStats;
console.log(JSON.stringify({{
  r1: m.r1,
  r2: m.r2,
  r3: m.r3,
  getterCalls: m.getterCalls,
  isNegZero: Object.is(m.nz, -0),
  resolved,
  rejected,
  violations: stats.violations,
}}));
"#
    );
    let json = run_node_json(&driver);
    assert_eq!(json["r1"], 8);
    assert_eq!(json["r2"], 30);
    assert_eq!(json["r3"], 1);
    assert_eq!(json["getterCalls"], 1);
    assert_eq!(json["isNegZero"], true);
    assert_eq!(json["resolved"], 42);
    assert_eq!(json["rejected"], true);
    assert_eq!(
        json["violations"].as_array().map(|a| a.len()),
        Some(0),
        "unexpected witness violations: {json}"
    );
}

fn base64_encode(bytes: &[u8]) -> String {
    const TABLE: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    let mut out = String::with_capacity(bytes.len().div_ceil(3) * 4);
    for chunk in bytes.chunks(3) {
        let b0 = chunk[0] as u32;
        let b1 = chunk.get(1).copied().unwrap_or(0) as u32;
        let b2 = chunk.get(2).copied().unwrap_or(0) as u32;
        let triple = (b0 << 16) | (b1 << 8) | b2;
        out.push(TABLE[((triple >> 18) & 63) as usize] as char);
        out.push(TABLE[((triple >> 12) & 63) as usize] as char);
        if chunk.len() > 1 {
            out.push(TABLE[((triple >> 6) & 63) as usize] as char);
        } else {
            out.push('=');
        }
        if chunk.len() > 2 {
            out.push(TABLE[(triple & 63) as usize] as char);
        } else {
            out.push('=');
        }
    }
    out
}

#[test]
fn attack_10_deep_parens_deep_dts_and_corrupted_lzs2() {
    let mut deep_parens = String::from("export const x = ");
    for _ in 0..350 {
        deep_parens.push('(');
    }
    deep_parens.push('1');
    for _ in 0..350 {
        deep_parens.push(')');
    }
    deep_parens.push(';');
    let _ = check_js("/rt10_parens.js", &deep_parens, strict_opts());

    let mut deep_dts = String::from("export type Deep = ");
    for _ in 0..350 {
        deep_dts.push_str("Array<");
    }
    deep_dts.push_str("number");
    for _ in 0..350 {
        deep_dts.push('>');
    }
    deep_dts.push(';');
    let mut db = RootDatabase::new();
    let dts_file = db.set_file(
        PathBuf::from("/rt10.d.ts"),
        FileKind::Dts,
        Arc::<str>::from(deep_dts),
        Durability::LOW,
    );
    let _ = check_file_with_options(&db, dts_file, strict_opts());

    let corrupted = b"LZS2\x01\x00\x00\x00\xff\xff\xff\xffgarbage";
    assert!(decode_sources_compressed(corrupted).is_none());
}

#[test]
fn attack_11_source_line_index_utf16_astral_emoji_bijection() {
    use lyze_db::{LineCol, PositionEncoding, SourceLineIndex};
    let src = "const x = '🦀🎉';\nconst y = 1;\n";
    let idx = SourceLineIndex::new(src);
    for (byte_off, ch) in src.char_indices() {
        let off = byte_off as u32;
        let pos = idx.line_col(off, PositionEncoding::Utf16, src);
        let round = idx.offset(pos, PositionEncoding::Utf16, src);
        assert_eq!(
            round, off,
            "round-trip failed for char {ch:?} at byte {byte_off}"
        );
    }
    let after = SourceLineIndex::apply_incremental_edit(
        "abcdef",
        LineCol { line: 0, col: 4 },
        LineCol { line: 0, col: 1 },
        PositionEncoding::Utf16,
        "X",
    );
    assert_eq!(after, "abcdXef");
}

#[derive(Debug, PartialEq, Eq)]
struct EndpointSnap {
    diagnostics: Vec<lyze_ide::Diagnostic>,
    document_symbols: Vec<lyze_ide::DocumentSymbol>,
    inlay_hints: Vec<lyze_ide::InlayHint>,
    hover: Option<lyze_ide::HoverResult>,
    goto_def: Option<lyze_ide::Location>,
    references: Vec<lyze_ide::Location>,
    signature_help: Option<lyze_ide::SignatureHelpResult>,
    completions: Vec<lyze_ide::CompletionItem>,
    code_actions: Vec<lyze_ide::CodeAction>,
}

fn snap_all(
    db: &RootDatabase,
    file: SourceFile,
    text: &str,
    opts: IdeCheckOptions,
) -> EndpointSnap {
    let off = text.find("export").unwrap_or(0) as u32;
    EndpointSnap {
        diagnostics: diagnostics(db, file, opts),
        document_symbols: document_symbols(db, file),
        inlay_hints: inlay_hints(
            db,
            file,
            Some(lyze_hir::TextSpan::new(0, text.len() as u32)),
        ),
        hover: hover(db, file, off),
        goto_def: goto_definition(db, file, off),
        references: find_references(db, file, off),
        signature_help: signature_help(db, file, off),
        completions: completions(db, file, off),
        code_actions: code_actions(db, file, lyze_hir::TextSpan::new(off, off), opts),
    }
}

#[test]
fn attack_12_salsa_bisimulation_lifecycle_with_importmap_and_delete() {
    let opts = IdeCheckOptions {
        strict: true,
        ..IdeCheckOptions::default()
    };
    let a_src =
        "import { b } from 'pkg-b';\nexport function a(n) { return n <= 0 ? 0 : b(n - 1); }\n";
    let b_src =
        "import { a } from './a.js';\nexport function b(n) { return n <= 0 ? 1 : a(n - 1); }\n";
    let html_src = r#"<!doctype html><html><head><script type="importmap">{"imports":{"pkg-b":"./b.js"}}</script></head><body><script type="module" src="./a.js"></script></body></html>"#;

    let mut inc = RootDatabase::new();
    let p_a = PathBuf::from("/bisim/a.js");
    let p_b = PathBuf::from("/bisim/b.js");
    let p_h = PathBuf::from("/bisim/index.html");

    let mut fs: BTreeMap<PathBuf, (FileKind, String)> = BTreeMap::new();
    let fa = inc.set_file(
        p_a.clone(),
        FileKind::Js,
        Arc::<str>::from(a_src),
        Durability::LOW,
    );
    let _fb = inc.set_file(
        p_b.clone(),
        FileKind::Js,
        Arc::<str>::from(b_src),
        Durability::LOW,
    );
    fs.insert(p_a.clone(), (FileKind::Js, a_src.to_string()));
    fs.insert(p_b.clone(), (FileKind::Js, b_src.to_string()));
    let _ = snap_all(&inc, fa, a_src, opts);

    let _fh = inc.set_file(
        p_h.clone(),
        FileKind::Html,
        Arc::<str>::from(html_src),
        Durability::LOW,
    );
    fs.insert(p_h.clone(), (FileKind::Html, html_src.to_string()));
    let _ = snap_all(&inc, fa, a_src, opts);

    inc.remove_file(&p_b);
    fs.remove(&p_b);
    let _ = snap_all(&inc, fa, a_src, opts);

    let _fb2 = inc.set_file(
        p_b.clone(),
        FileKind::Js,
        Arc::<str>::from(b_src),
        Durability::LOW,
    );
    fs.insert(p_b.clone(), (FileKind::Js, b_src.to_string()));

    let mut cold = RootDatabase::new();
    let mut cold_fa = None;
    for (p, (k, text)) in &fs {
        let sf = cold.set_file(
            p.clone(),
            *k,
            Arc::<str>::from(text.as_str()),
            Durability::LOW,
        );
        if p == &p_a {
            cold_fa = Some(sf);
        }
    }

    let inc_snap = snap_all(&inc, fa, a_src, opts);
    let cold_snap = snap_all(&cold, cold_fa.expect("cold a.js"), a_src, opts);
    assert_eq!(
        inc_snap, cold_snap,
        "incremental and cold DBs must match on all 9 endpoints"
    );
}

#[test]
fn attack_13_certified_code_actions_side_effects_and_async_callback() {
    let opts = IdeCheckOptions {
        strict: true,
        ..IdeCheckOptions::default()
    };

    let s1 = "let ran = 0;\nfunction sideEffect() { ran++; return 1; }\nfunction f(src) { const { val = sideEffect() } = src; }\nf({});\nconsole.log(JSON.stringify({ ran }));\n";
    let db1 = RootDatabase::new();
    let f1 = SourceFile::new(&db1, PathBuf::from("/ca1.js"), FileKind::Js, s1.into());
    let pos1 = s1.find("val =").expect("val") as u32;
    let acts1 = code_actions(&db1, f1, lyze_hir::TextSpan::new(pos1, pos1 + 3), opts);
    let fix1 = acts1
        .iter()
        .find(|a| a.title.contains("Prefix"))
        .expect("unused binding quickfix");
    let patched1 = apply_edits(s1, &fix1.edits);
    assert!(
        patched1.contains("val: _val = sideEffect()"),
        "got: {patched1}"
    );
    let j1 = run_node_json(&patched1);
    assert_eq!(j1["ran"], 1);

    let s2 = "let calls = 0;\nfunction makeObj() { calls++; return { x: 1, fn() { return this.x; } }; }\nconst ref = makeObj().fn;\n";
    let db2 = RootDatabase::new();
    let f2 = SourceFile::new(&db2, PathBuf::from("/ca2.js"), FileKind::Js, s2.into());
    let pos2 = s2.find("makeObj().fn").expect("makeObj().fn") as u32;
    let acts2 = code_actions(&db2, f2, lyze_hir::TextSpan::new(pos2, pos2 + 12), opts);
    for a in &acts2 {
        let patched = apply_edits(s2, &a.edits);
        assert!(
            !patched.contains(".bind(makeObj())"),
            "must never double-evaluate impure receiver: {patched}"
        );
    }

    let s3 = "async function asyncOp(x) { return x; }\nclass C { async m(arr) { arr.map(x => { asyncOp(x); return x; }); } }\n";
    let db3 = RootDatabase::new();
    let f3 = SourceFile::new(&db3, PathBuf::from("/ca3.js"), FileKind::Js, s3.into());
    let pos3 = s3.find("asyncOp(x)").expect("asyncOp") as u32;
    let acts3 = code_actions(&db3, f3, lyze_hir::TextSpan::new(pos3, pos3 + 10), opts);
    for a in &acts3 {
        let patched = apply_edits(s3, &a.edits);
        assert!(
            !patched.contains("arr.map(x => { await asyncOp(x)"),
            "must never insert await inside non-async callback: {patched}"
        );
    }
}

#[test]
fn attack_14_object_create_null_prototype_and_template_throw() {
    let src = r#"
const d = Object.create(null);
export const has = d.hasOwnProperty("x");
export const s = `${d}`;
"#;
    let diags = check_js("/rt14.js", src, strict_opts());
    assert!(
        diags.iter().any(|(c, _)| c == "property-not-found"),
        "expected property-not-found for d.hasOwnProperty, got {diags:?}"
    );
    assert!(
        diags.iter().any(|(c, _)| c == "always-throws"),
        "expected always-throws TypeError for template interpolation of Object.create(null), got {diags:?}"
    );
}

#[test]
fn attack_15_json_bigint_string_at_and_query_selector_all() {
    let js_src = r#"
export const j = JSON.stringify(1n);
export const ch = "abc".at(99).toUpperCase();
"#;
    let js_diags = check_js("/rt15.js", js_src, strict_opts());
    assert!(
        js_diags
            .iter()
            .any(|(c, m)| c == "always-throws" && m.contains("TypeError")),
        "expected always-throws TypeError for JSON.stringify(1n), got {js_diags:?}"
    );
    assert!(
        js_diags.iter().any(|(c, _)| c == "nullable-access"),
        "expected nullable-access for \"abc\".at(99).toUpperCase(), got {js_diags:?}"
    );

    let html_src = r#"<!doctype html><html><body><script>
const xs = document.querySelectorAll(".item").map(x => x);
</script></body></html>"#;
    let html_diags = check_html("/rt15.html", html_src, strict_opts());
    assert!(
        html_diags.iter().any(|(c, _)| c == "property-not-found"),
        "expected property-not-found for NodeList.map, got {html_diags:?}"
    );
}

#[test]
fn attack_16_ecma262_early_errors_and_wpt_importmap() {
    let early_cases = [
        ("super in base", "class Base { constructor() { super(); } }"),
        (
            "undeclared private",
            "class C { m() { return this.#nope; } }",
        ),
        (
            "strict duplicate param",
            "function f(a, a) { \"use strict\"; return a; }",
        ),
    ];
    for (label, src) in early_cases {
        let diags = check_js("/rt16.js", src, strict_opts());
        assert!(
            diags
                .iter()
                .any(|(c, _)| c == "js-syntax" || c == "syntax-error"),
            "expected syntax diagnostic for {label}, got {diags:?}"
        );
    }

    let html_post_module = r#"<!doctype html><html><head>
<script type="module">export const x = 1;</script>
<script type="importmap">{"imports":{"a":"./a.js"}}</script>
</head></html>"#;
    let mut pm_db = RootDatabase::new();
    pm_db.set_workspace_root(PathBuf::from("/wpt_pm"));
    let pm_fh = pm_db.set_file(
        PathBuf::from("/wpt_pm/index.html"),
        FileKind::Html,
        Arc::<str>::from(html_post_module),
        Durability::LOW,
    );
    let pm_diags = check_file_with_options(&pm_db, pm_fh, strict_opts());
    assert!(
        pm_diags
            .iter()
            .any(|d| d.message.to_lowercase().contains("import")),
        "expected importmap-after-module diagnostic, got {pm_diags:?}"
    );
    let _ = parse_html(html_post_module);

    let mut db = RootDatabase::new();
    db.set_workspace_root(PathBuf::from("/wpt"));
    let html_tombstone = r#"<!doctype html><html><head>
<script type="importmap">{"imports":{"pkg/":"./vendor/","pkg/secret/":null}}</script>
</head><body><script type="module" src="./main.js"></script></body></html>"#;
    let fh = db.set_file(
        PathBuf::from("/wpt/index.html"),
        FileKind::Html,
        Arc::<str>::from(html_tombstone),
        Durability::LOW,
    );
    let doc_map = document_import_map(&db, fh);
    assert!(
        doc_map
            .map
            .imports
            .iter()
            .any(|(k, v)| k.as_ref() == "pkg/secret/" && v.is_empty()),
        "expected null tombstone entry for pkg/secret/, got {:?}",
        doc_map.map.imports
    );
    let fm = db.set_file(
        PathBuf::from("/wpt/main.js"),
        FileKind::Js,
        Arc::<str>::from("import 'pkg/secret/x.js';\nimport 'pkg/../escape.mjs';\n"),
        Durability::LOW,
    );
    let diags = check_file_with_options(&db, fm, strict_opts());
    assert!(
        diags.iter().any(|d| d.message.contains("pkg/secret/x.js")
            || d.code.to_string().contains("resolve")
            || d.code.to_string().contains("module")),
        "expected importmap resolution diagnostic for tombstoned/escaped specifiers, got {diags:?}"
    );
}
