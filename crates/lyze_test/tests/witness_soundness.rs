use std::path::PathBuf;
use std::process::Command;

use lyze_db::{FileKind, JsUnit, RootDatabase, SourceFile};
use lyze_hir::{unit_hir, unit_source_map};
use lyze_types::{InferOptions, infer_unit};
use lyze_witness::{TypeDescriptor, compile_witness_module};
use serde_json::Value;

fn workspace_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("crates dir")
        .parent()
        .expect("workspace root")
        .to_path_buf()
}

fn compile_js(src: &str, strict: bool) -> lyze_witness::WitnessUnit {
    let db = RootDatabase::new();
    let file = SourceFile::new(
        &db,
        PathBuf::from("/witness_test.js"),
        FileKind::Js,
        src.into(),
    );
    let unit = JsUnit::Standalone(file);
    let hir = unit_hir(&db, unit);
    let sm = unit_source_map(&db, unit);
    let res = infer_unit(
        &hir,
        &InferOptions {
            strict,
            strict_null: strict,
            ..InferOptions::default()
        },
    );
    compile_witness_module(1, src, &hir, &sm, &res)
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
        "node failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    let stdout = String::from_utf8_lossy(&output.stdout);
    let last_line = stdout.lines().last().expect("node json line");
    serde_json::from_str(last_line).expect("parse node json output")
}

fn witness_rt_url() -> String {
    let rt = workspace_root().join("tools").join("witness_rt.mjs");
    format!("file://{}", rt.display())
}

#[test]
fn total_ast_v8_witness_zero_violations_and_identical_output() {
    let js = r#"
const out = [];
let sum = 0;
for (let i = 0; i < 40; i++) {
  const sq = i * i;
  const label = i % 2 === 0 ? "even" : "odd";
  if (label === "even") {
    sum += sq;
  } else {
    sum -= i;
  }
}
out.push(sum);

const negZero = -0;
out.push(Object.is(negZero, -0));
out.push(Number.isNaN(0 / 0));

const big = 12345678901234567890n + 10n;
out.push(big.toString());

const np = Object.create(null);
np.x = 42;
out.push(np.x);

const frz = Object.freeze({ a: 1, b: "ok" });
out.push(frz.a, frz.b);

function makeAdder(base) {
  return (x) => base + x;
}
const add5 = makeAdder(5);
for (let k = 0; k < 20; k++) {
  out.push(add5(k));
}

const optObj = Math.random() > 2 ? { nested: { val: 99 } } : null;
out.push(optObj?.nested.val ?? -1);

class Base {
  #secret = 7;
  constructor(v) {
    this.v = v;
  }
  getSecret() {
    return this.#secret;
  }
  compute(n) {
    return this.v + n + this.getSecret();
  }
}
class Derived extends Base {
  constructor(v) {
    super(v * 2);
  }
  compute(n) {
    return super.compute(n) + 1;
  }
}
const d = new Derived(3);
out.push(d.compute(4));

const [p, q] = [10, 20];
const { a: da, b: db } = { a: "hi", b: true };
out.push(p + q, da, db);

const pVal = await Promise.resolve("async-ok");
out.push(pVal);

console.log(JSON.stringify({ out, stats: globalThis.__lyzeStats ?? null }));
"#;

    let orig = run_node_json(js);
    let orig_out = orig["out"].clone();

    let witness = compile_js(js, true);
    let manifest_json = witness.manifest_json().expect("serialize manifest");
    assert!(
        witness.manifest.wrapped_expr_count >= 50,
        "expected >= 50 wrapped expressions, got {}",
        witness.manifest.wrapped_expr_count
    );

    let rt_url = witness_rt_url();
    let wrapped = format!(
        "import {rt_url:?};\nglobalThis.__lyzeLoadManifest({manifest_json});\n{}\n",
        witness.instrumented_code
    );
    let inst = run_node_json(&wrapped);

    assert_eq!(
        inst["out"], orig_out,
        "instrumented output diverged from original V8 output"
    );
    let checked = inst["stats"]["checked"].as_u64().unwrap_or(0);
    let violations = inst["stats"]["violations"]
        .as_array()
        .cloned()
        .unwrap_or_default();
    assert!(
        checked >= 500,
        "expected >= 500 dynamic witness checks, got {checked}"
    );
    assert!(
        violations.is_empty(),
        "expected 0 witness violations, got {}: {violations:?}",
        violations.len()
    );
}

#[test]
fn witness_negative_tamper_catches_all_four_and_never_invokes_getters() {
    let rt_url = witness_rt_url();

    let js = r#"
const negZero = -0;
const n = 11;
const pr = Promise.resolve(42);
let getterCalls = 0;
const obj = {
  x: "wrong",
  get sideEffect() {
    getterCalls += 1;
    return 1;
  },
};
globalThis.__lyzeW(9, 0, negZero);
globalThis.__lyzeW(9, 1, n);
globalThis.__lyzeW(9, 2, pr);
globalThis.__lyzeW(9, 3, obj);
await pr;
await new Promise((r) => setTimeout(r, 0));
console.log(JSON.stringify({ getterCalls, stats: globalThis.__lyzeStats }));
"#;

    let manifest = lyze_witness::WitnessManifest {
        unit_id: 9,
        types: vec![
            TypeDescriptor::NumberLit {
                bits_hex: "0000000000000000".to_string(),
                is_neg_zero: false,
                is_nan: false,
            },
            TypeDescriptor::RefinedNumber {
                intervals: vec![lyze_witness::NumIntervalDesc {
                    lo: lyze_witness::BoundDesc::FiniteHex(format!("{:016x}", 0.0f64.to_bits())),
                    lo_inc: true,
                    hi: lyze_witness::BoundDesc::FiniteHex(format!("{:016x}", 10.0f64.to_bits())),
                    hi_inc: true,
                }],
                is_int: true,
                nan_allowed: false,
                pos_zero: true,
                neg_zero: true,
            },
            TypeDescriptor::String,
            TypeDescriptor::Promise { inner: 2 },
            TypeDescriptor::Number,
            TypeDescriptor::Object {
                null_proto: false,
                frozen: false,
                nominal_name: None,
                props: vec![
                    lyze_witness::PropDesc {
                        name: "x".to_string(),
                        ty: 4,
                        optional: false,
                    },
                    lyze_witness::PropDesc {
                        name: "sideEffect".to_string(),
                        ty: 2,
                        optional: false,
                    },
                ],
            },
        ],
        expr_types: vec![0, 1, 3, 5],
        binding_types: Vec::new(),
        call_throws_never: Vec::new(),
        unreachable_count: 0,
        wrapped_expr_count: 4,
    };
    let manifest_json = serde_json::to_string(&manifest).expect("serialize tamper manifest");
    let script =
        format!("import {rt_url:?};\nglobalThis.__lyzeLoadManifest({manifest_json});\n{js}\n");
    let res = run_node_json(&script);

    assert_eq!(
        res["getterCalls"].as_u64().unwrap_or(99),
        0,
        "witness runtime must never invoke getters!"
    );
    let violations = res["stats"]["violations"]
        .as_array()
        .cloned()
        .unwrap_or_default();
    assert_eq!(
        violations.len(),
        4,
        "expected exactly 4/4 tampered witness violations, got {violations:?}"
    );
}
