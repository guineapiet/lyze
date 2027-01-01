use std::path::PathBuf;
use std::process::Command;
use std::time::Instant;

use lyze_check::{CheckOptions, check_file_with_options};
use lyze_db::{Durability, FileKind, RootDatabase};
use lyze_resolve::{ResolutionResult, ResolveMode, resolve_specifier};
use lyze_stdlib::StdlibRegistry;

fn node_builtin_modules() -> Vec<String> {
    let out = Command::new("node")
        .args([
            "-e",
            "const m = require('node:module'); console.log(JSON.stringify(m.builtinModules));",
        ])
        .output()
        .expect("node binary required for stdlib conformance");
    assert!(out.status.success(), "node exited with {:?}", out.status);
    let stdout = String::from_utf8(out.stdout).expect("utf8 stdout");
    serde_json::from_str(stdout.trim()).expect("valid json builtinModules")
}

#[test]
fn lzs2_cold_init_and_counts() {
    let start = Instant::now();
    let reg = StdlibRegistry::global();
    let elapsed_ms = start.elapsed().as_secs_f64() * 1000.0;
    let (globals, ifaces, aliases, modules) = reg.counts();
    assert!(globals >= 900, "expected >= 900 globals, got {globals}");
    assert!(ifaces >= 1500, "expected >= 1500 interfaces, got {ifaces}");
    assert!(aliases >= 400, "expected >= 400 aliases, got {aliases}");
    assert!(modules >= 67, "expected >= 67 modules, got {modules}");
    let limit_ms = if cfg!(debug_assertions) { 600.0 } else { 15.0 };
    println!(
        "LZS2 cold init: {elapsed_ms:.2}ms ({globals} globals, {ifaces} interfaces, {aliases} aliases, {modules} modules)"
    );
    assert!(
        elapsed_ms < limit_ms,
        "LZS2 cold init took {elapsed_ms:.2}ms (limit {limit_ms:.2}ms)"
    );
}

#[test]
fn all_node_v26_builtin_modules_resolve_without_external_url() {
    let builtins = node_builtin_modules();
    assert!(
        builtins.len() >= 60,
        "expected >= 60 node builtins, got {}",
        builtins.len()
    );

    let mut db = RootDatabase::default();
    let entry = db.set_file(
        PathBuf::from("/proj/index.mjs"),
        FileKind::Js,
        "",
        Durability::LOW,
    );

    for raw in &builtins {
        let prefixed = if raw.starts_with("node:") {
            raw.clone()
        } else {
            format!("node:{raw}")
        };
        let canonical = raw.strip_prefix("node:").unwrap_or(raw.as_str());
        let res = resolve_specifier(&db, entry, &prefixed, ResolveMode::Esm, None);
        assert_eq!(
            res,
            ResolutionResult::NodeBuiltin(canonical.into()),
            "expected NodeBuiltin for {prefixed}, got {res:?}"
        );
        if !raw.starts_with("node:") {
            let bare_res = resolve_specifier(&db, entry, raw, ResolveMode::Esm, None);
            assert_eq!(
                bare_res,
                ResolutionResult::NodeBuiltin(canonical.into()),
                "expected bare NodeBuiltin for {raw}, got {bare_res:?}"
            );
            let cjs_res = resolve_specifier(&db, entry, raw, ResolveMode::Cjs, None);
            assert_eq!(
                cjs_res,
                ResolutionResult::NodeBuiltin(canonical.into()),
                "expected CJS NodeBuiltin for {raw}, got {cjs_res:?}"
            );
        }
    }
}

#[test]
fn invalid_node_specifier_and_html_node_import_fail() {
    let mut db = RootDatabase::default();
    let entry = db.set_file(
        PathBuf::from("/proj/app.mjs"),
        FileKind::Js,
        "import 'node:definitely_not_a_builtin';\n",
        Durability::LOW,
    );
    let diags = check_file_with_options(&db, entry, CheckOptions::default());
    assert!(
        diags.iter().any(|d| d.code == "unresolved-import"),
        "expected unresolved-import for invalid node: specifier, got {diags:?}"
    );

    let html = db.set_file(
        PathBuf::from("/proj/index.html"),
        FileKind::Html,
        "<script type=\"module\">import fs from 'node:fs'; console.log(fs);</script>",
        Durability::LOW,
    );
    let html_diags = check_file_with_options(&db, html, CheckOptions::default());
    assert!(
        html_diags.iter().any(|d| d.code == "unresolved-import"),
        "expected unresolved-import for node:fs in HTML without importmap, got {html_diags:?}"
    );
}

#[test]
fn node_http_fs_buffer_and_dom_conformance() {
    let mut db = RootDatabase::default();
    let src = "\
import http from 'node:http';
import { readFile } from 'node:fs/promises';
const server = http.createServer((req, res) => {
  void req.url;
  res.end('ok');
});
void server;
async function load() {
  const text = await readFile('a.txt', 'utf8');
  return text.trim();
}
void load;
const b1 = Buffer.from('hi', 'utf8');
const b2 = Buffer.concat([Buffer.alloc(4), b1]);
void b2;
function checkBuf(x) {
  if (Buffer.isBuffer(x)) {
    return x.subarray(0, 1);
  }
  return null;
}
void checkBuf;
const m = /a/.exec('a');
if (m && m.groups !== undefined) {
  void m.groups;
}
document.querySelectorAll('.item').forEach((el) => {
  el.getAttribute('id');
  el.classList.add('on');
});
";
    let file = db.set_file(
        PathBuf::from("/proj/check.mjs"),
        FileKind::Js,
        src,
        Durability::LOW,
    );
    let diags = check_file_with_options(&db, file, CheckOptions::default());
    let bad: Vec<_> = diags
        .iter()
        .filter(|d| {
            matches!(
                d.code,
                "unresolved-import" | "impossible-comparison" | "unresolved-reference"
            )
        })
        .collect();
    assert!(
        bad.is_empty(),
        "unexpected conformance diagnostics: {bad:?}"
    );
}

#[test]
fn url_create_object_url_hover() {
    let mut db = RootDatabase::default();
    let text = "const blob = new Blob(['x']);\nconst u = URL.createObjectURL(blob);\nvoid u;\n";
    let file = db.set_file(
        PathBuf::from("/proj/url.js"),
        FileKind::Js,
        text,
        Durability::LOW,
    );
    let offset = text.find("createObjectURL").expect("offset") as u32 + 2;
    let h = lyze_ide::hover(&db, file, offset).expect("expected hover for URL.createObjectURL");
    assert!(
        h.contents.contains("createObjectURL"),
        "expected createObjectURL in hover: {}",
        h.contents
    );
}

#[test]
fn esm_vs_cjs_scope_globals() {
    let mut db = RootDatabase::default();
    db.set_file(
        PathBuf::from("/proj/dep.js"),
        FileKind::Js,
        "export const x = 1;\n",
        Durability::LOW,
    );
    let esm = db.set_file(
        PathBuf::from("/proj/mod.js"),
        FileKind::Js,
        "import { x } from './dep.js';\nconsole.log(x, __dirname);\n",
        Durability::LOW,
    );
    let esm_diags = check_file_with_options(&db, esm, CheckOptions::default());
    assert!(
        esm_diags
            .iter()
            .any(|d| d.code == "unresolved-reference" && d.message.contains("__dirname")),
        "expected unresolved-reference for __dirname in ESM, got {esm_diags:?}"
    );

    let cjs = db.set_file(
        PathBuf::from("/proj/mod.cjs"),
        FileKind::Js,
        "console.log(__dirname);\nmodule.exports = 1;\n",
        Durability::LOW,
    );
    let cjs_diags = check_file_with_options(&db, cjs, CheckOptions::default());
    assert!(
        !cjs_diags.iter().any(|d| d.code == "unresolved-reference"),
        "unexpected unresolved-reference in CJS, got {cjs_diags:?}"
    );
}

#[test]
fn node_all_67_builtin_modules_own_keys_reflection() {
    let modules = node_builtin_modules();
    assert!(
        modules.len() >= 67,
        "expected >= 67 node builtins, got {}",
        modules.len()
    );
    let script = format!(
        "const mods = {}; const out = {{}}; for (const m of mods) {{ try {{ const spec = m.startsWith('node:') ? m : 'node:' + m; const mod = require(spec); out[m] = (mod && (typeof mod === 'object' || typeof mod === 'function')) ? Object.keys(mod) : []; }} catch (e) {{ out[m] = []; }} }} console.log(JSON.stringify(out));",
        serde_json::to_string(&modules).expect("json modules")
    );
    let out = Command::new("node")
        .args(["-e", &script])
        .output()
        .expect("node binary required");
    assert!(out.status.success(), "node failed: {:?}", out.status);
    let map: std::collections::BTreeMap<String, Vec<String>> =
        serde_json::from_slice(&out.stdout).expect("valid reflection json");
    let reg = StdlibRegistry::global();
    let mut missing: Vec<String> = Vec::new();
    for raw in &modules {
        let m = raw.strip_prefix("node:").unwrap_or(raw.as_str());
        let std_mod = reg
            .lookup_module(m)
            .unwrap_or_else(|| panic!("missing module {m} in LZS2"));
        let keys = map
            .get(raw)
            .unwrap_or_else(|| panic!("missing reflection keys for module {raw}"));
        assert!(
            !std_mod.exports.is_empty() || std_mod.default_ty.is_some(),
            "module {m} has no exports and no default_ty"
        );
        for key in keys {
            if key.starts_with('_') || key == "default" {
                continue;
            }
            if !std_mod.exports.iter().any(|e| reg.str_at(e.name) == key) {
                missing.push(format!("{m}.{key}"));
            }
        }
    }
    assert!(
        missing.is_empty(),
        "missing {} reflected Node keys in LZS2: {:?}",
        missing.len(),
        missing
    );

    let mut import_lines = Vec::new();
    let mut access_lines = Vec::new();
    for (idx, raw) in modules.iter().enumerate() {
        let m = raw.strip_prefix("node:").unwrap_or(raw.as_str());
        let keys = &map[raw];
        import_lines.push(format!("import * as m{idx} from 'node:{m}';"));
        for key in keys {
            if key.starts_with('_') || key == "default" {
                continue;
            }
            access_lines.push(format!("void m{idx}.{key};"));
        }
    }
    let full_src = format!("{}\n{}\n", import_lines.join("\n"), access_lines.join("\n"));
    let mut e2e_db = RootDatabase::default();
    let e2e_file = e2e_db.set_file(
        PathBuf::from("/proj/all_67_node.mjs"),
        FileKind::Js,
        full_src,
        Durability::LOW,
    );
    let e2e_diags = check_file_with_options(
        &e2e_db,
        e2e_file,
        CheckOptions {
            strict: true,
            ..CheckOptions::default()
        },
    );
    let e2e_bad: Vec<_> = e2e_diags
        .iter()
        .filter(|d| matches!(d.code, "unresolved-import" | "property-not-found"))
        .collect();
    assert!(
        e2e_bad.is_empty(),
        "end-to-end strict check across all 67 Node v26 modules failed ({}): {:?}",
        e2e_bad.len(),
        e2e_bad
    );

    let mut db = RootDatabase::default();
    let src = "\
import path from 'node:path';
import posix from 'node:path/posix';
import assert from 'node:assert/strict';
assert(true);
assert.ok(1);
assert.equal(1, 1);
assert.notEqual(1, 2);
assert.deepEqual({ a: 1 }, { a: 1 });
assert.match('hello', /ell/);
void path.posix.join('a', 'b');
void posix.dirname('/a/b');
const AudioCtx = window.AudioContext || window.webkitAudioContext;
const ctx = new AudioCtx();
void ctx;
";
    let file = db.set_file(
        PathBuf::from("/proj/reflect.mjs"),
        FileKind::Js,
        src,
        Durability::LOW,
    );
    let diags = check_file_with_options(&db, file, CheckOptions::default());
    let bad: Vec<_> = diags
        .iter()
        .filter(|d| matches!(d.code, "property-not-found" | "not-callable"))
        .collect();
    assert!(
        bad.is_empty(),
        "unexpected path/assert/window reflection diagnostics: {bad:?}"
    );
}

#[test]
fn all_node_v26_public_module_exports_resolve() {
    let probe = r#"
import { builtinModules, createRequire } from 'node:module';
const req = createRequire(import.meta.url);
const results = [];
for (const mod of builtinModules) {
  if (mod.startsWith('node:') || mod.startsWith('_') || mod.includes('/_')) continue;
  let ns;
  try {
    ns = req(mod);
  } catch {
    continue;
  }
  if (!ns || (typeof ns !== 'object' && typeof ns !== 'function')) continue;
  const props = [];
  for (const k of Object.getOwnPropertyNames(ns)) {
    if (k.startsWith('_') || k === 'default' || k === '__esModule') continue;
    if (k === 'length' || k === 'name' || k === 'prototype' || k === 'arguments' || k === 'caller') continue;
    if (!/^[A-Za-z$][A-Za-z0-9_$]*$/.test(k)) continue;
    props.push(k);
  }
  if (props.length > 0) results.push({ mod, props });
}
console.log(JSON.stringify(results));
"#;
    let out = Command::new("node")
        .arg("--input-type=module")
        .arg("-e")
        .arg(probe)
        .output()
        .expect("run node");
    assert!(out.status.success(), "node probe failed");
    let mods: Vec<serde_json::Value> =
        serde_json::from_str(&String::from_utf8_lossy(&out.stdout)).expect("parse json");

    let mut total_exports = 0usize;
    let mut missing = Vec::new();
    for entry in &mods {
        let mod_name = entry["mod"].as_str().expect("mod name");
        let props = entry["props"].as_array().expect("props array");
        let mut lines = vec![format!("import * as ns from 'node:{mod_name}';")];
        for p in props {
            let pname = p.as_str().expect("prop name");
            total_exports += 1;
            lines.push(format!("void ns.{pname};"));
        }
        let src = lines.join("\n");
        let mut db = RootDatabase::default();
        let file = db.set_file(
            PathBuf::from(format!("/proj/node_exp_{}.mjs", mod_name.replace('/', "_"))),
            FileKind::Js,
            src.as_str(),
            Durability::LOW,
        );
        let diags = check_file_with_options(&db, file, CheckOptions::default());
        for d in diags {
            if d.code == "property-not-found" {
                missing.push(format!("node:{mod_name}: {}", d.message));
            }
        }
    }
    eprintln!(
        "Node v26 exports checked: {total_exports} across {} modules, missing={}",
        mods.len(),
        missing.len()
    );
    assert!(
        missing.is_empty(),
        "missing Node v26 exports ({}):\n{}",
        missing.len(),
        missing.join("\n")
    );
}

#[test]
fn mdn_exceptions_surface_in_ide_hover_and_dom_pack_materializes() {
    let cases = [
        ("fetch('/a');", 0u32, "may reject"),
        ("function f(s) { atob(s); }", 16u32, "InvalidCharacterError"),
        ("atob('YQ==');", 0u32, "throws: never"),
        (
            "function f(x) { structuredClone(x); }",
            16u32,
            "DataCloneError",
        ),
        ("JSON.parse('{}');", 5u32, "SyntaxError"),
        (
            "localStorage.setItem('a', 'b');",
            13u32,
            "QuotaExceededError",
        ),
        (
            "function g(n) { (1.5).toExponential(n); }",
            22u32,
            "RangeError",
        ),
        ("(1.5).toExponential(2);", 6u32, "throws: never"),
    ];
    for (src, offset, expected_sub) in cases {
        let mut db = RootDatabase::default();
        let file = db.set_file(
            PathBuf::from("/proj/hover_exc.js"),
            FileKind::Js,
            src,
            Durability::LOW,
        );
        let hov = lyze_ide::hover(&db, file, offset)
            .unwrap_or_else(|| panic!("expected hover for `{src}` at {offset}"));
        assert!(
            hov.contents.contains(expected_sub),
            "expected `{expected_sub}` in hover for `{src}`, got:\n{}",
            hov.contents
        );
    }
}
