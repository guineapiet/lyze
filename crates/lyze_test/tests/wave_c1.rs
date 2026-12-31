use std::path::PathBuf;
use std::sync::Arc;
use std::time::Instant;

use lyze_check::check_file;
use lyze_db::{Durability, FileKind, RootDatabase};
use lyze_resolve::{ResolutionResult, ResolveMode, resolve_specifier};

fn check_single_js(name: &str, src: &str) -> Vec<lyze_check::Diagnostic> {
    let mut db = RootDatabase::new();
    let file = db.set_file(
        PathBuf::from(format!("/test/{name}")),
        FileKind::Js,
        Arc::from(src),
        Durability::LOW,
    );
    check_file(&db, file)
}

#[test]
fn c1_recursive_dts_memoizes_and_preserves_fluent_methods() {
    let mut db = RootDatabase::new();
    let mut methods = String::new();
    for i in 0..35 {
        methods.push_str(&format!("  m{i}(v: string): Command;\n"));
    }
    let dts_src = format!(
        "export class Command {{\n  constructor(name?: string);\n  name(str: string): Command;\n  version(v: string): Command;\n{methods}}}\n"
    );
    db.set_virtual_file(
        PathBuf::from("/proj/node_modules/fake-cli/package.json"),
        Arc::from(r#"{"name":"fake-cli","types":"./index.d.ts"}"#),
    );
    db.set_file(
        PathBuf::from("/proj/node_modules/fake-cli/index.d.ts"),
        FileKind::Dts,
        Arc::from(dts_src),
        Durability::HIGH,
    );
    let app = db.set_file(
        PathBuf::from("/proj/app.js"),
        FileKind::Js,
        Arc::from(
            "import { Command } from 'fake-cli';\nconst cmd = new Command('tool').name('x').version('1.0').m0('a').m10('b');\nexport const ok = cmd;\n",
        ),
        Durability::LOW,
    );
    let start = Instant::now();
    let diags = check_file(&db, app);
    let elapsed = start.elapsed();
    assert!(
        elapsed.as_millis() < 500,
        "recursive .d.ts took too long: {elapsed:?}"
    );
    assert!(diags.is_empty(), "expected clean fluent chain: {diags:?}");

    let bad = db.set_file(
        PathBuf::from("/proj/bad.js"),
        FileKind::Js,
        Arc::from(
            "import { Command } from 'fake-cli';\nconst cmd = new Command('tool').name('x');\ncmd.doesNotExist('y');\ncmd.version(123);\n",
        ),
        Durability::LOW,
    );
    let bad_diags = check_file(&db, bad);
    assert!(
        bad_diags.iter().any(|d| d.code == "property-not-found"),
        "expected property-not-found on recursive .d.ts class: {bad_diags:?}"
    );
    assert!(
        bad_diags.iter().any(|d| d.code == "type-mismatch"),
        "expected type-mismatch on recursive .d.ts method arg: {bad_diags:?}"
    );
}

#[test]
fn c1_at_types_fallback_unscoped_scoped_and_subpath() {
    let mut db = RootDatabase::new();
    db.set_virtual_file(
        PathBuf::from("/ws/node_modules/foo/package.json"),
        Arc::from(r#"{"name":"foo","main":"index.js"}"#),
    );
    db.set_file(
        PathBuf::from("/ws/node_modules/foo/index.js"),
        FileKind::Js,
        Arc::from("module.exports = {};\n"),
        Durability::HIGH,
    );
    db.set_virtual_file(
        PathBuf::from("/ws/node_modules/@types/foo/package.json"),
        Arc::from(r#"{"name":"@types/foo","types":"index.d.ts"}"#),
    );
    db.set_file(
        PathBuf::from("/ws/node_modules/@types/foo/index.d.ts"),
        FileKind::Dts,
        Arc::from("export function greet(name: string): string;\n"),
        Durability::HIGH,
    );
    db.set_virtual_file(
        PathBuf::from("/ws/node_modules/@types/acme__bar/package.json"),
        Arc::from(r#"{"name":"@types/acme__bar","types":"index.d.ts"}"#),
    );
    db.set_file(
        PathBuf::from("/ws/node_modules/@types/acme__bar/index.d.ts"),
        FileKind::Dts,
        Arc::from("export function compute(x: number): number;\n"),
        Durability::HIGH,
    );
    db.set_file(
        PathBuf::from("/ws/node_modules/@types/acme__bar/sub.d.ts"),
        FileKind::Dts,
        Arc::from("export const flag: boolean;\n"),
        Durability::HIGH,
    );
    let main = db.set_file(
        PathBuf::from("/ws/main.js"),
        FileKind::Js,
        Arc::from("export const x = 1;\n"),
        Durability::LOW,
    );
    let r_foo = resolve_specifier(&db, main, "foo", ResolveMode::Types, None);
    assert!(
        matches!(r_foo, ResolutionResult::LocalFile(ref p) if p.ends_with("@types/foo/index.d.ts")),
        "expected @types/foo/index.d.ts, got {r_foo:?}"
    );
    let r_scoped = resolve_specifier(&db, main, "@acme/bar", ResolveMode::Types, None);
    assert!(
        matches!(r_scoped, ResolutionResult::LocalFile(ref p) if p.ends_with("@types/acme__bar/index.d.ts")),
        "expected @types/acme__bar/index.d.ts, got {r_scoped:?}"
    );
    let r_sub = resolve_specifier(&db, main, "@acme/bar/sub", ResolveMode::Types, None);
    assert!(
        matches!(r_sub, ResolutionResult::LocalFile(ref p) if p.ends_with("@types/acme__bar/sub.d.ts")),
        "expected @types/acme__bar/sub.d.ts, got {r_sub:?}"
    );
}

#[test]
fn c1_dts_import_equals_and_reexport_values() {
    let mut db = RootDatabase::new();
    db.set_virtual_file(
        PathBuf::from("/ws/node_modules/@types/pkg/package.json"),
        Arc::from(r#"{"name":"@types/pkg","types":"index.d.ts"}"#),
    );
    db.set_file(
        PathBuf::from("/ws/node_modules/@types/pkg/fn.d.ts"),
        FileKind::Dts,
        Arc::from("declare function check(a: string, b: number): boolean;\nexport = check;\n"),
        Durability::HIGH,
    );
    db.set_file(
        PathBuf::from("/ws/node_modules/@types/pkg/index.d.ts"),
        FileKind::Dts,
        Arc::from("import pkgCheck = require('./fn');\nexport { pkgCheck as check };\n"),
        Durability::HIGH,
    );
    let ok = db.set_file(
        PathBuf::from("/ws/ok.js"),
        FileKind::Js,
        Arc::from("import pkg from 'pkg';\nexport const r = pkg.check('a', 1);\n"),
        Durability::LOW,
    );
    let bad = db.set_file(
        PathBuf::from("/ws/bad.js"),
        FileKind::Js,
        Arc::from("import pkg from 'pkg';\nexport const r = pkg.check(123, 'x');\nexport const m = pkg.missing();\n"),
        Durability::LOW,
    );
    let ok_diags = check_file(&db, ok);
    assert!(
        ok_diags.is_empty(),
        "expected clean import= reexport: {ok_diags:?}"
    );
    let bad_diags = check_file(&db, bad);
    assert!(
        bad_diags.iter().any(|d| d.code == "type-mismatch"),
        "expected type-mismatch from reexported import=: {bad_diags:?}"
    );
    assert!(
        bad_diags.iter().any(|d| d.code == "property-not-found"),
        "expected property-not-found from reexported import=: {bad_diags:?}"
    );
}

#[test]
fn c1_dts_cjs_default_interop_preserves_esm_error() {
    let mut db = RootDatabase::new();
    db.set_virtual_file(
        PathBuf::from("/ws/node_modules/fake-yaml/package.json"),
        Arc::from(r#"{"name":"fake-yaml","types":"./index.d.ts"}"#),
    );
    db.set_file(
        PathBuf::from("/ws/node_modules/fake-yaml/index.d.ts"),
        FileKind::Dts,
        Arc::from("export function parse(src: string): unknown;\nexport function stringify(val: unknown): string;\n"),
        Durability::HIGH,
    );
    let ok = db.set_file(
        PathBuf::from("/ws/ok.js"),
        FileKind::Js,
        Arc::from("import YAML from 'fake-yaml';\nexport const out = YAML.stringify({ a: 1 });\n"),
        Durability::LOW,
    );
    let ok_diags = check_file(&db, ok);
    assert!(
        ok_diags.is_empty(),
        "expected default import interop for .d.ts: {ok_diags:?}"
    );

    db.set_file(
        PathBuf::from("/ws/esm.mjs"),
        FileKind::Js,
        Arc::from("export const alpha = 1;\n"),
        Durability::LOW,
    );
    let bad = db.set_file(
        PathBuf::from("/ws/bad.mjs"),
        FileKind::Js,
        Arc::from("import nope from './esm.mjs';\nexport const x = nope;\n"),
        Durability::LOW,
    );
    let bad_diags = check_file(&db, bad);
    assert!(
        bad_diags.iter().any(|d| d.code == "unresolved-export"),
        "expected unresolved-export for ESM without default export: {bad_diags:?}"
    );
}

#[test]
fn c1_node_builtins_positive_and_negative() {
    let ok = check_single_js(
        "node_ok.mjs",
        r#"
import { spawn } from 'node:child_process';
import { readFile } from 'node:fs/promises';
import { readFileSync } from 'node:fs';
import { EventEmitter } from 'node:events';
import { promisify } from 'node:util';
import { Readable, pipeline } from 'node:stream';
import { pipeline as pipelineAsync } from 'node:stream/promises';
import { setTimeout as sleep } from 'node:timers/promises';
import { createContext, runInContext } from 'node:vm';

export const execPath = process.execPath;
const child = spawn('echo', { shell: true, stdio: ['ignore', 'pipe', 'pipe'] });
child.on('close', (code, signal) => { void code; void signal; });
const p = readFile('a.txt', 'utf8');
const s = readFileSync('a.txt', { encoding: 'utf8' });
const em = new EventEmitter();
em.emit('done', 1);
const fnAsync = promisify((cb) => cb(null, 1));
const stream = new Readable();
const ctx = createContext({});
const val = runInContext('1 + 1', ctx);
void p; void s; void fnAsync; void stream; void pipeline; void pipelineAsync; void sleep; void val;
"#,
    );
    assert!(ok.is_empty(), "expected clean node builtins usage: {ok:?}");

    let bad = check_single_js(
        "node_bad.mjs",
        r#"
import { spawn } from 'node:child_process';
import { readFile } from 'node:fs/promises';
import { readFileSync } from 'node:fs';
import { EventEmitter } from 'node:events';
import { promisify } from 'node:util';

spawn(123);
readFile('a.txt', 123);
readFileSync('a.txt', 123);
const em = new EventEmitter();
em.emit(123);
promisify(123);
"#,
    );
    let mismatches = bad.iter().filter(|d| d.code == "type-mismatch").count();
    assert!(
        mismatches >= 5,
        "expected >=5 type-mismatch diagnostics on invalid node calls, got {mismatches}: {bad:?}"
    );
}

#[test]
fn c1_concise_structural_object_display_truncates_large_objects() {
    let mut fields = String::new();
    for i in 0..20 {
        fields.push_str(&format!("k{i}: {i}, "));
    }
    let src = format!("const big = {{ {fields} }};\nexport const bad = big.nope;\n");
    let diags = check_single_js("big.js", &src);
    let prop_diag = diags
        .iter()
        .find(|d| d.code == "property-not-found")
        .expect("expected property-not-found");
    assert!(
        prop_diag.message.contains("... +14 more"),
        "expected truncated structural object display, got: {}",
        prop_diag.message
    );
}
