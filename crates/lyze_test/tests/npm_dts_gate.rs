use std::path::PathBuf;
use std::sync::Arc;
use std::time::Instant;

use lyze_check::check_file;
use lyze_db::{Durability, FileKind, RootDatabase};

#[test]
fn gate_p3_generic_fluent_dts_with_this_returns() {
    let mut db = RootDatabase::new();
    let mut methods = String::new();
    for i in 0..40 {
        methods.push_str(&format!("  opt{i}(flag: string): this;\n"));
    }
    let dts_src = format!(
        "export class Command<Args = [], Opts = {{}}> {{\n\
         \x20 constructor(name?: string);\n\
         \x20 name(str: string): this;\n\
         \x20 version(v: string): this;\n\
         \x20 description(d: string): this;\n\
         {methods}\
         \x20 parse(argv?: string[]): this;\n\
         }}\n"
    );
    db.set_virtual_file(
        PathBuf::from("/p3/node_modules/fake-commander/package.json"),
        Arc::from(r#"{"name":"fake-commander","types":"./index.d.ts"}"#),
    );
    db.set_file(
        PathBuf::from("/p3/node_modules/fake-commander/index.d.ts"),
        FileKind::Dts,
        Arc::from(dts_src),
        Durability::HIGH,
    );
    let ok_app = db.set_file(
        PathBuf::from("/p3/ok.js"),
        FileKind::Js,
        Arc::from(
            "import { Command } from 'fake-commander';\n\
             const cmd = new Command('cli').name('cli').version('1.0.0').description('d').opt0('a').opt19('b').opt39('c').parse(['node']);\n\
             export const out = cmd;\n",
        ),
        Durability::LOW,
    );
    let start = Instant::now();
    let ok_diags = check_file(&db, ok_app);
    let elapsed = start.elapsed();
    let limit_ms = if cfg!(debug_assertions) { 1000 } else { 200 };
    assert!(
        elapsed.as_millis() < limit_ms,
        "fluent generic .d.ts took too long: {elapsed:?}"
    );
    assert!(
        ok_diags.is_empty(),
        "expected 0 diagnostics on valid fluent chain, got: {ok_diags:?}"
    );

    let bad_app = db.set_file(
        PathBuf::from("/p3/bad.js"),
        FileKind::Js,
        Arc::from(
            "import { Command } from 'fake-commander';\n\
             const cmd = new Command('cli').name(123);\n\
             cmd.noSuchMethod();\n",
        ),
        Durability::LOW,
    );
    let bad_diags = check_file(&db, bad_app);
    assert!(
        bad_diags.iter().any(|d| d.code == "type-mismatch"),
        "expected type-mismatch for wrong arg type, got: {bad_diags:?}"
    );
    assert!(
        bad_diags.iter().any(|d| d.code == "property-not-found"),
        "expected property-not-found for missing method, got: {bad_diags:?}"
    );
}

#[test]
fn gate_p3_reexport_dag_dts_esm_and_cjs() {
    let mut db = RootDatabase::new();
    db.set_virtual_file(
        PathBuf::from("/p3y/node_modules/fake-yaml/package.json"),
        Arc::from(r#"{"name":"fake-yaml","main":"./index.js","types":"./index.d.ts"}"#),
    );
    db.set_file(
        PathBuf::from("/p3y/node_modules/fake-yaml/types.d.ts"),
        FileKind::Dts,
        Arc::from(
            "export interface Document {\n\
             \x20 contents: string;\n\
             \x20 toString(): string;\n\
             }\n\
             export function parse(src: string): Document;\n",
        ),
        Durability::HIGH,
    );
    db.set_file(
        PathBuf::from("/p3y/node_modules/fake-yaml/index.d.ts"),
        FileKind::Dts,
        Arc::from("export { Document, parse } from './types';\n"),
        Durability::HIGH,
    );
    let esm = db.set_file(
        PathBuf::from("/p3y/esm.js"),
        FileKind::Js,
        Arc::from(
            "import * as YAML from 'fake-yaml';\n\
             export const doc = YAML.parse('a: 1');\n\
             export const text = doc.toString();\n",
        ),
        Durability::LOW,
    );
    let cjs = db.set_file(
        PathBuf::from("/p3y/cjs.cjs"),
        FileKind::Js,
        Arc::from(
            "const YAML = require('fake-yaml');\n\
             const doc = YAML.parse('a: 1');\n\
             const bad = YAML.parse(42);\n\
             module.exports = { doc, bad };\n",
        ),
        Durability::LOW,
    );
    let esm_diags = check_file(&db, esm);
    assert!(
        esm_diags.is_empty(),
        "expected 0 ESM diagnostics, got: {esm_diags:?}"
    );
    let cjs_diags = check_file(&db, cjs);
    assert!(
        cjs_diags.iter().any(|d| d.code == "type-mismatch"),
        "expected CJS require() .d.ts type-mismatch on YAML.parse(42), got: {cjs_diags:?}"
    );
}

#[test]
fn gate_p3_at_types_import_equals_export_equals() {
    let mut db = RootDatabase::new();
    db.set_virtual_file(
        PathBuf::from("/p3t/node_modules/@types/fake-ws/package.json"),
        Arc::from(r#"{"name":"@types/fake-ws","types":"./index.d.ts"}"#),
    );
    db.set_file(
        PathBuf::from("/p3t/node_modules/@types/fake-ws/ws.d.ts"),
        FileKind::Dts,
        Arc::from(
            "declare class WebSocket {\n\
             \x20 constructor(address: string);\n\
             \x20 send(data: string): void;\n\
             }\n\
             export = WebSocket;\n",
        ),
        Durability::HIGH,
    );
    db.set_file(
        PathBuf::from("/p3t/node_modules/@types/fake-ws/index.d.ts"),
        FileKind::Dts,
        Arc::from("import WebSocket = require('./ws');\nexport = WebSocket;\n"),
        Durability::HIGH,
    );
    let esm = db.set_file(
        PathBuf::from("/p3t/app.js"),
        FileKind::Js,
        Arc::from(
            "import WebSocket from 'fake-ws';\n\
             const sock = new WebSocket('wss://example.com');\n\
             sock.send('hello');\n\
             sock.send(123);\n",
        ),
        Durability::LOW,
    );
    let diags = check_file(&db, esm);
    assert!(
        diags.iter().any(|d| d.code == "type-mismatch"),
        "expected type-mismatch for sock.send(123) via @types/*, got: {diags:?}"
    );
}

#[test]
fn gate_p3_pathological_recursive_generic_bomb_terminates_fast() {
    let mut db = RootDatabase::new();
    db.set_virtual_file(
        PathBuf::from("/p3b/node_modules/fake-bomb/package.json"),
        Arc::from(r#"{"name":"fake-bomb","types":"./index.d.ts"}"#),
    );
    db.set_file(
        PathBuf::from("/p3b/node_modules/fake-bomb/index.d.ts"),
        FileKind::Dts,
        Arc::from(
            "export interface Bomb<T> {\n\
             \x20 a: Bomb<Bomb<T>>;\n\
             \x20 b: Bomb<[T, T]>;\n\
             }\n\
             export declare const boom: Bomb<string>;\n",
        ),
        Durability::HIGH,
    );
    let app = db.set_file(
        PathBuf::from("/p3b/app.js"),
        FileKind::Js,
        Arc::from("import { boom } from 'fake-bomb';\nexport const x = boom.a;\n"),
        Durability::LOW,
    );
    let start = Instant::now();
    let _diags = check_file(&db, app);
    let elapsed = start.elapsed();
    let limit_ms = if cfg!(debug_assertions) { 1000 } else { 200 };
    assert!(
        elapsed.as_millis() < limit_ms,
        "recursive generic bomb must terminate via deterministic fuel in <{limit_ms}ms, got: {elapsed:?}"
    );
}

#[test]
fn gate_p3_cyclic_generic_yaml_dts_latency_and_precision() {
    let mut db = RootDatabase::new();
    db.set_virtual_file(
        PathBuf::from("/p3c/node_modules/fake-yaml-cyc/package.json"),
        Arc::from(r#"{"name":"fake-yaml-cyc","types":"./index.d.ts"}"#),
    );
    db.set_file(
        PathBuf::from("/p3c/node_modules/fake-yaml-cyc/node.d.ts"),
        FileKind::Dts,
        Arc::from(
            "import type { YAMLMap } from './map';\n\
             import type { YAMLSeq } from './seq';\n\
             import type { Pair } from './pair';\n\
             export interface Node<T = unknown> {\n\
               comment?: string | null;\n\
               clone(): Node<T>;\n\
               toMap(): YAMLMap<string, Node<T>>;\n\
               toSeq(): YAMLSeq<Node<T>>;\n\
               toPair(): Pair<Node<T>, Node<T>>;\n\
             }\n",
        ),
        Durability::HIGH,
    );
    db.set_file(
        PathBuf::from("/p3c/node_modules/fake-yaml-cyc/pair.d.ts"),
        FileKind::Dts,
        Arc::from(
            "import type { Node } from './node';\n\
             export class Pair<K = unknown, V = unknown> {\n\
               key: K;\n\
               value: V | null;\n\
               constructor(key: K, value?: V | null);\n\
               clone(): Pair<K, V>;\n\
               toNode(): Node<V>;\n\
             }\n",
        ),
        Durability::HIGH,
    );
    db.set_file(
        PathBuf::from("/p3c/node_modules/fake-yaml-cyc/map.d.ts"),
        FileKind::Dts,
        Arc::from(
            "import type { Node } from './node';\n\
             import type { Pair } from './pair';\n\
             import type { Document } from './doc';\n\
             export class YAMLMap<K = unknown, V = unknown> {\n\
               items: Pair<K, V>[];\n\
               add(pair: Pair<K, V>): void;\n\
               get(key: unknown): V | undefined;\n\
               set(key: K, value: V): void;\n\
               clone(): YAMLMap<K, V>;\n\
               toDoc(): Document<Node<V>>;\n\
             }\n",
        ),
        Durability::HIGH,
    );
    db.set_file(
        PathBuf::from("/p3c/node_modules/fake-yaml-cyc/seq.d.ts"),
        FileKind::Dts,
        Arc::from(
            "import type { Node } from './node';\n\
             import type { YAMLMap } from './map';\n\
             export class YAMLSeq<T = unknown> {\n\
               items: T[];\n\
               add(value: T): void;\n\
               clone(): YAMLSeq<T>;\n\
               asMap(): YAMLMap<string, Node<T>>;\n\
             }\n",
        ),
        Durability::HIGH,
    );
    db.set_file(
        PathBuf::from("/p3c/node_modules/fake-yaml-cyc/doc.d.ts"),
        FileKind::Dts,
        Arc::from(
            "import type { Node } from './node';\n\
             import type { YAMLMap } from './map';\n\
             import type { YAMLSeq } from './seq';\n\
             import type { Pair } from './pair';\n\
             export class Document<Contents extends Node = Node> {\n\
               contents: Contents | null;\n\
               clone(): Document<Contents>;\n\
               createPair<K = unknown, V = unknown>(k: K, v: V): Pair<K, V>;\n\
               asMap(): YAMLMap<string, Contents>;\n\
               asSeq(): YAMLSeq<Contents>;\n\
               toString(): string;\n\
             }\n",
        ),
        Durability::HIGH,
    );
    db.set_file(
        PathBuf::from("/p3c/node_modules/fake-yaml-cyc/index.d.ts"),
        FileKind::Dts,
        Arc::from(
            "export { Document } from './doc';\n\
             export { YAMLMap } from './map';\n\
             export { YAMLSeq } from './seq';\n\
             export { Pair } from './pair';\n\
             export declare function parse(str: string): Document;\n\
             export declare function stringify(value: unknown): string;\n",
        ),
        Durability::HIGH,
    );
    let app = db.set_file(
        PathBuf::from("/p3c/app.js"),
        FileKind::Js,
        Arc::from(
            "import { parse, stringify, Document } from 'fake-yaml-cyc';\n\
             const doc = parse('a: 1');\n\
             const text = stringify({ a: 1 });\n\
             const d = new Document();\n\
             export const out = text + d.toString() + doc.toString();\n",
        ),
        Durability::LOW,
    );
    let start = Instant::now();
    let diags = check_file(&db, app);
    let elapsed = start.elapsed();
    let limit_ms = if cfg!(debug_assertions) { 500 } else { 100 };
    assert!(
        elapsed.as_millis() < limit_ms,
        "cyclic generic yaml .d.ts graph took too long: {elapsed:?} (limit {limit_ms}ms)"
    );
    assert!(
        diags.is_empty(),
        "expected 0 diagnostics on valid cyclic yaml usage, got: {diags:?}"
    );
    let bad = db.set_file(
        PathBuf::from("/p3c/bad.js"),
        FileKind::Js,
        Arc::from(
            "import { parse, stringify } from 'fake-yaml-cyc';\n\
             const doc = parse(123);\n\
             doc.noSuchMethod();\n\
             export const text = stringify(doc);\n",
        ),
        Durability::LOW,
    );
    let bad_diags = check_file(&db, bad);
    assert!(
        bad_diags.iter().any(|d| d.code == "type-mismatch"),
        "expected type-mismatch for parse(123), got: {bad_diags:?}"
    );
    assert!(
        bad_diags.iter().any(|d| d.code == "property-not-found"),
        "expected property-not-found for doc.noSuchMethod(), got: {bad_diags:?}"
    );
}
