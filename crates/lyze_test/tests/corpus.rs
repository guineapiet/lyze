use std::path::PathBuf;

use lyze_check::{CheckOptions, check_file_with_options, infer_file_units};
use lyze_db::{Durability, RootDatabase, SourceFile};

#[test]
fn real_world_js_html_corpus_and_typedness_telemetry() {
    let mut db = RootDatabase::new();
    db.set_workspace_root(PathBuf::from("/"));

    db.set_virtual_file(
        PathBuf::from("/jsconfig.json"),
        r#"{"compilerOptions":{"baseUrl":".","paths":{"@/*":["src/*"]}}}"#,
    );

    let files: Vec<(&str, &str)> = vec![
        (
            "/src/vendor/helpers.d.ts",
            r#"export type MaybeUnwrap<T> = T extends Promise<infer U> ? U : T;
export interface RecordItem {
  id: number;
  label: string;
}
export declare function formatItem(item: RecordItem): string;
export declare function formatItem(id: number): string;
export declare const advancedValue: MaybeUnwrap<Promise<string>>;
"#,
        ),
        (
            "/src/models.js",
            r#"export class Task {
  static prefix = "task";
  static create(id, title) {
    return new Task(id, title);
  }
  constructor(id, title) {
    this.id = id;
    this.title = title;
    this.done = false;
  }
  get summary() {
    return Task.prefix + ":" + this.title;
  }
  /**
   * @param {boolean} next
   */
  setDone(next) {
    this.done = next;
  }
}

export function classifyCount(n) {
  let label = "none";
  switch (n) {
    case 0:
      label = "zero";
      break;
    case 1:
      label = "one";
    default:
      label = "many";
  }
  return label;
}
"#,
        ),
        (
            "/src/store.js",
            r#"export function buildStats(items) {
  const counts = new Map();
  counts.set("total", items.length);
  const seen = new Set();
  seen.add("a");
  const [first, ...rest] = [1, 2, 3, 4];
  const doubled = rest.map((x) => x * 2);
  const flat = [[1, 2], [3]].flat();
  const sorted = doubled.toSorted();
  return {
    total: counts.size + seen.size + first + flat.length + sorted.length,
    entries: counts.entries(),
  };
}

export function parseSafe(raw) {
  let value = "empty";
  try {
    if (raw === "") {
      throw new Error("blank");
    }
    value = raw.trim();
  } catch {
    value = "fallback";
  } finally {
    console.log(value.length);
  }
  return value;
}
"#,
        ),
        (
            "/src/node_io.js",
            r#"import fs from "node:fs";

export function readConfig(path) {
  return fs.existsSync(path);
}
"#,
        ),
        (
            "/src/classic_setup.js",
            r#"var APP_NAME = "demo";
console.log(APP_NAME);
"#,
        ),
        (
            "/src/classic_defer.js",
            r#"console.log(APP_NAME.toUpperCase());
"#,
        ),
        (
            "/src/app.js",
            r#"import { Task, classifyCount } from "@/models.js";
import { buildStats, parseSafe } from "@/store.js";
import { formatItem, advancedValue } from "./vendor/helpers.js";

export async function loadTasks() {
  const res = await fetch("/api/tasks");
  const text = await res.text();
  const cleaned = parseSafe(text);
  const parts = cleaned.split(/,/);
  const replaced = cleaned.replace(/a/g, (m) => m.toUpperCase());
  const task = Task.create(1, replaced);
  task.setDone(true);
  const stats = buildStats(parts);
  console.log(task.summary, stats.total, classifyCount(stats.total));
  console.log(formatItem(1), advancedValue);
  return task;
}

const btn = document.querySelector("button");
if (btn) {
  btn.addEventListener("click", (e) => {
    console.log(e.clientX);
  });
}
const color = document.querySelector(".status")?.style.color;
console.log(color);
"#,
        ),
        (
            "/public/index.html",
            r#"<!doctype html>
<html>
  <head>
    <base href="/public/">
    <script type="importmap">
      {
        "imports": {
          "@/app.js": "../src/app.js",
          "@/models.js": "../src/models.js",
          "@/store.js": "../src/store.js"
        }
      }
    </script>
    <script src="../src/classic_setup.js"></script>
    <script defer src="../src/classic_defer.js"></script>
    <script type="module" src="../src/app.js"></script>
  </head>
  <body>
    <button class="status">Run</button>
    <script type="module">
      import { loadTasks } from "@/app.js";
      try {
        const task = await loadTasks();
        console.log(task.summary);
      } catch (e) {
        console.error(e);
      }
    </script>
  </body>
</html>
"#,
        ),
    ];

    let mut registered: Vec<(&str, SourceFile)> = Vec::with_capacity(files.len());
    for (path, content) in files {
        let sf = db
            .set_file_from_path(PathBuf::from(path), content, Durability::LOW)
            .unwrap_or_else(|| panic!("failed to register {path}"));
        registered.push((path, sf));
    }

    let mut all_diags = Vec::new();
    let mut total_expr_count: u64 = 0;
    let mut dynamic_expr_count: u64 = 0;
    let mut unsupported_dts_count: u64 = 0;

    let check_opts = CheckOptions {
        strict: false,
        verify_invariants: true,
        ..Default::default()
    };

    for (path, sf) in &registered {
        if *path != "/src/classic_defer.js" {
            let diags = check_file_with_options(&db, *sf, check_opts);
            for d in diags {
                all_diags.push(format!(
                    "{path}: {:?}[{}]: {}",
                    d.severity, d.code, d.message
                ));
            }
        }

        let units = infer_file_units(&db, *sf, CheckOptions::default());
        for unit in units {
            total_expr_count += u64::from(unit.inference.total_expr_count);
            dynamic_expr_count += u64::from(unit.inference.dynamic_expr_count);
            unsupported_dts_count += u64::from(unit.inference.unsupported_dts_count);
        }
    }

    let concrete_expr_count = total_expr_count.saturating_sub(dynamic_expr_count);
    let typedness = if total_expr_count == 0 {
        0.0
    } else {
        (concrete_expr_count as f64) / (total_expr_count as f64)
    };

    println!(
        "corpus telemetry: total_expr_count={total_expr_count}, concrete_expr_count={concrete_expr_count}, typedness={:.2}%, dynamic_expr_count={dynamic_expr_count}, unsupported_dts_count={unsupported_dts_count}",
        typedness * 100.0
    );

    assert!(
        all_diags.is_empty(),
        "unexpected corpus diagnostics:\n{}",
        all_diags.join("\n")
    );
    assert!(
        total_expr_count >= 50,
        "expected at least 50 expressions in corpus, got {total_expr_count}"
    );
    assert!(
        typedness >= 0.75,
        "expected concrete typedness >= 75%, got {:.2}% ({concrete_expr_count}/{total_expr_count})",
        typedness * 100.0
    );
    assert!(
        unsupported_dts_count >= 1,
        "expected unsupported_dts_count >= 1, got {unsupported_dts_count}"
    );
}
