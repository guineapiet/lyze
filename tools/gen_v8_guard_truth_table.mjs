#!/usr/bin/env node
import { writeFileSync } from "node:fs";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";

const __dirname = dirname(fileURLToPath(import.meta.url));
const outPath = join(__dirname, "..", "crates", "lyze_test", "tests", "v8_guard_truth_table.json");

const values = [
  "0",
  "-0",
  "1",
  "-1",
  "42",
  "0.5",
  "Infinity",
  "-Infinity",
  "NaN",
  '""',
  '"0"',
  '"   "',
  '"false"',
  '"hello"',
  "true",
  "false",
  "null",
  "undefined",
  "0n",
  "1n",
  "-1n",
  'Symbol("x")',
  "{}",
  "{ a: 1 }",
  "[]",
  "[1]",
  "() => 1",
  'new Error("e")',
  "new Map()",
  "new Set()",
];

const guards = [
  "x",
  "x == null",
  "x != null",
  "x === null",
  "x !== null",
  "x === undefined",
  "x !== undefined",
  'typeof x === "string"',
  'typeof x === "number"',
  'typeof x === "boolean"',
  'typeof x === "bigint"',
  'typeof x === "symbol"',
  'typeof x === "undefined"',
  'typeof x === "object"',
  'typeof x === "function"',
  'typeof x !== "string"',
  "Array.isArray(x)",
  "Number.isNaN(x)",
  "Number.isFinite(x)",
  "Number.isInteger(x)",
  "x === 0",
  "x !== 0",
  "x < 0",
  "x <= 0",
  "x > 0",
  "x >= 0",
  "x < 10",
  "x <= 10",
  "x > 10",
  "x >= 10",
  'x === ""',
  'x !== ""',
  'x === "hello"',
  "x === 0n",
  "x !== 0n",
  "x < 0n",
  "x >= 0n",
  "x instanceof Error",
];

const cells = [];

for (const val of values) {
  for (const guard of guards) {
    let outcome;
    try {
      const fn = new Function(`const x = (${val}); return Boolean(${guard});`);
      outcome = fn() ? "true" : "false";
    } catch {
      outcome = "throws";
    }
    cells.push({ val, guard, outcome });
  }
}

writeFileSync(outPath, `${JSON.stringify(cells, null, 2)}\n`, "utf8");
console.log(
  `Generated ${cells.length} V8 ground-truth cells (${values.length} values x ${guards.length} guards) -> ${outPath}`,
);
