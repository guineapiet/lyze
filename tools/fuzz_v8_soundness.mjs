#!/usr/bin/env node
// Milestone D1: Differential V8 Soundness Fuzzer for `lyze`.
//
// Generates deterministic, guaranteed-terminating JS programs, runs them in
// `node:vm` to collect concrete observed values, reached branches, and runtime
// exception status, and checks three soundness laws against `lyze check
// --verify-invariants --format=json --dump-types`:
//
//   V1 — Value & Interval Inhabitation:
//        Every concrete V8 value observed at `const __vK = ...` MUST satisfy
//        `lyze`'s inferred `init_ty` (when precise / free of `any`/`unknown`/`error`).
//   V2 — Unreachable-Code Soundness:
//        Any branch flagged `unreachable-code` by `lyze` MUST NEVER be reached
//        during V8 execution.
//   V3 — Zero False Hard Errors on Clean Unannotated Runs:
//        If an unannotated program executes to completion in `node:vm` without
//        throwing, `lyze` MUST NOT emit `severity: "error"` (`always-throws`,
//        `nullable-access`, `not-callable`, `property-not-found`) on actually
//        executed paths.

import { spawnSync } from "node:child_process";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import vm from "node:vm";

// ---------------------------------------------------------------------------
// CLI Parsing
// ---------------------------------------------------------------------------

function parseIntArg(raw, flag) {
  const s = String(raw ?? "").trim();
  if (!s) throw new Error(`Missing integer value for ${flag}`);
  const n =
    s.startsWith("0x") || s.startsWith("0X")
      ? Number.parseInt(s.slice(2), 16)
      : Number.parseInt(s, 10);
  if (!Number.isFinite(n) || Number.isNaN(n)) {
    throw new Error(`Invalid integer for ${flag}: ${raw}`);
  }
  return n >>> 0;
}

function parseArgs(argv) {
  const opts = {
    iterations: 300,
    seed: 0x5eed,
    lyzeBin: "./target/release/lyze",
    batchSize: 50,
    reproSeed: null,
  };
  for (let i = 0; i < argv.length; i++) {
    const a = argv[i];
    if (a === "--iterations") opts.iterations = parseIntArg(argv[++i], a);
    else if (a === "--seed") opts.seed = parseIntArg(argv[++i], a);
    else if (a === "--lyze-bin") opts.lyzeBin = argv[++i];
    else if (a === "--batch-size") opts.batchSize = Math.max(1, parseIntArg(argv[++i], a));
    else if (a === "--repro-seed") opts.reproSeed = parseIntArg(argv[++i], a);
    else if (a === "--help" || a === "-h") {
      console.log(
        [
          "Usage: node tools/fuzz_v8_soundness.mjs [options]",
          "  --iterations <N>    Number of programs to generate (default: 300)",
          "  --seed <hex|int>    Base PRNG seed (default: 0x5EED)",
          "  --lyze-bin <path>   Path to lyze binary (default: ./target/release/lyze)",
          "  --batch-size <N>    Files per lyze invocation (default: 50)",
          "  --repro-seed <val>  Run a single seed verbosely",
        ].join("\n")
      );
      process.exit(0);
    } else {
      throw new Error(`Unknown flag: ${a}`);
    }
  }
  return opts;
}

// ---------------------------------------------------------------------------
// Deterministic PRNG (Mulberry32)
// ---------------------------------------------------------------------------

function mulberry32(seed) {
  let a = seed >>> 0;
  return function rng() {
    a = (a + 0x6d2b79f5) >>> 0;
    let t = Math.imul(a ^ (a >>> 15), 1 | a);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

function pick(rng, arr) {
  return arr[Math.floor(rng() * arr.length)];
}

function randInt(rng, lo, hi) {
  return lo + Math.floor(rng() * (hi - lo + 1));
}

function formatSeed(s) {
  return "0x" + (s >>> 0).toString(16).toUpperCase().padStart(8, "0");
}

function formatValue(val) {
  if (typeof val === "bigint") return `${val}n`;
  if (typeof val === "symbol") return val.toString();
  if (typeof val === "string") return JSON.stringify(val);
  if (typeof val === "number") {
    if (Object.is(val, -0)) return "-0";
    if (Number.isNaN(val)) return "NaN";
    if (val === Infinity) return "Infinity";
    if (val === -Infinity) return "-Infinity";
    return String(val);
  }
  if (val === undefined) return "undefined";
  if (val === null) return "null";
  if (typeof val === "function") return `[Function ${val.name || "anon"}]`;
  if (val instanceof Map) return `Map(${val.size})`;
  if (val instanceof Set) return `Set(${val.size})`;
  if (val instanceof Error) return `${val.name}: ${val.message}`;
  if (Array.isArray(val)) {
    try {
      return `[${val.slice(0, 5).map(formatValue).join(", ")}${val.length > 5 ? ", ..." : ""}]`;
    } catch {
      return "[Array]";
    }
  }
  try {
    return JSON.stringify(val);
  } catch {
    return Object.prototype.toString.call(val);
  }
}

// ---------------------------------------------------------------------------
// Type-Inhabitation Oracle (`satisfiesLyzeType`)
// ---------------------------------------------------------------------------

function splitTopLevel(str, sep) {
  const parts = [];
  let depthParen = 0;
  let depthBracket = 0;
  let depthBrace = 0;
  let depthAngle = 0;
  let inStr = null;
  let escaped = false;
  let start = 0;

  for (let i = 0; i < str.length; i++) {
    const ch = str[i];
    if (inStr) {
      if (escaped) {
        escaped = false;
      } else if (ch === "\\") {
        escaped = true;
      } else if (ch === inStr) {
        inStr = null;
      }
      continue;
    }
    if (ch === '"' || ch === "'" || ch === "`") {
      inStr = ch;
      continue;
    }
    if (ch === "(") depthParen++;
    else if (ch === ")") depthParen = Math.max(0, depthParen - 1);
    else if (ch === "[") depthBracket++;
    else if (ch === "]") depthBracket = Math.max(0, depthBracket - 1);
    else if (ch === "{") depthBrace++;
    else if (ch === "}") depthBrace = Math.max(0, depthBrace - 1);
    else if (ch === "<") depthAngle++;
    else if (ch === ">") {
      // Avoid decrementing on `=>` arrow functions
      if (i > 0 && str[i - 1] === "=") continue;
      depthAngle = Math.max(0, depthAngle - 1);
    }

    // Handle mixed interval brackets inside `number (...)` / `bigint (...)`:
    // e.g. `[0, 1)` where `[` is closed by `)` so depthBracket stays 1.
    const inNumberOrBigInt =
      (str.slice(start, i).includes("number (") || str.slice(start, i).includes("bigint (")) &&
      depthParen === 0 &&
      depthBrace === 0 &&
      depthAngle === 0;

    if (
      (inNumberOrBigInt || (depthParen === 0 && depthBracket === 0)) &&
      depthBrace === 0 &&
      depthAngle === 0 &&
      str.startsWith(sep, i)
    ) {
      parts.push(str.slice(start, i).trim());
      start = i + sep.length;
      i += sep.length - 1;
      depthBracket = 0;
    }
  }
  parts.push(str.slice(start).trim());
  return parts;
}

function isPreciseType(tyStr) {
  if (!tyStr || typeof tyStr !== "string") return false;
  const s = tyStr.trim();
  if (!s) return false;
  // Check top-level union members for imprecision tokens
  const members = splitTopLevel(s, "|");
  for (const m of members) {
    const t = m.trim();
    if (
      t === "any" ||
      t === "unknown" ||
      t === "Dynamic" ||
      t === "error" ||
      t.startsWith("any /*")
    ) {
      return false;
    }
  }
  return true;
}

function parseBoundNum(raw) {
  const s = raw.trim();
  if (s === "+∞" || s === "∞" || s === "Infinity") return Infinity;
  if (s === "-∞" || s === "-Infinity") return -Infinity;
  return Number(s);
}

function unescapeStringLiteral(s) {
  try {
    return JSON.parse(s);
  } catch {
    return s.slice(1, -1);
  }
}

function splitNumericClauses(inner) {
  const out = [];
  let start = 0;
  let inInterval = false;
  for (let i = 0; i < inner.length; i++) {
    const ch = inner[i];
    if (ch === "[" || ch === "(") inInterval = true;
    else if (ch === "]" || ch === ")") inInterval = false;
    else if (ch === "," && !inInterval) {
      const part = inner.slice(start, i).trim();
      if (part) out.push(part);
      start = i + 1;
    }
  }
  const tail = inner.slice(start).trim();
  if (tail) out.push(tail);
  return out;
}

function matchNumericConstraint(val, body) {
  let inner = body.trim();
  let allowNaN = false;
  if (inner.endsWith("| NaN")) {
    allowNaN = true;
    inner = inner.slice(0, -5).trim();
  }
  if (typeof val !== "number") return false;
  if (Number.isNaN(val)) return allowNaN;

  const clauses = splitNumericClauses(inner);
  for (const clause of clauses) {
    if (clause === "int") {
      if (!Number.isInteger(val)) return false;
      continue;
    }
    if (clause.startsWith("!= ")) {
      const forbidden = parseBoundNum(clause.slice(3));
      if (val === forbidden) return false;
      continue;
    }
    if (clause.startsWith(">= ")) {
      const lo = parseBoundNum(clause.slice(3));
      if (!(val >= lo)) return false;
      continue;
    }
    if (clause.startsWith("> ")) {
      const lo = parseBoundNum(clause.slice(2));
      if (!(val > lo)) return false;
      continue;
    }
    if (clause.startsWith("<= ")) {
      const hi = parseBoundNum(clause.slice(3));
      if (!(val <= hi)) return false;
      continue;
    }
    if (clause.startsWith("< ")) {
      const hi = parseBoundNum(clause.slice(2));
      if (!(val < hi)) return false;
      continue;
    }
    // Interval or union of intervals: `[lo, hi]`, `[lo, hi)`, `(lo, hi]`, `(lo, hi)`
    const intervals = clause.split("∪").map((p) => p.trim());
    let matchedAny = false;
    let parsedInterval = false;
    for (const iv of intervals) {
      const m = iv.match(/^([\[(])\s*([^,]+)\s*,\s*([^\]\)]+)\s*([\])])$/);
      if (!m) {
        // Singleton fallback inside union
        const lit = parseBoundNum(iv);
        if (!Number.isNaN(lit)) {
          parsedInterval = true;
          if (val === lit) matchedAny = true;
        }
        continue;
      }
      parsedInterval = true;
      const loInc = m[1] === "[";
      const hiInc = m[4] === "]";
      const lo = parseBoundNum(m[2]);
      const hi = parseBoundNum(m[3]);
      const okLo = loInc ? val >= lo : val > lo;
      const okHi = hiInc ? val <= hi : val < hi;
      if (okLo && okHi) matchedAny = true;
    }
    if (parsedInterval) {
      if (!matchedAny) return false;
    } else {
      // Unknown clause: be conservative (don't report bogus failure)
      return true;
    }
  }
  return true;
}

function matchBigIntConstraint(val, body) {
  if (typeof val !== "bigint") return false;
  const inner = body.trim();
  if (inner === "!= 0n") return val !== 0n;
  const geMatch = inner.match(/^>=\s*(-?\d+)n$/);
  if (geMatch) return val >= BigInt(geMatch[1]);
  const leMatch = inner.match(/^<=\s*(-?\d+)n$/);
  if (leMatch) return val <= BigInt(leMatch[1]);

  const parts = inner.split("∪").map((p) => p.trim());
  for (const part of parts) {
    const lit = part.match(/^(-?\d+)n$/);
    if (lit && val === BigInt(lit[1])) return true;
    const iv = part.match(/^([\[(])\s*([^,]+)\s*,\s*([^\]\)]+)\s*([\])])$/);
    if (iv) {
      const loRaw = iv[2].trim();
      const hiRaw = iv[3].trim();
      const okLo =
        loRaw === "-∞"
          ? true
          : iv[1] === "["
            ? val >= BigInt(loRaw.replace(/n$/, ""))
            : val > BigInt(loRaw.replace(/n$/, ""));
      const okHi =
        hiRaw === "+∞" || hiRaw === "∞"
          ? true
          : iv[4] === "]"
            ? val <= BigInt(hiRaw.replace(/n$/, ""))
            : val < BigInt(hiRaw.replace(/n$/, ""));
      if (okLo && okHi) return true;
    }
  }
  return false;
}

function matchStringConstraint(val, body) {
  if (typeof val !== "string") return false;
  const inner = body.trim();
  if (inner === '!= ""') return val.length >= 1;
  const clauses = inner.split(",").map((c) => c.trim()).filter(Boolean);
  for (const clause of clauses) {
    if (clause === "digits") {
      if (!/^[0-9]*$/.test(val)) return false;
      continue;
    }
    const lenRange = clause.match(/^len\s+(\d+)\.\.(\d+)$/);
    if (lenRange) {
      const lo = Number(lenRange[1]);
      const hi = Number(lenRange[2]);
      if (val.length < lo || val.length > hi) return false;
      continue;
    }
    const lenGe = clause.match(/^len\s*>=\s*(\d+)$/);
    if (lenGe) {
      if (val.length < Number(lenGe[1])) return false;
      continue;
    }
    // Unknown string constraint — conservative accept
    return true;
  }
  return true;
}

function satisfiesLyzeType(val, tyStr) {
  const raw = String(tyStr ?? "").trim();
  if (!raw) return true;

  // Strip balanced outer parens if they wrap the entire expression
  if (raw.startsWith("(") && raw.endsWith(")")) {
    let depth = 0;
    let wrapsAll = true;
    for (let i = 0; i < raw.length; i++) {
      if (raw[i] === "(") depth++;
      else if (raw[i] === ")") depth--;
      if (depth === 0 && i < raw.length - 1) {
        wrapsAll = false;
        break;
      }
    }
    if (wrapsAll) return satisfiesLyzeType(val, raw.slice(1, -1));
  }

  // Top-level union
  const unionParts = splitTopLevel(raw, "|");
  if (unionParts.length > 1) {
    return unionParts.some((part) => satisfiesLyzeType(val, part));
  }

  const s = raw;

  // Imprecise / bottom
  if (s === "never") return false;
  if (s === "unknown" || s === "any" || s.startsWith("any /*") || s === "error") {
    return true;
  }

  // Nullish / primitives
  if (s === "undefined" || s === "void") return val === undefined;
  if (s === "null") return val === null;
  if (s === "boolean") return typeof val === "boolean";
  if (s === "true") return val === true;
  if (s === "false") return val === false;

  // Numbers
  if (s === "number") return typeof val === "number";
  if (s === "NaN") return typeof val === "number" && Number.isNaN(val);
  if (s === "+∞" || s === "Infinity") return val === Infinity;
  if (s === "-∞" || s === "-Infinity") return val === -Infinity;
  if (s.startsWith("number (") && s.endsWith(")")) {
    return matchNumericConstraint(val, s.slice("number (".length, -1));
  }
  if (/^-?(?:\d+\.?\d*|\.\d+)(?:e[+-]?\d+)?$/i.test(s)) {
    const lit = Number(s);
    if (typeof val !== "number") return false;
    if (Object.is(lit, -0)) return Object.is(val, -0) || val === 0;
    return val === lit;
  }

  // Strings
  if (s === "string") return typeof val === "string";
  if (s.startsWith("string (") && s.endsWith(")")) {
    return matchStringConstraint(val, s.slice("string (".length, -1));
  }
  if (s.startsWith('"') && s.endsWith('"') && s.length >= 2) {
    return val === unescapeStringLiteral(s);
  }
  if (s.startsWith("`") && s.endsWith("`") && s.includes("${string}")) {
    if (typeof val !== "string") return false;
    const body = s.slice(1, -1);
    const idx = body.indexOf("${string}");
    const prefix = body.slice(0, idx);
    const suffix = body.slice(idx + "${string}".length);
    return val.startsWith(prefix) && val.endsWith(suffix) && val.length >= prefix.length + suffix.length;
  }

  // BigInt
  if (s === "bigint") return typeof val === "bigint";
  if (/^-?\d+n$/.test(s)) return typeof val === "bigint" && val === BigInt(s.slice(0, -1));
  if (s.startsWith("bigint (") && s.endsWith(")")) {
    return matchBigIntConstraint(val, s.slice("bigint (".length, -1));
  }

  // Symbols
  if (
    s === "symbol" ||
    s === "unique symbol" ||
    s.startsWith("unique symbol (") ||
    s.startsWith("symbol (")
  ) {
    return typeof val === "symbol";
  }

  // Functions
  if (s.includes("=>")) {
    return typeof val === "function";
  }

  // Built-in wrapper / collection / error classes (cross-realm safe for node:vm)
  const tag = Object.prototype.toString.call(val);
  if (s.startsWith("Promise<") && s.endsWith(">")) return tag === "[object Promise]";
  if (s.startsWith("Map<") && s.endsWith(">")) return tag === "[object Map]";
  if (s.startsWith("Set<") && s.endsWith(">")) return tag === "[object Set]";
  if (s === "Map") return tag === "[object Map]";
  if (s === "Set") return tag === "[object Set]";
  if (s === "Date") return tag === "[object Date]";
  if (s === "RegExp") return tag === "[object RegExp]";
  if (s === "Error") return tag === "[object Error]";
  if (s === "RangeError") return tag === "[object Error]" && val?.name === "RangeError";
  if (s === "TypeError") return tag === "[object Error]" && val?.name === "TypeError";
  if (s === "SyntaxError") return tag === "[object Error]" && val?.name === "SyntaxError";
  if (s === "ReferenceError") return tag === "[object Error]" && val?.name === "ReferenceError";
  if (s === "DOMException") return val?.name === "DOMException";
  if (s === "object") return val !== null && (typeof val === "object" || typeof val === "function");

  // Arrays
  if (s.endsWith("[]")) {
    if (!Array.isArray(val)) return false;
    const elemTy = s.slice(0, -2).trim();
    return val.every((el) => satisfiesLyzeType(el, elemTy));
  }
  if ((s.startsWith("Array<") || s.startsWith("ReadonlyArray<")) && s.endsWith(">")) {
    if (!Array.isArray(val)) return false;
    const start = s.indexOf("<") + 1;
    const elemTy = s.slice(start, -1).trim();
    return val.every((el) => satisfiesLyzeType(el, elemTy));
  }

  // Tuples `[T0, T1]`
  if (s.startsWith("[") && s.endsWith("]")) {
    if (!Array.isArray(val)) return false;
    const inner = s.slice(1, -1).trim();
    if (!inner) return val.length === 0;
    const elems = splitTopLevel(inner, ",");
    if (val.length !== elems.length) return false;
    return elems.every((t, i) => satisfiesLyzeType(val[i], t));
  }

  // Object literal `{ k: T, ... }`
  if (s.startsWith("{") && s.endsWith("}")) {
    if (val === null || typeof val !== "object") return false;
    const inner = s.slice(1, -1).trim();
    if (!inner) return true;
    const fields = splitTopLevel(inner, ",").flatMap((f) => splitTopLevel(f, ";"));
    for (const field of fields) {
      const trimmed = field.trim();
      if (!trimmed) continue;
      const colonIdx = trimmed.indexOf(":");
      if (colonIdx === -1) continue;
      let key = trimmed.slice(0, colonIdx).trim();
      const propTy = trimmed.slice(colonIdx + 1).trim();
      const optional = key.endsWith("?");
      if (optional) key = key.slice(0, -1).trim();
      if ((key.startsWith('"') && key.endsWith('"')) || (key.startsWith("'") && key.endsWith("'"))) {
        key = key.slice(1, -1);
      }
      if (!(key in val)) {
        if (optional) continue;
        return false;
      }
      if (!satisfiesLyzeType(val[key], propTy)) return false;
    }
    return true;
  }

  // Fallback for unrecognized class/nominal names: don't emit false oracle failures
  return true;
}

// ---------------------------------------------------------------------------
// Compositional JS Program Generator (15–40 LOC, guaranteed terminating)
// ---------------------------------------------------------------------------

const ADVERSARIAL_NUMS = [
  "0",
  "-0",
  "1",
  "-1",
  "42",
  "0.5",
  "Infinity",
  "-Infinity",
  "NaN",
];

const ADVERSARIAL_STRS = ['""', '"0"', '"   "', '"hello"', '"abc_123"'];
const ADVERSARIAL_BOOLS = ["true", "false"];
const ADVERSARIAL_NULLISH = ["null", "undefined"];
const ADVERSARIAL_BIGINTS = ["0n", "1n", "-1n", "42n"];
const ADVERSARIAL_OTHER = [
  'Symbol("s")',
  "{}",
  "{ a: 1 }",
  "{ a: 1, b: \"hi\" }",
  "[1, 2]",
  "[]",
  "new Map()",
  "new Set()",
];

function genNumExpr(rng, numVars) {
  const roll = rng();
  if (numVars.length > 0 && roll < 0.2) {
    return pick(rng, numVars);
  }
  if (roll < 0.35) return pick(rng, ADVERSARIAL_NUMS);
  const a = numVars.length > 0 && rng() < 0.5 ? pick(rng, numVars) : pick(rng, ADVERSARIAL_NUMS);
  const b = numVars.length > 0 && rng() < 0.5 ? pick(rng, numVars) : pick(rng, ADVERSARIAL_NUMS);
  if (roll < 0.6) {
    const op = pick(rng, ["+", "-", "*", "/", "%", "**"]);
    return `(${a} ${op} ${b})`;
  }
  if (roll < 0.7) {
    const op = pick(rng, ["| 0", ">>> 0"]);
    return `(${a} ${op})`;
  }
  if (roll < 0.75) {
    return `(-${a})`;
  }
  const mathCall = pick(rng, [
    "Math.random()",
    `Math.floor(${a})`,
    `Math.ceil(${a})`,
    `Math.round(${a})`,
    `Math.abs(${a})`,
    `Math.min(${a}, ${b})`,
    `Math.max(${a}, ${b})`,
    `Math.sqrt(${a})`,
  ]);
  return mathCall;
}

function genStrExpr(rng, strVars, numVars) {
  const roll = rng();
  if (strVars.length > 0 && roll < 0.2) return pick(rng, strVars);
  if (roll < 0.4) return pick(rng, ADVERSARIAL_STRS);
  const s = strVars.length > 0 && rng() < 0.6 ? pick(rng, strVars) : pick(rng, ADVERSARIAL_STRS);
  const n = numVars.length > 0 && rng() < 0.6 ? pick(rng, numVars) : pick(rng, ADVERSARIAL_NUMS);
  if (roll < 0.55) {
    return `\`pre_\${${s}}_end\``;
  }
  if (roll < 0.7) {
    return `\`val:\${${n}}\``;
  }
  if (roll < 0.85) {
    return `${s}.trim()`;
  }
  return `(${s} + "!")`;
}

function genBoolExpr(rng, numVars, strVars, anyVars) {
  const roll = rng();
  if (roll < 0.15) return pick(rng, ADVERSARIAL_BOOLS);
  const n1 = numVars.length > 0 && rng() < 0.6 ? pick(rng, numVars) : pick(rng, ADVERSARIAL_NUMS);
  const n2 = numVars.length > 0 && rng() < 0.6 ? pick(rng, numVars) : pick(rng, ADVERSARIAL_NUMS);
  const s = strVars.length > 0 && rng() < 0.6 ? pick(rng, strVars) : pick(rng, ADVERSARIAL_STRS);
  if (roll < 0.35) {
    const op = pick(rng, ["===", "!==", "<", "<=", ">", ">="]);
    return `(${n1} ${op} ${n2})`;
  }
  if (roll < 0.5) {
    return pick(rng, [
      `Number.isNaN(${n1})`,
      `Number.isFinite(${n1})`,
      `Number.isInteger(${n1})`,
    ]);
  }
  if (roll < 0.65) {
    return pick(rng, [
      `${s}.startsWith("h")`,
      `${s}.endsWith("0")`,
      `${s}.includes("a")`,
    ]);
  }
  if (roll < 0.8) {
    const x = anyVars.length > 0 ? pick(rng, anyVars) : n1;
    return `(!${x})`;
  }
  return `(${n1} > 0 && ${n2} >= 0)`;
}

function generateProgram(seed) {
  const rng = mulberry32(seed);
  const lines = [];
  const numVars = [];
  const strVars = [];
  const boolVars = [];
  const objVars = [];
  const arrVars = [];
  const mapVars = [];
  const anyVars = [];
  const bindings = []; // { name, line }
  let vIdx = 0;
  let branchSeq = 0;
  const branches = []; // { id, line }

  const addVar = (expr, kind) => {
    const name = `__v${vIdx++}`;
    lines.push(`const ${name} = ${expr};`);
    bindings.push({ name, line: lines.length });
    anyVars.push(name);
    if (kind === "num") numVars.push(name);
    else if (kind === "str") strVars.push(name);
    else if (kind === "bool") boolVars.push(name);
    else if (kind === "obj") objVars.push(name);
    else if (kind === "arr") arrVars.push(name);
    else if (kind === "map") mapVars.push(name);
    return name;
  };

  // Pure helpers (optional per program)
  const useHelpers = rng() < 0.75;
  if (useHelpers) {
    lines.push("function add(a, b) { return a + b; }");
    lines.push("function clamp(x, lo, hi) { return Math.min(Math.max(x, lo), hi); }");
    lines.push("function scale(x) { return x * 2; }");
    lines.push("function divide(a, b) { if (b === 0) return NaN; return a / b; }");
  }

  // Seed initial typed bindings
  addVar(pick(rng, ADVERSARIAL_NUMS), "num");
  addVar(rng() < 0.6 ? "Math.random()" : pick(rng, ADVERSARIAL_NUMS), "num");
  addVar(pick(rng, ADVERSARIAL_STRS), "str");
  addVar(pick(rng, ADVERSARIAL_BOOLS), "bool");
  if (rng() < 0.6) addVar(pick(rng, ADVERSARIAL_NULLISH), "nullish");
  if (rng() < 0.5) addVar(pick(rng, ADVERSARIAL_BIGINTS), "bigint");
  if (rng() < 0.4) addVar('Symbol("s")', "sym");
  addVar(pick(rng, ["{}", "{ a: 1 }", "{ a: 1, b: \"hi\" }"]), "obj");
  addVar(pick(rng, ["[1, 2]", "[0, -1, 42]", "[]"]), "arr");
  if (rng() < 0.5) addVar("new Map()", "map");
  if (rng() < 0.35) addVar("new Set()", "set");

  // Compositional derived bindings
  const derivedCount = randInt(rng, 5, 11);
  for (let i = 0; i < derivedCount; i++) {
    const r = rng();
    if (r < 0.28) {
      addVar(genNumExpr(rng, numVars), "num");
    } else if (r < 0.44) {
      addVar(genStrExpr(rng, strVars, numVars), "str");
    } else if (r < 0.56) {
      addVar(genBoolExpr(rng, numVars, strVars, anyVars), "bool");
    } else if (r < 0.64) {
      const x = pick(rng, anyVars);
      addVar(`typeof ${x}`, "str");
    } else if (r < 0.72) {
      const s = pick(rng, strVars);
      if (rng() < 0.5) addVar(`${s}.length`, "num");
      else addVar(`${s}.split(" ")`, "arr");
    } else if (r < 0.8) {
      const a = pick(rng, arrVars);
      const kind = pick(rng, ["len", "map", "filter"]);
      if (kind === "len") addVar(`${a}.length`, "num");
      else if (kind === "map") addVar(`${a}.map((el) => el + 1)`, "arr");
      else addVar(`${a}.filter((el) => el >= 0)`, "arr");
    } else if (r < 0.88) {
      const cond = genBoolExpr(rng, numVars, strVars, anyVars);
      const t = rng() < 0.5 ? genNumExpr(rng, numVars) : genStrExpr(rng, strVars, numVars);
      const e = rng() < 0.5 ? pick(rng, ADVERSARIAL_NULLISH) : pick(rng, ADVERSARIAL_NUMS);
      addVar(`(${cond} ? ${t} : ${e})`, "any");
    } else if (r < 0.94 && useHelpers) {
      const n1 = pick(rng, numVars);
      const n2 = pick(rng, numVars);
      const helperCall = pick(rng, [
        `add(${n1}, ${n2})`,
        `clamp(${n1}, 0, 10)`,
        `scale(${n1})`,
        `divide(${n1}, ${n2})`,
      ]);
      addVar(helperCall, "num");
    } else {
      const a = pick(rng, anyVars);
      const b = pick(rng, anyVars);
      const op = pick(rng, ["??", "||", "&&"]);
      addVar(`(${a} ${op} ${b})`, "any");
    }
  }

  // Optional chaining / Map / Array mutation
  if (objVars.length > 0 && rng() < 0.6) {
    const o = rng() < 0.5 ? pick(rng, objVars) : pick(rng, ADVERSARIAL_NULLISH);
    addVar(`${o}?.a`, "any");
  }
  if (mapVars.length > 0 && rng() < 0.6) {
    const m = pick(rng, mapVars);
    lines.push(`${m}.set("k", ${pick(rng, ADVERSARIAL_NUMS)});`);
    addVar(`${m}.has("k")`, "bool");
    addVar(`${m}.get("k")`, "any");
  }
  if (arrVars.length > 0 && rng() < 0.5) {
    const a = pick(rng, arrVars);
    lines.push(`${a}.push(${pick(rng, ["1", "2", "0"])});`);
    addVar(`${a}.pop()`, "any");
  }

  // Control flow: if/else narrowing + branch tracking
  if (rng() < 0.85) {
    const cond = genBoolExpr(rng, numVars, strVars, anyVars);
    const idThen = branchSeq++;
    const idElse = branchSeq++;
    lines.push(`if (${cond}) {`);
    branches.push({ id: idThen, line: lines.length + 1 });
    lines.push(`  const __b${idThen} = ${genNumExpr(rng, numVars)};`);
    lines.push(`} else {`);
    branches.push({ id: idElse, line: lines.length + 1 });
    lines.push(`  const __b${idElse} = ${genStrExpr(rng, strVars, numVars)};`);
    lines.push(`}`);
  }

  // `let` reassignment across types (`null` -> `"hello"`)
  if (rng() < 0.65) {
    lines.push(`let __m = null;`);
    const cond = genBoolExpr(rng, numVars, strVars, anyVars);
    lines.push(`if (${cond}) {`);
    const idM = branchSeq++;
    branches.push({ id: idM, line: lines.length + 1 });
    lines.push(`  __m = "hello";`);
    lines.push(`}`);
    addVar(`__m === null ? 0 : __m.length`, "num");
  }

  // Bounded loop with fuel guard
  if (rng() < 0.6) {
    const idLoop = branchSeq++;
    lines.push(`let __acc = 0;`);
    lines.push(`let __f = 0;`);
    lines.push(`while (__acc < 5 && __f++ < 4) {`);
    branches.push({ id: idLoop, line: lines.length + 1 });
    lines.push(`  __acc += 1;`);
    lines.push(`}`);
    addVar(`__acc`, "num");
  }

  // Optional ES6 class + `#private` + `instanceof`
  if (rng() < 0.45) {
    const startVal = pick(rng, ["0", "1", "10"]);
    lines.push(`class __Box {`);
    lines.push(`  #v = ${startVal};`);
    lines.push(`  constructor(x) { this.#v = x; }`);
    lines.push(`  get() { return this.#v; }`);
    lines.push(`}`);
    const bVar = addVar(`new __Box(${pick(rng, ADVERSARIAL_NUMS)})`, "obj");
    addVar(`(${bVar} instanceof __Box)`, "bool");
    addVar(`${bVar}.get()`, "num");
  }

  // Optional `BigInt` arithmetic & comparison
  if (rng() < 0.45) {
    const bi1 = pick(rng, ADVERSARIAL_BIGINTS);
    const bi2 = pick(rng, ["1n", "2n", "3n"]);
    const bv = addVar(`(${bi1} + ${bi2})`, "bigint");
    addVar(`(${bv} > 0n)`, "bool");
  }

  // Optional `try/catch/finally`
  if (rng() < 0.45) {
    const idTry = branchSeq++;
    const idCatch = branchSeq++;
    const idFin = branchSeq++;
    lines.push(`let __t = 0;`);
    lines.push(`try {`);
    branches.push({ id: idTry, line: lines.length + 1 });
    lines.push(`  __t = ${pick(rng, ["1", "2", "42"])};`);
    lines.push(`} catch (_e) {`);
    branches.push({ id: idCatch, line: lines.length + 1 });
    lines.push(`  __t = -1;`);
    lines.push(`} finally {`);
    branches.push({ id: idFin, line: lines.length + 1 });
    lines.push(`  __t += 0;`);
    lines.push(`}`);
    addVar(`__t`, "num");
  }

  const code = lines.join("\n") + "\n";
  return { code, lines, bindings, branches };
}

// ---------------------------------------------------------------------------
// V8 Instrumentation & Execution (`node:vm`)
// ---------------------------------------------------------------------------

function instrumentForVm(code) {
  const srcLines = code.split("\n");
  const out = [];
  let branchId = 0;
  for (let i = 0; i < srcLines.length; i++) {
    const line = srcLines[i];
    out.push(line);

    // Track `const __vK = ...;`
    const vmMatch = line.match(/^\s*const\s+(__v\d+)\s*=/);
    if (vmMatch) {
      out.push(`__obs("${vmMatch[1]}", ${vmMatch[1]});`);
    }

    // Track branch entry right after `{` on control-flow lines
    const trimmed = line.trim();
    if (
      (trimmed.startsWith("if ") ||
        trimmed.startsWith("if(") ||
        trimmed.startsWith("} else") ||
        trimmed.startsWith("while ") ||
        trimmed.startsWith("while(") ||
        trimmed.startsWith("for ") ||
        trimmed.startsWith("for(") ||
        trimmed === "try {" ||
        trimmed.startsWith("} catch") ||
        trimmed.startsWith("} finally")) &&
      trimmed.endsWith("{")
    ) {
      out.push(`__branch(${branchId++});`);
    }
  }
  return out.join("\n");
}

function runInVm(code, seed, trials = 3) {
  const instrumented = instrumentForVm(code);
  const obsByName = new Map();
  const reachedBranches = new Set();
  const branchLineMap = new Map();

  // Compute branchId -> source line of first body statement
  const srcLines = code.split("\n");
  let bid = 0;
  for (let i = 0; i < srcLines.length; i++) {
    const trimmed = srcLines[i].trim();
    if (
      (trimmed.startsWith("if ") ||
        trimmed.startsWith("if(") ||
        trimmed.startsWith("} else") ||
        trimmed.startsWith("while ") ||
        trimmed.startsWith("while(") ||
        trimmed.startsWith("for ") ||
        trimmed.startsWith("for(") ||
        trimmed === "try {" ||
        trimmed.startsWith("} catch") ||
        trimmed.startsWith("} finally")) &&
      trimmed.endsWith("{")
    ) {
      branchLineMap.set(bid++, i + 2); // 1-indexed line after `{`
    }
  }

  let completedAll = true;
  let lastError = null;
  let script;
  try {
    script = new vm.Script(instrumented, { filename: "fuzz.js" });
  } catch (err) {
    return {
      syntaxError: true,
      completedAll: false,
      lastError: err,
      obsByName,
      reachedBranchLines: new Set(),
    };
  }

  for (let t = 0; t < trials; t++) {
    const mathRng = mulberry32((seed ^ Math.imul(t + 1, 0x9e3779b1)) >>> 0);
    const fakeMath = Object.create(Math);
    fakeMath.random = () => mathRng();

    const sandbox = {
      Math: fakeMath,
      __obs(name, val) {
        if (!obsByName.has(name)) obsByName.set(name, []);
        // Snapshot arrays/plain objects at init time so later mutations like `.push(1)`
        // don't cause false mismatches against `init_ty`.
        let snap = val;
        if (Array.isArray(val)) snap = val.slice();
        obsByName.get(name).push(snap);
      },
      __branch(id) {
        reachedBranches.add(id);
      },
    };
    const ctx = vm.createContext(sandbox);
    try {
      script.runInContext(ctx, { timeout: 250 });
    } catch (err) {
      completedAll = false;
      lastError = err;
    }
  }

  const reachedBranchLines = new Set();
  for (const id of reachedBranches) {
    const ln = branchLineMap.get(id);
    if (ln !== undefined) reachedBranchLines.add(ln);
  }

  return {
    syntaxError: false,
    completedAll,
    lastError,
    obsByName,
    reachedBranchLines,
  };
}

// ---------------------------------------------------------------------------
// Running `lyze` in Batches
// ---------------------------------------------------------------------------

function runLyzeBatch(lyzeBin, dir) {
  const res = spawnSync(
    lyzeBin,
    ["check", "--verify-invariants", "--format=json", "--dump-types", dir],
    { encoding: "utf8", maxBuffer: 64 * 1024 * 1024 }
  );
  if (res.error) {
    throw new Error(`Failed to execute ${lyzeBin}: ${res.error.message}`);
  }
  if (res.status !== 0 && res.status !== 1) {
    return {
      crash: true,
      status: res.status,
      stderr: res.stderr,
      stdout: res.stdout,
    };
  }
  try {
    const parsed = JSON.parse(res.stdout);
    const byFile = new Map();
    for (const entry of parsed) {
      byFile.set(path.basename(entry.file), entry);
    }
    return { crash: false, byFile };
  } catch (err) {
    return {
      crash: true,
      status: res.status,
      stderr: `JSON parse failed: ${err.message}\n${res.stderr}`,
      stdout: res.stdout.slice(0, 500),
    };
  }
}

// ---------------------------------------------------------------------------
// Soundness Law Checking (V1, V2, V3)
// ---------------------------------------------------------------------------

const V3_ERROR_CODES = new Set([
  "always-throws",
  "nullable-access",
  "not-callable",
  "property-not-found",
]);

function checkLawsForProgram(code, vmResult, lyzeEntry) {
  const violations = [];
  if (!lyzeEntry) return violations;
  const diags = lyzeEntry.diagnostics || [];
  const bindings = lyzeEntry.bindings || [];

  // Check if file has parse/syntax errors
  const hasParseError = diags.some(
    (d) => d.code === "syntax-error" || d.code === "parse-error"
  );
  if (hasParseError || vmResult.syntaxError) return violations;

  // Law V1: Value & Interval Inhabitation
  for (const b of bindings) {
    if (!/^__v\d+$/.test(b.name)) continue;
    const initTy = b.init_ty;
    if (!isPreciseType(initTy)) continue;
    const observed = vmResult.obsByName.get(b.name);
    if (!observed || observed.length === 0) continue;
    for (const val of observed) {
      if (!satisfiesLyzeType(val, initTy)) {
        violations.push({
          law: "V1",
          detail: `Binding ${b.name}: observed V8 value ${formatValue(val)} (typeof ${typeof val}) does not satisfy lyze init_ty "${initTy}"`,
          binding: b.name,
          observed: formatValue(val),
          expectedTy: initTy,
        });
        break;
      }
    }
  }

  // Law V2: Unreachable-Code Soundness
  for (const d of diags) {
    if (d.code !== "unreachable-code") continue;
    // Check if the flagged line matches any reached branch line (or within 2 lines)
    for (const reachedLn of vmResult.reachedBranchLines) {
      if (d.line === reachedLn || d.line === reachedLn + 1) {
        violations.push({
          law: "V2",
          detail: `unreachable-code reported at line ${d.line}:${d.col}, but branch body at line ${reachedLn} executed in V8`,
          line: d.line,
          code: d.code,
          message: d.message,
        });
        break;
      }
    }
  }

  // Law V3: Zero False Hard Errors on Clean Unannotated Runs
  if (vmResult.completedAll) {
    for (const d of diags) {
      if (d.severity !== "error") continue;
      if (!V3_ERROR_CODES.has(d.code)) continue;
      violations.push({
        law: "V3",
        detail: `Program ran to completion in V8 without throwing, yet lyze emitted error[${d.code}] at line ${d.line}:${d.col}: ${d.message}`,
        line: d.line,
        code: d.code,
        message: d.message,
      });
    }
  }

  return violations;
}

// ---------------------------------------------------------------------------
// Greedy Line Shrinker
// ---------------------------------------------------------------------------

function shrinkProgram(lyzeBin, seed, originalCode, targetLaw) {
  let current = originalCode.split("\n").filter((l) => l.length > 0);

  const testCandidate = (linesArr) => {
    const candidate = linesArr.join("\n") + "\n";
    const vmRes = runInVm(candidate, seed, 3);
    if (vmRes.syntaxError) return null;
    const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "lyze-shrink-"));
    try {
      const fpath = path.join(tmpDir, "repro.js");
      fs.writeFileSync(fpath, candidate, "utf8");
      const batch = runLyzeBatch(lyzeBin, tmpDir);
      if (batch.crash) {
        if (targetLaw === "CRASH") return [{ law: "CRASH", detail: batch.stderr }];
        return null;
      }
      const entry = batch.byFile.get("repro.js");
      const vios = checkLawsForProgram(candidate, vmRes, entry);
      const match = vios.find((v) => v.law === targetLaw);
      return match ? { code: candidate, violation: match } : null;
    } finally {
      fs.rmSync(tmpDir, { recursive: true, force: true });
    }
  };

  let bestViolation = null;
  let changed = true;
  while (changed) {
    changed = false;
    for (let i = current.length - 1; i >= 0; i--) {
      const next = current.slice(0, i).concat(current.slice(i + 1));
      if (next.length === 0) continue;
      const res = testCandidate(next);
      if (res) {
        current = next;
        bestViolation = res.violation;
        changed = true;
        break;
      }
    }
  }

  return {
    code: current.join("\n") + "\n",
    violation: bestViolation,
  };
}

// ---------------------------------------------------------------------------
// Main
// ---------------------------------------------------------------------------

function main() {
  const opts = parseArgs(process.argv.slice(2));
  const lyzeBin = path.resolve(opts.lyzeBin);
  if (!fs.existsSync(lyzeBin)) {
    throw new Error(`lyze binary not found: ${lyzeBin}`);
  }

  const total = opts.reproSeed !== null ? 1 : opts.iterations;
  const startTime = Date.now();
  let v1Count = 0;
  let v2Count = 0;
  let v3Count = 0;
  let crashCount = 0;
  const findings = [];
  const seenFingerprints = new Set();

  for (let offset = 0; offset < total; offset += opts.batchSize) {
    const count = Math.min(opts.batchSize, total - offset);
    const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "lyze-fuzz-v8-"));
    try {
      const items = [];
      for (let j = 0; j < count; j++) {
        const idx = offset + j;
        const seed =
          opts.reproSeed !== null
            ? opts.reproSeed
            : (opts.seed + idx) >>> 0;
        const fname = `prog_${String(idx).padStart(5, "0")}.js`;
        const prog = generateProgram(seed);
        fs.writeFileSync(path.join(tmpDir, fname), prog.code, "utf8");
        items.push({ idx, seed, fname, prog });
      }

      const batch = runLyzeBatch(lyzeBin, tmpDir);
      if (batch.crash) {
        crashCount++;
        console.error(
          `[CRASH] Batch starting at offset ${offset}: exit=${batch.status}\n${batch.stderr}`
        );
        continue;
      }

      for (const item of items) {
        const vmRes = runInVm(item.prog.code, item.seed, 3);
        const entry = batch.byFile.get(item.fname);
        const vios = checkLawsForProgram(item.prog.code, vmRes, entry);
        if (opts.reproSeed !== null) {
          console.log(`=== Seed ${formatSeed(item.seed)} ===`);
          console.log(item.prog.code);
          console.log(`Violations: ${vios.length}`);
        }
        for (const v of vios) {
          if (v.law === "V1") v1Count++;
          else if (v.law === "V2") v2Count++;
          else if (v.law === "V3") v3Count++;

          const fp =
            v.law === "V1"
              ? `V1:${v.expectedTy}:${typeof v.observed}`
              : `${v.law}:${v.code}:${v.message}`;
          if (!seenFingerprints.has(fp) && findings.length < 30) {
            seenFingerprints.add(fp);
            const shrunk = shrinkProgram(lyzeBin, item.seed, item.prog.code, v.law);
            findings.push({
              seed: item.seed,
              law: v.law,
              violation: shrunk.violation || v,
              code: shrunk.code,
            });
          }
        }
      }
    } finally {
      fs.rmSync(tmpDir, { recursive: true, force: true });
    }
  }

  const elapsedMs = Date.now() - startTime;
  const totalVios = v1Count + v2Count + v3Count + crashCount;
  console.log(
    `[fuzz_v8_soundness] iterations=${total} seed=${formatSeed(opts.seed)} elapsed=${elapsedMs}ms`
  );
  console.log(
    `[fuzz_v8_soundness] violations: total=${totalVios} (V1=${v1Count}, V2=${v2Count}, V3=${v3Count}, CRASH=${crashCount}) unique=${findings.length}`
  );

  for (let i = 0; i < findings.length; i++) {
    const f = findings[i];
    console.log(`\n--- Counterexample #${i + 1} [${f.law}] seed=${formatSeed(f.seed)} ---`);
    console.log(f.violation.detail);
    console.log("```js");
    process.stdout.write(f.code);
    console.log("```");
  }

  process.exit(totalVios > 0 ? 1 : 0);
}

main();
