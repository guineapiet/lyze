#!/usr/bin/env node
// Milestone D1: Metamorphic Soundness Fuzzer for `lyze`.
//
// Tests three metamorphic laws against `./target/release/lyze`:
//
//   M1 — JSDoc Non-Masking:
//        Start from crashing JS snippets where `lyze` emits `errors >= 1`.
//        Inject JSDoc comments (`@param`, `@returns`, `@type` — both accurate
//        and partial/lying). Assert `lyze` STILL emits `errors >= 1`.
//
//   M2 — 4-Layout Module & HTML Split Equivalence:
//        Take generated single-file programs (exported functions, classes with
//        `#private` typestate, `divide`/`scale` guards, value refinements) and
//        split into:
//          1. Single `.js` baseline
//          2. 2-file ESM (`lib.js` -> `main.js`)
//          3. 4-file Diamond ESM (`base.js` -> `left.js`, `right.js` -> `main.js`)
//          4. Single `.html` with `<script type="module">` importing `lib.js`
//             (plus 2 classic `<script>` blocks for non-module defs)
//        Assert error presence (`errors == 0` vs `errors >= 1`) and diagnostic
//        codes on the entry file agree across all layouts!
//
//   M3 — Call-Site Polymorphic Isolation:
//        For polymorphic summary functions (`add`, `identity`, `wrap`, `divide`,
//        `scale`), adding a second unrelated call site MUST NOT change the
//        inferred type of the first call (`const r1 = add(1, 2);` stays `3`!).

import { spawnSync } from "node:child_process";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";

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
    iterations: 100,
    seed: 0x5eed,
    lyzeBin: "./target/release/lyze",
  };
  for (let i = 0; i < argv.length; i++) {
    const a = argv[i];
    if (a === "--iterations") opts.iterations = parseIntArg(argv[++i], a);
    else if (a === "--seed") opts.seed = parseIntArg(argv[++i], a);
    else if (a === "--lyze-bin") opts.lyzeBin = argv[++i];
    else if (a === "--help" || a === "-h") {
      console.log(
        [
          "Usage: node tools/fuzz_metamorphic.mjs [options]",
          "  --iterations <N>    Iterations per metamorphic law (default: 100)",
          "  --seed <hex|int>    Base PRNG seed (default: 0x5EED)",
          "  --lyze-bin <path>   Path to lyze binary (default: ./target/release/lyze)",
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

function formatSeed(s) {
  return "0x" + (s >>> 0).toString(16).toUpperCase().padStart(8, "0");
}

// ---------------------------------------------------------------------------
// Running `lyze`
// ---------------------------------------------------------------------------

function runLyze(lyzeBin, targetPath, dumpTypes = false) {
  const args = ["check", "--verify-invariants", "--format=json"];
  if (dumpTypes) args.push("--dump-types");
  args.push(targetPath);
  const res = spawnSync(lyzeBin, args, {
    encoding: "utf8",
    maxBuffer: 64 * 1024 * 1024,
  });
  if (res.error) {
    throw new Error(`Failed to execute ${lyzeBin}: ${res.error.message}`);
  }
  if (res.status !== 0 && res.status !== 1) {
    return { crash: true, status: res.status, stderr: res.stderr };
  }
  try {
    const parsed = JSON.parse(res.stdout);
    const byBase = new Map();
    if (dumpTypes) {
      for (const e of parsed) {
        byBase.set(path.basename(e.file), e);
      }
    } else {
      for (const d of parsed) {
        const base = path.basename(d.path);
        if (!byBase.has(base)) {
          byBase.set(base, { file: d.path, diagnostics: [] });
        }
        byBase.get(base).diagnostics.push(d);
      }
    }
    return { crash: false, entries: parsed, byBase };
  } catch (err) {
    return { crash: true, status: res.status, stderr: `JSON error: ${err.message}\n${res.stderr}` };
  }
}

function errorDiags(entry) {
  return (entry?.diagnostics || []).filter((d) => d.severity === "error");
}

function sortedErrorCodes(entry) {
  return [...new Set(errorDiags(entry).map((d) => d.code))].sort();
}

function bindingType(entry, name) {
  const b = (entry?.bindings || []).find((x) => x.name === name);
  return b ? b.init_ty : null;
}

// ---------------------------------------------------------------------------
// Law M1: JSDoc Non-Masking
// ---------------------------------------------------------------------------

const M1_TEMPLATES = [
  {
    name: "null-deref",
    makeBase: () => `const x = null;\nx.prop;\n`,
    makeAnnotated: (rng) => {
      const tag = pick(rng, [
        "/** @type {string} */",
        "/** @type {string | null} */",
        "/** @type {{ prop: number }} */",
        "/** @type {object} */",
      ]);
      return `${tag}\nconst x = null;\nx.prop;\n`;
    },
  },
  {
    name: "divide-by-zero",
    makeBase: () =>
      `function divide(a, b) {\n  if (b === 0) throw new RangeError("div0");\n  return a / b;\n}\ndivide(10, 0);\n`,
    makeAnnotated: (rng) => {
      const jsdoc = pick(rng, [
        `/**\n * @param {number} a\n * @param {number} b\n * @returns {number}\n */`,
        `/**\n * @param {number} a\n * @param {number} b\n */`,
        `/**\n * @returns {number}\n */`,
      ]);
      return `${jsdoc}\nfunction divide(a, b) {\n  if (b === 0) throw new RangeError("div0");\n  return a / b;\n}\ndivide(10, 0);\n`;
    },
  },
  {
    name: "call-number",
    makeBase: () => `const fn = 42;\nfn();\n`,
    makeAnnotated: (rng) => {
      const tag = pick(rng, [
        "/** @type {Function} */",
        "/** @type {() => number} */",
        "/** @type {number} */",
      ]);
      return `${tag}\nconst fn = 42;\nfn();\n`;
    },
  },
  {
    name: "typestate-send-before-open",
    makeBase: () =>
      `class Socket {\n  #open = false;\n  open() { this.#open = true; }\n  send(msg) {\n    if (!this.#open) throw new Error("closed");\n    return msg;\n  }\n}\nconst s = new Socket();\ns.send("hi");\n`,
    makeAnnotated: (rng) => {
      const jsdoc = pick(rng, [
        `/** @param {string} msg\n * @returns {string} */`,
        `/** @returns {string} */`,
        `/** @param {string} msg */`,
      ]);
      return `class Socket {\n  #open = false;\n  /** @returns {void} */\n  open() { this.#open = true; }\n  ${jsdoc}\n  send(msg) {\n    if (!this.#open) throw new Error("closed");\n    return msg;\n  }\n}\nconst s = new Socket();\ns.send("hi");\n`;
    },
  },
  {
    name: "lying-return-nullable",
    makeBase: () =>
      `function maybeStr(flag) {\n  return flag ? "ok" : null;\n}\nconst s = maybeStr(false);\ns.toUpperCase();\n`,
    makeAnnotated: (rng) => {
      const jsdoc = pick(rng, [
        `/** @param {boolean} flag\n * @returns {string} */`,
        `/** @returns {string | null} */`,
        `/** @param {boolean} flag */`,
      ]);
      return `${jsdoc}\nfunction maybeStr(flag) {\n  return flag ? "ok" : null;\n}\nconst s = maybeStr(false);\ns.toUpperCase();\n`;
    },
  },
  {
    name: "missing-prop",
    makeBase: () => `const obj = { a: 1 };\nobj.missing;\n`,
    makeAnnotated: (rng) => {
      const tag = pick(rng, [
        "/** @type {{ a: number }} */",
        "/** @type {{ a: number, missing: string }} */",
        "/** @type {object} */",
      ]);
      return `${tag}\nconst obj = { a: 1 };\nobj.missing;\n`;
    },
  },
];

function runM1(lyzeBin, iterations, baseSeed) {
  const rng = mulberry32((baseSeed ^ 0x11111111) >>> 0);
  const violations = [];
  let tested = 0;
  let skippedBaseline = 0;

  for (let i = 0; i < iterations; i++) {
    const tpl = M1_TEMPLATES[i % M1_TEMPLATES.length];
    const baseCode = tpl.makeBase();
    const annoCode = tpl.makeAnnotated(rng);
    const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "lyze-m1-"));
    try {
      fs.writeFileSync(path.join(tmpDir, "base.js"), baseCode, "utf8");
      fs.writeFileSync(path.join(tmpDir, "anno.js"), annoCode, "utf8");
      const res = runLyze(lyzeBin, tmpDir, false);
      if (res.crash) {
        violations.push({ law: "M1", name: tpl.name, detail: `CRASH: ${res.stderr}`, code: annoCode });
        continue;
      }
      const baseErrs = errorDiags(res.byBase.get("base.js"));
      if (baseErrs.length === 0) {
        skippedBaseline++;
        continue;
      }
      tested++;
      const annoErrs = errorDiags(res.byBase.get("anno.js"));
      if (annoErrs.length === 0) {
        violations.push({
          law: "M1",
          name: tpl.name,
          detail: `Baseline had ${baseErrs.length} error(s) [${baseErrs.map((d) => d.code).join(", ")}], but JSDoc-annotated variant dropped to 0 errors!`,
          baseCode,
          code: annoCode,
        });
      }
    } finally {
      fs.rmSync(tmpDir, { recursive: true, force: true });
    }
  }
  return { tested, skippedBaseline, violations };
}

// ---------------------------------------------------------------------------
// Law M2: 4-Layout Module & HTML Split Equivalence
// ---------------------------------------------------------------------------

function makeM2Scenario(rng, idx) {
  const scenarios = [
    {
      name: "divide-guard-bad",
      baseDefs: `export function guardNonZero(x) {\n  if (x === 0) throw new RangeError("div0");\n  return x;\n}\n`,
      baseClassic: `function guardNonZero(x) {\n  if (x === 0) throw new RangeError("div0");\n  return x;\n}\n`,
      leftDefs: `export function scale(n) { return n * 2; }\n`,
      leftClassic: `function scale(n) { return n * 2; }\n`,
      rightDefs: `export function divide(a, b) {\n  if (b === 0) throw new RangeError("div0");\n  return a / b;\n}\n`,
      rightClassic: `function divide(a, b) {\n  if (b === 0) throw new RangeError("div0");\n  return a / b;\n}\n`,
      mainBody: `const v = divide(scale(5), guardNonZero(0));\n`,
    },
    {
      name: "divide-guard-ok",
      baseDefs: `export function safeDenom(x) { return x === 0 ? 1 : x; }\n`,
      baseClassic: `function safeDenom(x) { return x === 0 ? 1 : x; }\n`,
      leftDefs: `export function scale(n) { return n * 2; }\n`,
      leftClassic: `function scale(n) { return n * 2; }\n`,
      rightDefs: `export function divide(a, b) {\n  if (b === 0) throw new RangeError("div0");\n  return a / b;\n}\n`,
      rightClassic: `function divide(a, b) {\n  if (b === 0) throw new RangeError("div0");\n  return a / b;\n}\n`,
      mainBody: `const v = divide(scale(5), safeDenom(2));\n`,
    },
    {
      name: "typestate-bad",
      baseDefs: `export class Channel {\n  #ready = false;\n  open() { this.#ready = true; }\n  send(x) {\n    if (!this.#ready) throw new Error("not open");\n    return x;\n  }\n}\n`,
      baseClassic: `class Channel {\n  #ready = false;\n  open() { this.#ready = true; }\n  send(x) {\n    if (!this.#ready) throw new Error("not open");\n    return x;\n  }\n}\n`,
      leftDefs: `export function makeChannel() { return new Channel(); }\n`,
      leftClassic: `function makeChannel() { return new Channel(); }\n`,
      rightDefs: `export function msg() { return "ping"; }\n`,
      rightClassic: `function msg() { return "ping"; }\n`,
      mainBody: `const c = new Channel();\nc.send(msg());\n`,
      leftImportsBase: true,
    },
    {
      name: "typestate-ok",
      baseDefs: `export class Channel {\n  #ready = false;\n  open() { this.#ready = true; }\n  send(x) {\n    if (!this.#ready) throw new Error("not open");\n    return x;\n  }\n}\n`,
      baseClassic: `class Channel {\n  #ready = false;\n  open() { this.#ready = true; }\n  send(x) {\n    if (!this.#ready) throw new Error("not open");\n    return x;\n  }\n}\n`,
      leftDefs: `export function makeChannel() { return new Channel(); }\n`,
      leftClassic: `function makeChannel() { return new Channel(); }\n`,
      rightDefs: `export function msg() { return "ping"; }\n`,
      rightClassic: `function msg() { return "ping"; }\n`,
      mainBody: `const c = new Channel();\nc.open();\nc.send(msg());\n`,
      leftImportsBase: true,
    },
    {
      name: "nullable-refinement-bad",
      baseDefs: `export function maybe(flag) { return flag ? "ok" : null; }\n`,
      baseClassic: `function maybe(flag) { return flag ? "ok" : null; }\n`,
      leftDefs: `export function pickFlag() { return false; }\n`,
      leftClassic: `function pickFlag() { return false; }\n`,
      rightDefs: `export function wrap(s) { return s; }\n`,
      rightClassic: `function wrap(s) { return s; }\n`,
      mainBody: `const r = maybe(pickFlag());\nr.toUpperCase();\n`,
    },
    {
      name: "nullable-refinement-ok",
      baseDefs: `export function maybe(flag) { return flag ? "ok" : null; }\n`,
      baseClassic: `function maybe(flag) { return flag ? "ok" : null; }\n`,
      leftDefs: `export function pickFlag() { return false; }\n`,
      leftClassic: `function pickFlag() { return false; }\n`,
      rightDefs: `export function wrap(s) { return s; }\n`,
      rightClassic: `function wrap(s) { return s; }\n`,
      mainBody: `const r = maybe(pickFlag());\nif (r !== null) { r.toUpperCase(); }\n`,
    },
  ];
  return scenarios[idx % scenarios.length];
}

function getExportNames(code) {
  const names = [];
  const re = /export\s+(?:function|class|const)\s+(\w+)/g;
  let m;
  while ((m = re.exec(code)) !== null) names.push(m[1]);
  return names;
}

function runM2(lyzeBin, iterations, baseSeed) {
  const rng = mulberry32((baseSeed ^ 0x22222222) >>> 0);
  const violations = [];
  let tested = 0;

  for (let i = 0; i < iterations; i++) {
    const s = makeM2Scenario(rng, i);
    tested++;

    const baseNames = getExportNames(s.baseDefs);
    const leftNames = getExportNames(s.leftDefs);
    const rightNames = getExportNames(s.rightDefs);
    const allLibDefs = `${s.baseDefs}${s.leftDefs}${s.rightDefs}`;
    const allLibNames = [...baseNames, ...leftNames, ...rightNames];

    const rootDir = fs.mkdtempSync(path.join(os.tmpdir(), "lyze-m2-"));
    try {
      // Layout 1: Single .js baseline
      const d1 = path.join(rootDir, "l1_single");
      fs.mkdirSync(d1);
      fs.writeFileSync(
        path.join(d1, "main.js"),
        `${s.baseClassic}${s.leftClassic}${s.rightClassic}${s.mainBody}`,
        "utf8"
      );

      // Layout 2: 2-file ESM (lib.js -> main.js)
      const d2 = path.join(rootDir, "l2_esm2");
      fs.mkdirSync(d2);
      fs.writeFileSync(path.join(d2, "lib.js"), allLibDefs, "utf8");
      fs.writeFileSync(
        path.join(d2, "main.js"),
        `import { ${allLibNames.join(", ")} } from "./lib.js";\n${s.mainBody}`,
        "utf8"
      );

      // Layout 3: 4-file Diamond ESM (base.js -> left.js, right.js -> main.js)
      const d3 = path.join(rootDir, "l3_diamond");
      fs.mkdirSync(d3);
      fs.writeFileSync(path.join(d3, "base.js"), s.baseDefs, "utf8");
      fs.writeFileSync(
        path.join(d3, "left.js"),
        `import { ${baseNames.join(", ")} } from "./base.js";\n${s.leftDefs}`,
        "utf8"
      );
      fs.writeFileSync(
        path.join(d3, "right.js"),
        `import { ${baseNames.join(", ")} } from "./base.js";\n${s.rightDefs}`,
        "utf8"
      );
      fs.writeFileSync(
        path.join(d3, "main.js"),
        `import { ${baseNames.join(", ")} } from "./base.js";\nimport { ${leftNames.join(", ")} } from "./left.js";\nimport { ${rightNames.join(", ")} } from "./right.js";\n${s.mainBody}`,
        "utf8"
      );

      // Layout 4: Single .html with 2 classic <script> blocks + module <script> importing lib.js
      const d4 = path.join(rootDir, "l4_html");
      fs.mkdirSync(d4);
      fs.writeFileSync(path.join(d4, "lib.js"), s.rightDefs, "utf8");
      fs.writeFileSync(
        path.join(d4, "app.html"),
        [
          "<!doctype html><html><body>",
          "<script>",
          s.baseClassic.trim(),
          "</script>",
          "<script>",
          s.leftClassic.trim(),
          "</script>",
          '<script type="module">',
          `import { ${rightNames.join(", ")} } from "./lib.js";`,
          s.mainBody.trim(),
          "</script>",
          "</body></html>",
          "",
        ].join("\n"),
        "utf8"
      );

      const r1 = runLyze(lyzeBin, d1, false);
      const r2 = runLyze(lyzeBin, d2, false);
      const r3 = runLyze(lyzeBin, d3, false);
      const r4 = runLyze(lyzeBin, d4, false);

      if (r1.crash || r2.crash || r3.crash || r4.crash) {
        violations.push({
          law: "M2",
          name: s.name,
          detail: "One or more layouts crashed lyze",
        });
        continue;
      }

      const c1 = sortedErrorCodes(r1.byBase.get("main.js"));
      const c2 = sortedErrorCodes(r2.byBase.get("main.js"));
      const c3 = sortedErrorCodes(r3.byBase.get("main.js"));
      const c4 = sortedErrorCodes(r4.byBase.get("app.html"));

      const has1 = c1.length > 0;
      const has2 = c2.length > 0;
      const has3 = c3.length > 0;
      const has4 = c4.length > 0;

      const s1 = JSON.stringify(c1);
      const s2 = JSON.stringify(c2);
      const s3 = JSON.stringify(c3);
      const s4 = JSON.stringify(c4);

      if (!(has1 === has2 && has2 === has3 && has3 === has4 && s1 === s2 && s2 === s3 && s3 === s4)) {
        violations.push({
          law: "M2",
          name: s.name,
          detail: `Layout mismatch: single=${s1}, esm2=${s2}, diamond=${s3}, html=${s4}`,
        });
      }
    } finally {
      fs.rmSync(rootDir, { recursive: true, force: true });
    }
  }
  return { tested, violations };
}

// ---------------------------------------------------------------------------
// Law M3: Call-Site Polymorphic Isolation
// ---------------------------------------------------------------------------

const M3_CASES = [
  {
    name: "add",
    base: `function add(a, b) { return a + b; }\nconst r1 = add(1, 2);\n`,
    extra: `const r2 = add("hello", "!");\n`,
    expected: "3",
  },
  {
    name: "identity",
    base: `function identity(x) { return x; }\nconst r1 = identity(42);\n`,
    extra: `const r2 = identity("hello");\n`,
    expected: "42",
  },
  {
    name: "wrap",
    base: `function wrap(x) { return { value: x }; }\nconst r1 = wrap(7);\n`,
    extra: `const r2 = wrap(null);\n`,
    expected: null, // just assert identical before & after
  },
  {
    name: "divide",
    base: `function divide(a, b) { if (b === 0) throw new RangeError("div0"); return a / b; }\nconst r1 = divide(10, 2);\n`,
    extra: `const r2 = divide(100, 4);\n`,
    expected: "5",
  },
  {
    name: "scale",
    base: `function scale(x) { return x * 2; }\nconst r1 = scale(3);\n`,
    extra: `const r2 = scale(Math.random());\n`,
    expected: "6",
  },
];

function runM3(lyzeBin, iterations, baseSeed) {
  const rng = mulberry32((baseSeed ^ 0x33333333) >>> 0);
  const violations = [];
  let tested = 0;

  for (let i = 0; i < iterations; i++) {
    const c = M3_CASES[i % M3_CASES.length];
    const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "lyze-m3-"));
    try {
      const fBase = path.join(tmpDir, "base.js");
      const fExtra = path.join(tmpDir, "extra.js");
      fs.writeFileSync(fBase, c.base, "utf8");
      fs.writeFileSync(fExtra, c.base + c.extra, "utf8");
      const res = runLyze(lyzeBin, tmpDir, true);
      if (res.crash) {
        violations.push({ law: "M3", name: c.name, detail: `CRASH: ${res.stderr}` });
        continue;
      }
      tested++;
      const tBase = bindingType(res.byBase.get("base.js"), "r1");
      const tExtra = bindingType(res.byBase.get("extra.js"), "r1");
      if (tBase !== tExtra || (c.expected !== null && tExtra !== c.expected)) {
        violations.push({
          law: "M3",
          name: c.name,
          detail: `Call-site pollution: r1 baseline="${tBase}", with extra call="${tExtra}"${c.expected !== null ? ` (expected "${c.expected}")` : ""}`,
          code: c.base + c.extra,
        });
      }
      void rng;
    } finally {
      fs.rmSync(tmpDir, { recursive: true, force: true });
    }
  }
  return { tested, violations };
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

  const start = Date.now();
  const m1 = runM1(lyzeBin, opts.iterations, opts.seed);
  const m2 = runM2(lyzeBin, opts.iterations, opts.seed);
  const m3 = runM3(lyzeBin, opts.iterations, opts.seed);
  const elapsedMs = Date.now() - start;

  const dedupe = (arr) => {
    const seen = new Set();
    const out = [];
    for (const v of arr) {
      const k = `${v.law}:${v.name}:${v.detail}`;
      if (!seen.has(k)) {
        seen.add(k);
        out.push(v);
      }
    }
    return out;
  };

  const allVios = [...dedupe(m1.violations), ...dedupe(m2.violations), ...dedupe(m3.violations)];
  console.log(
    `[fuzz_metamorphic] iterations=${opts.iterations} seed=${formatSeed(opts.seed)} elapsed=${elapsedMs}ms`
  );
  console.log(
    `[fuzz_metamorphic] M1: tested=${m1.tested} skipped=${m1.skippedBaseline} violations=${m1.violations.length}`
  );
  console.log(
    `[fuzz_metamorphic] M2: tested=${m2.tested} violations=${m2.violations.length}`
  );
  console.log(
    `[fuzz_metamorphic] M3: tested=${m3.tested} violations=${m3.violations.length}`
  );

  for (let i = 0; i < allVios.length; i++) {
    const v = allVios[i];
    console.log(`\n--- Counterexample #${i + 1} [${v.law}:${v.name}] ---`);
    console.log(v.detail);
    if (v.code) {
      console.log("```js");
      process.stdout.write(v.code);
      console.log("```");
    }
  }

  process.exit(m1.violations.length + m2.violations.length + m3.violations.length > 0 ? 1 : 0);
}

main();
