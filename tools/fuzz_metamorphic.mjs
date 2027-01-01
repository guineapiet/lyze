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

import vm from "node:vm";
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
// Law M3: Call-Site Polymorphic Isolation (PRNG-generated)
// ---------------------------------------------------------------------------

function makeM3Case(rng, idx) {
  const n1 = Math.floor(rng() * 50) + 1;
  const n2 = Math.floor(rng() * 20) + 1;
  const s1 = pick(rng, ["alpha", "beta", "gamma", "delta", "omega"]);
  const s2 = pick(rng, ["!", "?", "_ok", ":v"]);
  const kind = Math.floor(rng() * 6);
  const fnName = `fn_${idx}`;
  if (kind === 0) {
    return {
      name: `add_num_${idx}`,
      base: `function ${fnName}(a, b) { return a + b; }\nconst r1 = ${fnName}(${n1}, ${n2});\n`,
      extra: `const r2 = ${fnName}("${s1}", "${s2}");\n`,
      expected: String(n1 + n2),
    };
  }
  if (kind === 1) {
    return {
      name: `identity_${idx}`,
      base: `function ${fnName}(x) { return x; }\nconst r1 = ${fnName}(${n1});\n`,
      extra: `const r2 = ${fnName}("${s1}");\n`,
      expected: String(n1),
    };
  }
  if (kind === 2) {
    return {
      name: `wrap_obj_${idx}`,
      base: `function ${fnName}(x) { return { value: x, count: 1 }; }\nconst r1 = ${fnName}(${n1});\n`,
      extra: `const r2 = ${fnName}(null);\n`,
      expected: null,
    };
  }
  if (kind === 3) {
    const d = pick(rng, [1, 2, 4, 5]);
    const numer = n1 * d;
    return {
      name: `divide_guard_${idx}`,
      base: `function ${fnName}(a, b) { if (b === 0) throw new RangeError("div0"); return a / b; }\nconst r1 = ${fnName}(${numer}, ${d});\n`,
      extra: `const r2 = ${fnName}(${numer + d}, ${d + 1});\n`,
      expected: String(n1),
    };
  }
  if (kind === 4) {
    const factor = pick(rng, [2, 3, 4]);
    return {
      name: `scale_${idx}`,
      base: `function ${fnName}(x) { return x * ${factor}; }\nconst r1 = ${fnName}(${n1});\n`,
      extra: `const r2 = ${fnName}(Math.random());\n`,
      expected: String(n1 * factor),
    };
  }
  const flag = rng() < 0.5;
  return {
    name: `wrap_arr_${idx}`,
    base: `function ${fnName}(x) { return [x]; }\nconst r1 = ${fnName}(${flag ? "true" : "false"});\n`,
    extra: `const r2 = ${fnName}(${n2});\n`,
    expected: null,
  };
}

function runM3(lyzeBin, iterations, baseSeed) {
  const rng = mulberry32((baseSeed ^ 0x33333333) >>> 0);
  const violations = [];
  let tested = 0;

  const batchSize = 25;
  for (let start = 0; start < iterations; start += batchSize) {
    const end = Math.min(iterations, start + batchSize);
    const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "lyze-m3-"));
    const cases = [];
    try {
      for (let i = start; i < end; i++) {
        const c = makeM3Case(rng, i);
        cases.push({ i, c });
        fs.writeFileSync(path.join(tmpDir, `base_${i}.js`), c.base, "utf8");
        fs.writeFileSync(path.join(tmpDir, `extra_${i}.js`), c.base + c.extra, "utf8");
      }
      const res = runLyze(lyzeBin, tmpDir, true);
      if (res.crash) {
        violations.push({ law: "M3", name: `batch_${start}`, detail: `CRASH: ${res.stderr}` });
        continue;
      }
      for (const { i, c } of cases) {
        tested++;
        const tBase = bindingType(res.byBase.get(`base_${i}.js`), "r1");
        const tExtra = bindingType(res.byBase.get(`extra_${i}.js`), "r1");
        if (tBase !== tExtra || (c.expected !== null && tExtra !== c.expected)) {
          violations.push({
            law: "M3",
            name: c.name,
            detail: `Call-site pollution: r1 baseline="${tBase}", with extra call="${tExtra}"${c.expected !== null ? ` (expected "${c.expected}")` : ""}`,
            code: c.base + c.extra,
          });
        }
      }
    } finally {
      fs.rmSync(tmpDir, { recursive: true, force: true });
    }
  }
  return { tested, violations };
}

// ---------------------------------------------------------------------------
// Law M4: Multi-File ESM Module-Split Invariance
// ---------------------------------------------------------------------------

function makeM4Case(rng, idx) {
  const n1 = Math.floor(rng() * 50) + 1;
  const n2 = Math.floor(rng() * 20) + 1;
  const s1 = pick(rng, ["hello", "world", "lyze", "test"]);
  const kind = Math.floor(rng() * 4);
  if (kind === 0) {
    return {
      name: `split_add_${idx}`,
      fnName: `helper_${idx}`,
      fnDef: `function helper_${idx}(a, b) { return a + b; }\n`,
      call: `const r1 = helper_${idx}(${n1}, ${n2});\n`,
    };
  }
  if (kind === 1) {
    return {
      name: `split_str_${idx}`,
      fnName: `helper_${idx}`,
      fnDef: `function helper_${idx}(s) { return s.toUpperCase(); }\n`,
      call: `const r1 = helper_${idx}("${s1}");\n`,
    };
  }
  if (kind === 2) {
    return {
      name: `split_obj_${idx}`,
      fnName: `helper_${idx}`,
      fnDef: `function helper_${idx}(x) { return { ok: true, value: x }; }\n`,
      call: `const r1 = helper_${idx}(${n1});\n`,
    };
  }
  return {
    name: `split_guard_${idx}`,
    fnName: `helper_${idx}`,
    fnDef: `function helper_${idx}(a, b) { if (b === 0) throw new RangeError("div0"); return a / b; }\n`,
    call: `const r1 = helper_${idx}(${n1 * 2}, 2);\n`,
  };
}

function runM4(lyzeBin, iterations, baseSeed) {
  const rng = mulberry32((baseSeed ^ 0x44444444) >>> 0);
  const violations = [];
  let tested = 0;

  const batchSize = 25;
  for (let start = 0; start < iterations; start += batchSize) {
    const end = Math.min(iterations, start + batchSize);
    const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "lyze-m4-"));
    const cases = [];
    try {
      for (let i = start; i < end; i++) {
        const c = makeM4Case(rng, i);
        cases.push({ i, c });
        fs.writeFileSync(path.join(tmpDir, `single_${i}.js`), c.fnDef + c.call, "utf8");
        fs.writeFileSync(path.join(tmpDir, `dep_${i}.js`), `export ${c.fnDef}`, "utf8");
        fs.writeFileSync(
          path.join(tmpDir, `main_${i}.js`),
          `import { ${c.fnName} } from "./dep_${i}.js";\n${c.call}`,
          "utf8"
        );
      }
      const res = runLyze(lyzeBin, tmpDir, true);
      if (res.crash) {
        violations.push({ law: "M4", name: `batch_${start}`, detail: `CRASH: ${res.stderr}` });
        continue;
      }
      for (const { i, c } of cases) {
        tested++;
        const tSingle = bindingType(res.byBase.get(`single_${i}.js`), "r1");
        const tMain = bindingType(res.byBase.get(`main_${i}.js`), "r1");
        if (tSingle !== tMain) {
          violations.push({
            law: "M4",
            name: c.name,
            detail: `ESM split mismatch: single="${tSingle}", main="${tMain}"`,
            code: `// single\n${c.fnDef}${c.call}// dep\nexport ${c.fnDef}// main\nimport { ${c.fnName} } from "./dep_${i}.js";\n${c.call}`,
          });
        }
      }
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

function runLyzeWithArgs(lyzeBin, targetPath, extraArgs = []) {
  const args = ["check", "--verify-invariants", "--format=json", ...extraArgs, targetPath];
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
    for (const d of parsed) {
      const base = path.basename(d.path);
      if (!byBase.has(base)) {
        byBase.set(base, { file: d.path, diagnostics: [] });
      }
      byBase.get(base).diagnostics.push(d);
    }
    return { crash: false, entries: parsed, byBase };
  } catch (err) {
    return { crash: true, status: res.status, stderr: `JSON error: ${err.message}\n${res.stderr}` };
  }
}

const M5_SCENARIOS = [
  {
    name: "typed-param",
    preamble: `/** @param {number} n */ function reqNum(n) { return n + 1; }\n`,
    preambleExport: `/** @param {number} n */ export function reqNum(n) { return n + 1; }\n`,
    expr: (a) => `reqNum(${a})`,
    vBad: `'bad'`,
    vOk: `42`,
  },
  {
    name: "typeof-guard",
    preamble: `function mustStr(s) { if (typeof s !== 'string') throw new TypeError('str'); return s; }\n`,
    preambleExport: `export function mustStr(s) { if (typeof s !== 'string') throw new TypeError('str'); return s; }\n`,
    expr: (a) => `mustStr(${a})`,
    vBad: `123`,
    vOk: `'ok'`,
  },
  {
    name: "arith-nan",
    preamble: ``,
    preambleExport: ``,
    expr: (a) => `${a} / 2`,
    vBad: `'100px'`,
    vOk: `10`,
  },
  {
    name: "mixed-bigint",
    preamble: ``,
    preambleExport: ``,
    expr: (a) => `${a} * 2n`,
    vBad: `3`,
    vOk: `3n`,
  },
  {
    name: "symbol-arith",
    preamble: ``,
    preambleExport: ``,
    expr: (a) => `${a} - 1`,
    vBad: `Symbol('x')`,
    vOk: `5`,
  },
  {
    name: "missing-method",
    preamble: ``,
    preambleExport: ``,
    expr: (a) => `${a}.toUpperCase()`,
    vBad: `123`,
    vOk: `'abc'`,
  },
  {
    name: "chained-deref",
    preamble: ``,
    preambleExport: ``,
    expr: (a) => `${a}.x.toFixed(2)`,
    vBad: `{ x: 'bad' }`,
    vOk: `{ x: 3.14 }`,
  },
  {
    name: "null-deref",
    preamble: ``,
    preambleExport: ``,
    expr: (a) => `${a}.x`,
    vBad: `null`,
    vOk: `{ x: 1 }`,
  },
  {
    name: "closed-missing-prop",
    preamble: ``,
    preambleExport: ``,
    expr: (a) => `${a}.x`,
    vBad: `{ y: 1 }`,
    vOk: `{ x: 1 }`,
  },
  {
    name: "call-non-fn",
    preamble: ``,
    preambleExport: ``,
    expr: (a) => `${a}(42)`,
    vBad: `'str'`,
    vOk: `(n) => n + 1`,
  },
  {
    name: "callback-mismatch",
    preamble: `/** @param {string} s */ function reqStr(s) { return s; }\n`,
    preambleExport: `/** @param {string} s */ export function reqStr(s) { return s; }\n`,
    expr: (a) => `${a}(42)`,
    vBad: `reqStr`,
    vOk: `(n) => n + 1`,
  },
];

function runM5(lyzeBin, iterations, baseSeed) {
  const rng = mulberry32((baseSeed ^ 0x55555555) >>> 0);
  const violations = [];
  let tested = 0;

  for (let i = 0; i < iterations; i++) {
    const s = M5_SCENARIOS[i % M5_SCENARIOS.length];
    const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "lyze-m5-"));
    try {
      const variants = [
        ["ret-bad", `${s.preamble}function f1(a) { return ${s.expr("a")}; }\nf1(${s.vBad});\n`, true, []],
        ["void-bad", `${s.preamble}function f1(a) { ${s.expr("a")}; }\nf1(${s.vBad});\n`, true, []],
        ["hoist2-bad", `${s.preamble}f2(${s.vBad});\nfunction f2(a) { return f1(a); }\nfunction f1(a) { return ${s.expr("a")}; }\n`, true, []],
        ["apply-bad", `${s.preamble}function apply(fn, x) { return fn(x); }\nfunction f1(a) { return ${s.expr("a")}; }\napply(f1, ${s.vBad});\n`, true, []],
        ["ret-ok", `${s.preamble}export function f1(a) { return ${s.expr("a")}; }\nexport const ok = f1(${s.vOk});\n`, false, []],
        ["ret-ok-cert", `${s.preambleExport}export function f1(a) { return ${s.expr("a")}; }\nexport const ok = f1(${s.vOk});\n`, false, ["--certified"]],
      ];
      for (const [vname, code, expectErr, extraArgs] of variants) {
        const f = path.join(tmpDir, `${vname}.js`);
        fs.writeFileSync(f, code, "utf8");
        const res = runLyzeWithArgs(lyzeBin, f, extraArgs);
        tested++;
        if (res.crash) {
          violations.push({ law: "M5", name: `${s.name}:${vname}`, detail: `CRASH: ${res.stderr}`, code });
          continue;
        }
        const errs = errorDiags(res.byBase.get(`${vname}.js`));
        if (expectErr && errs.length === 0) {
          violations.push({
            law: "M5",
            name: `${s.name}:${vname}`,
            detail: `Expected errors >= 1, got 0`,
            code,
          });
        } else if (!expectErr && errs.length > 0) {
          violations.push({
            law: "M5",
            name: `${s.name}:${vname}`,
            detail: `Expected 0 errors, got ${errs.length}: ${errs.map((e) => `${e.code}: ${e.message}`).join("; ")}`,
            code,
          });
        }
      }
      const lib = path.join(tmpDir, "lib.js");
      const main = path.join(tmpDir, "main.js");
      const impLine = s.preambleExport ? `import { f1 } from './lib.js';\n` : `import { f1 } from './lib.js';\n`;
      fs.writeFileSync(lib, `${s.preambleExport}export function f1(a) { return ${s.expr("a")}; }\n`, "utf8");
      fs.writeFileSync(main, `${impLine}f1(${s.vBad});\n`, "utf8");
      const esmRes = runLyzeWithArgs(lyzeBin, main, []);
      tested++;
      if (esmRes.crash) {
        violations.push({ law: "M5", name: `${s.name}:esm-bad`, detail: `CRASH: ${esmRes.stderr}`, code: "" });
      } else if (errorDiags(esmRes.byBase.get("main.js")).length === 0) {
        violations.push({
          law: "M5",
          name: `${s.name}:esm-bad`,
          detail: `Expected cross-file ESM errors >= 1, got 0`,
          code: fs.readFileSync(lib, "utf8") + "\n" + fs.readFileSync(main, "utf8"),
        });
      }
    } finally {
      fs.rmSync(tmpDir, { recursive: true, force: true });
    }
    void rng();
  }
  return { tested, violations };
}

function runM6(lyzeBin, iterations, baseSeed) {
  const rng = mulberry32((baseSeed ^ 0x66666666) >>> 0);
  const bodies = [
    (a) => `return ${a}.prop;`,
    (a) => `return ${a}.toUpperCase();`,
    (a) => `return ${a}.toFixed(2);`,
    (a) => `return ${a}(42);`,
    (a) => `return ${a} + 1n;`,
    (a) => `return ${a} - 1;`,
    (a) => `return ${a}.x.y;`,
  ];
  const vals = [
    `null`,
    `undefined`,
    `123`,
    `'hello'`,
    `true`,
    `Symbol('s')`,
    `1n`,
    `{ y: 1 }`,
    `{ x: null }`,
    `{ x: 1 }`,
    `(n) => n + 1`,
  ];
  const violations = [];
  let tested = 0;
  let crashesObserved = 0;

  for (let i = 0; i < iterations; i++) {
    const body = pick(rng, bodies)("a");
    const v = pick(rng, vals);
    const src = `function f(a) { ${body} }\nf(${v});\n`;
    let threwTypeError = false;
    try {
      vm.runInNewContext(src, Object.create(null), { timeout: 50 });
    } catch (e) {
      if (e && e.name === "TypeError") {
        threwTypeError = true;
      }
    }
    if (!threwTypeError) continue;
    crashesObserved++;
    const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "lyze-m6-"));
    try {
      const f = path.join(tmpDir, "case.js");
      fs.writeFileSync(f, src, "utf8");
      const res = runLyzeWithArgs(lyzeBin, f, []);
      tested++;
      if (res.crash) {
        violations.push({ law: "M6", name: `v8-typeerror-${i}`, detail: `CRASH: ${res.stderr}`, code: src });
      } else if (errorDiags(res.byBase.get("case.js")).length === 0) {
        violations.push({
          law: "M6",
          name: `v8-typeerror-${i}`,
          detail: `V8 threw TypeError at runtime, but lyze emitted 0 errors`,
          code: src,
        });
      }
    } finally {
      fs.rmSync(tmpDir, { recursive: true, force: true });
    }
  }
  return { tested, crashesObserved, violations };
}

function makeM7Case(rng, idx) {
  const pickIdx = idx % 10;
  switch (pickIdx) {
    case 0: {
      const s = pick(rng, ['"alpha"', '"beta"', '"gamma"']);
      return {
        name: `shout-map-${idx}`,
        good: `function shout(s) { return s.toUpperCase(); }\nconst result = [${s}, "ok"].map(shout)[0];\nconsole.log(result);\n`,
        bad: `function shout(s) { return s.toUpperCase(); }\nconst result = [${s}, "ok"].map(shout)[0];\nresult.toFixed(2);\n`,
      };
    }
    case 1: {
      const n = pick(rng, ["4", "8", "12"]);
      return {
        name: `half-num-${idx}`,
        good: `function half(x) { return x / 2; }\nconst result = half(${n});\nconsole.log(result);\n`,
        bad: `function half(x) { return x / 2; }\nconst result = half(${n});\nresult.toUpperCase();\n`,
      };
    }
    case 2: {
      const s = pick(rng, ['"hi"', '"bye"']);
      return {
        name: `async-shout-${idx}`,
        good: `async function asyncShout(s) { return s.toUpperCase(); }\nasync function main() { const result = await asyncShout(${s}); return result; }\nmain();\n`,
        bad: `async function asyncShout(s) { return s.toUpperCase(); }\nasync function main() { const result = await asyncShout(${s}); return result.toFixed(2); }\nmain();\n`,
      };
    }
    case 3: {
      return {
        name: `class-box-str-${idx}`,
        good: `class Box { constructor(v) { this.v = v; } get() { return this.v; } }\nconst result = new Box("hello").get();\nconsole.log(result);\n`,
        bad: `class Box { constructor(v) { this.v = v; } get() { return this.v; } }\nconst result = new Box("hello").get();\nresult.toFixed(2);\n`,
      };
    }
    case 4: {
      return {
        name: `class-box-num-${idx}`,
        good: `class Box { constructor(v) { this.v = v; } get() { return this.v; } }\nconst result = new Box(42).get();\nconsole.log(result);\n`,
        bad: `class Box { constructor(v) { this.v = v; } get() { return this.v; } }\nconst result = new Box(42).get();\nresult.toUpperCase();\n`,
      };
    }
    case 5: {
      return {
        name: `for-of-sum-${idx}`,
        good: `function sumHalf(items) { let t = 0; for (const x of items) { t += x / 2; } return t; }\nconst result = sumHalf([2, 4, 6]);\nconsole.log(result);\n`,
        bad: `function sumHalf(items) { let t = 0; for (const x of items) { t += x / 2; } return t; }\nconst result = sumHalf(["bad"]);\nconsole.log(result);\n`,
      };
    }
    case 6: {
      return {
        name: `rest-forward-${idx}`,
        good: `/** @param {number} n */\nfunction reqNum(n) { return n + 1; }\nfunction forward(...args) { return reqNum(...args); }\nconst result = forward(7);\nconsole.log(result);\n`,
        bad: `/** @param {number} n */\nfunction reqNum(n) { return n + 1; }\nfunction forward(...args) { return reqNum(...args); }\nconst result = forward("bad");\nconsole.log(result);\n`,
      };
    }
    case 7: {
      return {
        name: `object-values-${idx}`,
        good: `const result = Object.values({ a: 1, b: 2 })[0];\nconsole.log(result);\n`,
        bad: `const result = Object.values({ a: 1, b: 2 })[0];\nresult.toUpperCase();\n`,
      };
    }
    case 8: {
      const s = pick(rng, ['"hello"', '"world"']);
      const n = pick(rng, ["10", "42"]);
      return {
        name: `poly-make-object-${idx}`,
        good: `function makeObject(x, y) { return { something: x, somethingElse: x, anotherThing: y }; }\nconst result = makeObject(${s}, ${n});\nconsole.log(result.something.toUpperCase(), result.anotherThing.toFixed(2));\n`,
        bad: `function makeObject(x, y) { return { something: x, somethingElse: x, anotherThing: y }; }\nconst result = makeObject(${s}, ${n});\nresult.anotherThing.toUpperCase();\n`,
      };
    }
    default: {
      const s1 = pick(rng, ['"a"', '"b"']);
      const s2 = pick(rng, ['"c"', '"d"']);
      const n = pick(rng, ["1", "2"]);
      return {
        name: `poly-check-same-type-${idx}`,
        good: `function checkSameType(x, y) { if (typeof x !== typeof y) throw new TypeError("mismatch"); }\ncheckSameType(${s1}, ${s2});\nconsole.log("ok");\n`,
        bad: `function checkSameType(x, y) { if (typeof x !== typeof y) throw new TypeError("mismatch"); }\ncheckSameType(${s1}, ${n});\n`,
      };
    }
  }
}

function runM7(lyzeBin, iterations, baseSeed) {
  const rng = mulberry32((baseSeed ^ 0x77771234) >>> 0);
  const violations = [];
  let tested = 0;
  for (let i = 0; i < iterations; i++) {
    const c = makeM7Case(rng, i);
    const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "lyze-m7-"));
    try {
      const fGood = path.join(tmpDir, "good.js");
      fs.writeFileSync(fGood, c.good, "utf8");
      const resGood = spawnSync(
        lyzeBin,
        ["check", "--verify-invariants", "--stats", "--format=json", fGood],
        { encoding: "utf8", maxBuffer: 64 * 1024 * 1024 }
      );
      tested++;
      if (resGood.status !== 0 && resGood.status !== 1) {
        violations.push({ law: "M7", name: c.name, detail: `CRASH good: ${resGood.stderr}`, code: c.good });
        continue;
      }
      let parsedGood;
      try {
        parsedGood = JSON.parse(resGood.stdout);
      } catch (e) {
        violations.push({ law: "M7", name: c.name, detail: `JSON parse error: ${e.message}`, code: c.good });
        continue;
      }
      const goodErrs = (parsedGood.diagnostics ?? []).filter((d) => d.severity === "error");
      const goodAny = parsedGood.epistemic_stats?.any ?? 0;
      if (goodErrs.length > 0) {
        violations.push({
          law: "M7",
          name: c.name,
          detail: `False positive on valid concrete program: ${JSON.stringify(goodErrs)}`,
          code: c.good,
        });
        continue;
      }
      if (goodAny > 0) {
        violations.push({
          law: "M7",
          name: c.name,
          detail: `Epistemic leak: stats.any=${goodAny} on closed plain-JS program`,
          code: c.good,
        });
        continue;
      }

      const fBad = path.join(tmpDir, "bad.js");
      fs.writeFileSync(fBad, c.bad, "utf8");
      const resBad = spawnSync(
        lyzeBin,
        ["check", "--verify-invariants", "--format=json", fBad],
        { encoding: "utf8", maxBuffer: 64 * 1024 * 1024 }
      );
      if (resBad.status !== 1) {
        violations.push({
          law: "M7",
          name: c.name,
          detail: `Silent collapse: invalid mutation exited ${resBad.status} instead of 1`,
          code: c.bad,
        });
      }
    } finally {
      fs.rmSync(tmpDir, { recursive: true, force: true });
    }
  }
  return { tested, violations };
}

function makeM8Case(rng, idx) {
  const s = pick(rng, ['"alpha"', '"beta"', '"gamma"']);
  const n = pick(rng, ["10", "42", "99"]);
  switch (idx % 7) {
    case 0:
      return {
        name: `m8-template-empty-arr-${idx}`,
        expectError: true,
        tags: ["@template T", "@param {T} x", "@returns {T}"],
        body: `export function badArr(x) { void x; return []; }\n`,
      };
    case 1:
      return {
        name: `m8-template-empty-obj-${idx}`,
        expectError: true,
        tags: ["@template T", "@param {T} x", "@returns {T}"],
        body: `export function badObj(x) { void x; return {}; }\n`,
      };
    case 2:
      return {
        name: `m8-skolem-rigid-cb-${idx}`,
        expectError: true,
        tags: ["@template T", "@param {(x: T) => T} fn", "@returns {T}"],
        body: `export function badSkolem(fn) { return fn(${n}); }\n`,
      };
    case 3:
      return {
        name: `m8-gen-two-params-bad-${idx}`,
        expectError: true,
        tags: ["@param {string} a", "@param {string} b"],
        body: `function* strGen(a, b) { yield a; yield b; }\nexport const out = strGen(${s}, "ok").map((v) => v.toFixed()).toArray();\n`,
      };
    case 4:
      return {
        name: `m8-skolem-optional-prev-ok-${idx}`,
        expectError: false,
        tags: ["@template T", "@param {(prev?: T) => T} fn", "@returns {T}"],
        body: `export function runOnce(fn) { let v = undefined; const next = fn(v); return next; }\nexport const ok = runOnce(() => ${s}).toUpperCase();\n`,
      };
    default:
      return {
        name: `m8-required-param-arity-${idx}`,
        expectError: true,
        tags: ["@param {(err: unknown) => unknown} onError", "@returns {() => void}"],
        body: `function guard(onError) { return typeof onError === "function" ? () => { onError(null); } : () => {}; }\nguard();\n`,
      };
  }
}

function runM8(lyzeBin, iterations, baseSeed) {
  const rng = mulberry32((baseSeed ^ 0x88884321) >>> 0);
  const violations = [];
  let tested = 0;
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "lyze-m8-"));
  try {
    const cases = [];
    const filePaths = [];
    for (let i = 0; i < iterations; i++) {
      const c = makeM8Case(rng, i);
      const multiDoc = `/**\n${c.tags.map((t) => ` * ${t}`).join("\n")}\n */\n${c.body}`;
      const singleDoc = `/** ${c.tags.join(" ")} */\n${c.body}`;
      const fMulti = path.join(tmpDir, `m_${i}.mjs`);
      const fSingle = path.join(tmpDir, `s_${i}.mjs`);
      fs.writeFileSync(fMulti, multiDoc, "utf8");
      fs.writeFileSync(fSingle, singleDoc, "utf8");
      cases.push({ ...c, multiDoc, singleDoc, fMulti, fSingle });
      filePaths.push(fMulti, fSingle);
    }
    const res = spawnSync(
      lyzeBin,
      ["check", "--verify-invariants", "--format=json", ...filePaths],
      { encoding: "utf8", maxBuffer: 64 * 1024 * 1024 }
    );
    if (res.status !== 0 && res.status !== 1) {
      violations.push({
        law: "M8",
        name: "batch-crash",
        detail: `CRASH (${res.status}): ${res.stderr}`,
      });
      return { tested: iterations, violations };
    }
    const diags = JSON.parse(res.stdout);
    const byFile = new Map();
    for (const d of diags) {
      if (d.severity !== "error") continue;
      const base = path.basename(d.path || d.file || "");
      const arr = byFile.get(base) || [];
      arr.push(d.code);
      byFile.set(base, arr);
    }
    for (let i = 0; i < cases.length; i++) {
      tested++;
      const c = cases[i];
      const mCodes = (byFile.get(`m_${i}.mjs`) || []).slice().sort();
      const sCodes = (byFile.get(`s_${i}.mjs`) || []).slice().sort();
      if (mCodes.join(",") !== sCodes.join(",")) {
        violations.push({
          law: "M8",
          name: c.name,
          detail: `Multi-line JSDoc codes [${mCodes}] != single-line JSDoc codes [${sCodes}]`,
          code: c.singleDoc,
        });
      } else if (c.expectError && sCodes.length === 0) {
        violations.push({
          law: "M8",
          name: c.name,
          detail: `Expected error on invalid JSDoc contract, got 0 errors`,
          code: c.singleDoc,
        });
      } else if (!c.expectError && sCodes.length > 0) {
        violations.push({
          law: "M8",
          name: c.name,
          detail: `Unexpected error [${sCodes}] on valid JSDoc program`,
          code: c.singleDoc,
        });
      }
    }
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
  return { tested, violations };
}

function makeM9Case(rng, idx) {
  const s = pick(rng, ['"hello"', '"world"', '"lyze"']);
  const n = pick(rng, ["7", "21", "42"]);
  switch (idx % 9) {
    case 0:
      return {
        name: `m9-hof-compose-${idx}`,
        good: `function compose(f, g) { return (x) => g(f(x)); }\nconst fn = compose((s) => s.length, (k) => k * 2);\nexport const r = fn(${s}).toFixed(1);\n`,
        bad: `function compose(f, g) { return (x) => g(f(x)); }\nconst fn = compose((s) => s.length, (k) => k.toUpperCase());\nexport const r = fn(${s});\n`,
      };
    case 1:
      return {
        name: `m9-hof-mappair-${idx}`,
        good: `export function mapPair(p, fn) { return { first: fn(p.first), second: p.second }; }\nconst out = mapPair({ first: ${n}, second: ${s} }, (x) => x * 2);\nexport const ok = out.first.toFixed(0);\n`,
        bad: `export function mapPair(p, fn) { return { first: fn(p.first), second: p.second }; }\nexport const bad = mapPair({ first: ${n}, second: ${s} }, (x) => x.toUpperCase());\n`,
      };
    case 2:
      return {
        name: `m9-weakmap-inside-template-${idx}`,
        good: `const wm = new WeakMap();\n/** @template T @param {T} target */\nexport function attach(target) {\n  const list = [];\n  if (target && typeof target === "object") { wm.set(target, list); }\n  return target;\n}\nexport const r = attach({ ok: true }).ok;\n`,
        bad: `const wm = new WeakMap();\nwm.set("primitive-key", 1);\n`,
      };
    case 3:
      return {
        name: `m9-generator-iterator-chain-${idx}`,
        good: `function* gen(a, b) { for (let i = a; i < b; i += 1) yield i; }\nexport function top(n) {\n  if (n < 0 || Number.isNaN(n)) return [];\n  return gen(0, 8).filter((x) => x % 2 === 0).map((x) => x * x).drop(1).take(n).toArray().toSorted((a, b) => b - a);\n}\nexport const r = top(2);\n`,
        bad: `function* gen() { yield ${s}; }\nexport const r = gen().map((x) => x.toFixed()).toArray();\n`,
      };
    case 4:
      return {
        name: `m9-promisify-multi-overload-${idx}`,
        good: `import { promisify, styleText } from "node:util";\nimport { execFile } from "node:child_process";\nimport { DatabaseSync } from "node:sqlite";\nconst execFileAsync = promisify(execFile);\nexport async function probe() {\n  const db = new DatabaseSync(":memory:");\n  db.exec("SELECT 1");\n  const { stdout } = await execFileAsync("node", ["-v"], { timeout: 1000 });\n  const u = new URL("./x.mjs", import.meta.url);\n  return styleText(["bold", "green"], stdout.trim() + u.pathname);\n}\n`,
        bad: `import { promisify, styleText } from "node:util";\nimport { execFile } from "node:child_process";\nconst execFileAsync = promisify(execFile);\nvoid execFileAsync(12345);\nvoid styleText("not-a-valid-color", "x");\n`,
      };
    case 5:
      return {
        name: `m9-destructured-default-options-${idx}`,
        good: `export function pickOpts(xs, { ascending = false, limit = 2, tag } = {}) {\n  const ordered = xs.toSorted((a, b) => (ascending ? a - b : b - a));\n  return { top: ordered.slice(0, limit), tag };\n}\nexport const a = pickOpts([3, 1, 2]);\nexport const b = pickOpts([3, 1, 2], { ascending: true, tag: ${s} });\n`,
        bad: `export function pickOpts(xs, { ascending = false } = {}) {\n  return xs.toSorted((a, b) => (ascending ? a - b : b - a));\n}\nvoid pickOpts([1, 2], { ascending: "not-a-boolean" });\n`,
      };
    case 6:
      return {
        name: `m9-chain-demand-${idx}`,
        good: `export function parseLines(input) {\n  const lines = input.split("\\n").map((l) => l.trim()).filter((l) => l !== "");\n  const out = [];\n  for (const line of lines) { out.push(Number(line)); }\n  return out;\n}\nexport const a = parseLines("1\\n 2 \\n\\n3");\n`,
        bad: `export function parseLines(input) {\n  const lines = input.split("\\n").map((l) => l.trim()).filter((l) => l !== "");\n  const out = [];\n  for (const line of lines) { out.push(Number(line)); }\n  return out;\n}\nvoid parseLines({ split: () => [1, 2, 3] });\n`,
      };
    case 7:
      return {
        name: `m9-mutable-container-variance-${idx}`,
        good: `/** @param {(number | string)[]} items */\nfunction printAll(items) { for (const x of items) { void x; } }\n/** @type {number[]} */\nconst nums = [1, 2, 3];\nprintAll(nums);\n`,
        bad: `/** @param {(number | string)[]} items */\nfunction mutateArray(items) { items.push("x"); }\n/** @type {number[]} */\nconst nums = [1, 2, 3];\nmutateArray(nums);\n`,
      };
    default:
      return {
        name: `m9-optional-prop-and-array-row-${idx}`,
        good: `export function encode(frame) { const flags = frame.flags ?? 0; return { id: frame.id + 1, flags }; }\nexport function summarize(items) {\n  let c = 0;\n  for (const _ of items) c += 1;\n  const ok = items.values().filter((x) => x.ok).toArray();\n  return { c, ok };\n}\nexport const a = encode({ id: ${n} });\nexport const b = summarize([{ ok: true }]);\n`,
        bad: `/** @param {ReadonlyArray<{ tag: string }>} xs */\nexport function badMut(xs) { xs.push({ tag: "no" }); }\n`,
      };
  }
}

function runM9(lyzeBin, iterations, baseSeed) {
  const rng = mulberry32((baseSeed ^ 0x99995678) >>> 0);
  const violations = [];
  let tested = 0;
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "lyze-m9-"));
  try {
    const cases = [];
    const goodFiles = [];
    const badFiles = [];
    for (let i = 0; i < iterations; i++) {
      const c = makeM9Case(rng, i);
      const fg = path.join(tmpDir, `g_${i}.mjs`);
      const fb = path.join(tmpDir, `b_${i}.mjs`);
      fs.writeFileSync(fg, c.good, "utf8");
      fs.writeFileSync(fb, c.bad, "utf8");
      cases.push({ ...c, fg, fb });
      goodFiles.push(fg);
      badFiles.push(fb);
    }
    const resGood = spawnSync(
      lyzeBin,
      ["check", "--verify-invariants", "--stats", "--format=json", ...goodFiles],
      { encoding: "utf8", maxBuffer: 64 * 1024 * 1024 }
    );
    const resBad = spawnSync(
      lyzeBin,
      ["check", "--verify-invariants", "--format=json", ...badFiles],
      { encoding: "utf8", maxBuffer: 64 * 1024 * 1024 }
    );
    if ((resGood.status !== 0 && resGood.status !== 1) || (resBad.status !== 0 && resBad.status !== 1)) {
      violations.push({
        law: "M9",
        name: "batch-crash",
        detail: `CRASH good=${resGood.status} bad=${resBad.status} ${resGood.stderr} ${resBad.stderr}`,
      });
      return { tested: iterations, violations };
    }
    const parsedGood = JSON.parse(resGood.stdout);
    const goodDiags = parsedGood.diagnostics ?? [];
    const goodAny = parsedGood.epistemic_stats?.any ?? 0;
    if (goodAny > 0) {
      violations.push({
        law: "M9",
        name: "epistemic-any-leak",
        detail: `stats.any=${goodAny} across M9 good corpus (expected 0)`,
      });
    }
    const badDiags = JSON.parse(resBad.stdout);
    const goodByFile = new Map();
    for (const d of goodDiags) {
      if (d.severity !== "error") continue;
      const b = path.basename(d.path || d.file || "");
      goodByFile.set(b, (goodByFile.get(b) || 0) + 1);
    }
    const badByFile = new Map();
    for (const d of badDiags) {
      if (d.severity !== "error") continue;
      const b = path.basename(d.path || d.file || "");
      badByFile.set(b, (badByFile.get(b) || 0) + 1);
    }
    for (let i = 0; i < cases.length; i++) {
      tested++;
      const c = cases[i];
      const gErr = goodByFile.get(`g_${i}.mjs`) || 0;
      const bErr = badByFile.get(`b_${i}.mjs`) || 0;
      if (gErr > 0) {
        violations.push({
          law: "M9",
          name: c.name,
          detail: `False positive (${gErr} error(s)) on valid feature-interaction program`,
          code: c.good,
        });
      }
      if (bErr === 0) {
        violations.push({
          law: "M9",
          name: c.name,
          detail: `Silent regression: 0 errors emitted on broken feature-interaction probe`,
          code: c.bad,
        });
      }
    }
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
  return { tested, violations };
}

  const start = Date.now();
  const m1 = runM1(lyzeBin, opts.iterations, opts.seed);
  const m2 = runM2(lyzeBin, opts.iterations, opts.seed);
  const m3 = runM3(lyzeBin, opts.iterations, opts.seed);
  const m4 = runM4(lyzeBin, opts.iterations, opts.seed);
  const m5 = runM5(lyzeBin, opts.iterations, opts.seed);
  const m6 = runM6(lyzeBin, opts.iterations, opts.seed);
  const m7 = runM7(lyzeBin, opts.iterations, opts.seed);
  const m8 = runM8(lyzeBin, opts.iterations, opts.seed);
  const m9 = runM9(lyzeBin, opts.iterations, opts.seed);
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

  const allVios = [
    ...dedupe(m1.violations),
    ...dedupe(m2.violations),
    ...dedupe(m3.violations),
    ...dedupe(m4.violations),
    ...dedupe(m5.violations),
    ...dedupe(m6.violations),
    ...dedupe(m7.violations),
    ...dedupe(m8.violations),
    ...dedupe(m9.violations),
  ];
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
  console.log(
    `[fuzz_metamorphic] M4: tested=${m4.tested} violations=${m4.violations.length}`
  );
  console.log(
    `[fuzz_metamorphic] M5: tested=${m5.tested} violations=${m5.violations.length}`
  );
  console.log(
    `[fuzz_metamorphic] M6: tested=${m6.tested} v8_crashes=${m6.crashesObserved} violations=${m6.violations.length}`
  );
  console.log(
    `[fuzz_metamorphic] M7: tested=${m7.tested} violations=${m7.violations.length}`
  );
  console.log(
    `[fuzz_metamorphic] M8: tested=${m8.tested} violations=${m8.violations.length}`
  );
  console.log(
    `[fuzz_metamorphic] M9: tested=${m9.tested} violations=${m9.violations.length}`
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

  process.exit(
    m1.violations.length +
      m2.violations.length +
      m3.violations.length +
      m4.violations.length +
      m5.violations.length +
      m6.violations.length +
      m7.violations.length +
      m8.violations.length +
      m9.violations.length >
      0
      ? 1
      : 0
  );
}

main();
