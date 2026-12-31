const VALUES = [
  { name: "pos0", js: "0", cat: "num", val: 0 },
  { name: "neg0", js: "-0", cat: "num", val: -0 },
  { name: "one", js: "1", cat: "num", val: 1 },
  { name: "neg1", js: "-1", cat: "num", val: -1 },
  { name: "fortytwo", js: "42", cat: "num", val: 42 },
  { name: "frac", js: "3.5", cat: "num", val: 3.5 },
  { name: "big_num", js: "1e21", cat: "num", val: 1e21 },
  { name: "huge_num", js: "1e308", cat: "num", val: 1e308 },
  { name: "inf", js: "Infinity", cat: "num", val: Infinity },
  { name: "neg_inf", js: "-Infinity", cat: "num", val: -Infinity },
  { name: "nan", js: "NaN", cat: "num", val: NaN },
  { name: "bi0", js: "0n", cat: "bigint", val: 0n },
  { name: "bi1", js: "1n", cat: "bigint", val: 1n },
  { name: "bi_neg1", js: "-1n", cat: "bigint", val: -1n },
  { name: "bi127", js: "127n", cat: "bigint", val: 127n },
  { name: "s_empty", js: '""', cat: "str", val: "" },
  { name: "s_zero", js: '"0"', cat: "str", val: "0" },
  { name: "s_00", js: '"00"', cat: "str", val: "00" },
  { name: "s_42", js: '"42"', cat: "str", val: "42" },
  { name: "s_abc", js: '"abc"', cat: "str", val: "abc" },
  { name: "s_true", js: '"true"', cat: "str", val: "true" },
  { name: "b_true", js: "true", cat: "bool", val: true },
  { name: "b_false", js: "false", cat: "bool", val: false },
  { name: "null_v", js: "null", cat: "null", val: null },
  { name: "undef_v", js: "undefined", cat: "undef", val: undefined },
  { name: "sym", js: 'Symbol("s")', cat: "sym", val: Symbol("s") },
  { name: "obj_empty", js: "{}", cat: "obj", val: {} },
  { name: "obj_a", js: "{ a: 1 }", cat: "obj", val: { a: 1 } },
  { name: "null_proto", js: "Object.create(null)", cat: "null_proto", val: Object.create(null) },
  { name: "arr_empty", js: "[]", cat: "arr", val: [] },
  { name: "arr_1", js: "[1]", cat: "arr", val: [1] },
  { name: "arr_12", js: "[1, 2]", cat: "arr", val: [1, 2] },
  { name: "fn", js: "() => 1", cat: "fn", val: () => 1 },
  { name: "date0", js: "new Date(0)", cat: "obj", val: new Date(0) },
  { name: "regex", js: "/a/", cat: "obj", val: /a/ },
  { name: "u8", js: "new Uint8Array([1, 2])", cat: "obj", val: new Uint8Array([1, 2]) },
  { name: "val_of", js: "({ valueOf() { return 7; } })", cat: "obj", val: { valueOf() { return 7; } } },
  { name: "to_str", js: '({ toString() { return "hi"; } })', cat: "obj", val: { toString() { return "hi"; } } },
  { name: "to_prim_bi", js: "({ [Symbol.toPrimitive]() { return 5n; } })", cat: "obj", val: { [Symbol.toPrimitive]() { return 5n; } } },
  { name: "to_prim_err", js: '({ [Symbol.toPrimitive]() { throw new RangeError("boom"); } })', cat: "obj", val: { [Symbol.toPrimitive]() { throw new RangeError("boom"); } } },
];

const UNARY_OPS = [
  ["+", (x) => +x],
  ["-", (x) => -x],
  ["~", (x) => ~x],
  ["!", (x) => !x],
  ["typeof", (x) => typeof x],
  ["void", (x) => void x],
  ["Boolean", (x) => Boolean(x)],
  ["String", (x) => String(x)],
  ["template", (x) => `${x}`],
];

const BINARY_OPS = [
  ["+", (a, b) => a + b],
  ["-", (a, b) => a - b],
  ["*", (a, b) => a * b],
  ["/", (a, b) => a / b],
  ["%", (a, b) => a % b],
  ["**", (a, b) => a ** b],
  ["&", (a, b) => a & b],
  ["|", (a, b) => a | b],
  ["^", (a, b) => a ^ b],
  ["<<", (a, b) => a << b],
  [">>", (a, b) => a >> b],
  [">>>", (a, b) => a >>> b],
  ["<", (a, b) => a < b],
  ["<=", (a, b) => a <= b],
  [">", (a, b) => a > b],
  [">=", (a, b) => a >= b],
  ["==", (a, b) => a == b],
  ["!=", (a, b) => a != b],
  ["===", (a, b) => a === b],
  ["!==", (a, b) => a !== b],
  ["&&", (a, b) => a && b],
  ["||", (a, b) => a || b],
  ["??", (a, b) => a ?? b],
  ["in", (a, b) => a in b],
  ["instanceof", (a, b) => a instanceof b],
];

function tagValue(v) {
  if (v === null) return { t: "null", v: "null" };
  const ty = typeof v;
  if (ty === "number") {
    if (Number.isNaN(v)) return { t: "number", v: "NaN" };
    if (Object.is(v, -0)) return { t: "number", v: "-0" };
    return { t: "number", v: String(v) };
  }
  if (ty === "bigint") return { t: "bigint", v: String(v) };
  if (ty === "string") return { t: "string", v: v.length <= 24 ? v : v.slice(0, 24) };
  if (ty === "boolean") return { t: "boolean", v: v ? "true" : "false" };
  if (ty === "undefined") return { t: "undefined", v: "undefined" };
  if (ty === "symbol") return { t: "symbol", v: "sym" };
  if (ty === "function") return { t: "function", v: "fn" };
  return { t: "object", v: Array.isArray(v) ? "arr" : "obj" };
}

const header = {
  values: VALUES.map((v) => ({ name: v.name, js: v.js, cat: v.cat })),
  unaryOps: UNARY_OPS.map(([op]) => op),
  binaryOps: BINARY_OPS.map(([op]) => op),
};

const unary = [];
for (const [op, fn] of UNARY_OPS) {
  const row = [];
  for (let i = 0; i < VALUES.length; i++) {
    try {
      row.push(tagValue(fn(VALUES[i].val)));
    } catch (e) {
      row.push({ e: e && e.name ? e.name : "Error" });
    }
  }
  unary.push(row);
}

const binary = [];
for (const [op, fn] of BINARY_OPS) {
  const mat = [];
  for (let i = 0; i < VALUES.length; i++) {
    const row = [];
    for (let j = 0; j < VALUES.length; j++) {
      try {
        row.push(tagValue(fn(VALUES[i].val, VALUES[j].val)));
      } catch (e) {
        row.push({ e: e && e.name ? e.name : "Error" });
      }
    }
    mat.push(row);
  }
  binary.push(mat);
}

process.stdout.write(JSON.stringify({ header, unary, binary }));
