const f64Buf = new ArrayBuffer(8);
const f64View = new DataView(f64Buf);

function bitsHexToF64(hex) {
  const hi = parseInt(hex.slice(0, 8), 16) >>> 0;
  const lo = parseInt(hex.slice(8, 16), 16) >>> 0;
  f64View.setUint32(0, hi, false);
  f64View.setUint32(4, lo, false);
  return f64View.getFloat64(0, false);
}

function f64InInterval(val, iv) {
  const lo =
    iv.lo.kind === "NegInf"
      ? -Infinity
      : iv.lo.kind === "PosInf"
        ? Infinity
        : bitsHexToF64(iv.lo.val);
  const hi =
    iv.hi.kind === "NegInf"
      ? -Infinity
      : iv.hi.kind === "PosInf"
        ? Infinity
        : bitsHexToF64(iv.hi.val);
  const loOk = iv.lo_inc ? val >= lo : val > lo;
  const hiOk = iv.hi_inc ? val <= hi : val < hi;
  return loOk && hiOk;
}

function bigIntInInterval(val, iv) {
  if (iv.lo !== null && val < BigInt(iv.lo)) return false;
  if (iv.hi !== null && val > BigInt(iv.hi)) return false;
  return true;
}

function lookupOwnOrProtoDataProp(obj, propName) {
  let cur = obj;
  let depth = 0;
  while (cur !== null && cur !== undefined && depth < 16) {
    const desc = Reflect.getOwnPropertyDescriptor(cur, propName);
    if (desc !== undefined) {
      if ("value" in desc) {
        return { found: true, value: desc.value };
      }
      return { found: false, isAccessor: true };
    }
    cur = Reflect.getPrototypeOf(cur);
    depth += 1;
  }
  return { found: false, isAccessor: false };
}

function formatVal(val) {
  try {
    if (typeof val === "number") {
      if (Object.is(val, -0)) return "-0";
      return String(val);
    }
    if (typeof val === "bigint") return `${val}n`;
    if (typeof val === "symbol") return val.toString();
    if (typeof val === "string") return JSON.stringify(val.slice(0, 64));
    if (val === null) return "null";
    if (val === undefined) return "undefined";
    return typeof val;
  } catch {
    return typeof val;
  }
}

function initState() {
  if (!globalThis.__lyzeManifests) {
    globalThis.__lyzeManifests = new Map();
  }
  if (!globalThis.__lyzeStats) {
    globalThis.__lyzeStats = {
      checked: 0,
      violations: [],
      unreachableHit: [],
    };
  }
}

function checkType(manifest, tyId, val, seen, depth) {
  if (depth > 8) return { ok: true };
  const desc = manifest.types[tyId];
  if (!desc) return { ok: true };

  switch (desc.kind) {
    case "Unknown":
    case "Any":
    case "Dynamic":
    case "Error":
    case "Void":
      return { ok: true };
    case "Never":
      return { ok: false, reason: `expected never, got ${formatVal(val)}` };
    case "Number":
      return typeof val === "number"
        ? { ok: true }
        : { ok: false, reason: `expected number, got ${formatVal(val)}` };
    case "String":
      return typeof val === "string"
        ? { ok: true }
        : { ok: false, reason: `expected string, got ${formatVal(val)}` };
    case "Boolean":
      return typeof val === "boolean"
        ? { ok: true }
        : { ok: false, reason: `expected boolean, got ${formatVal(val)}` };
    case "BigInt":
      return typeof val === "bigint"
        ? { ok: true }
        : { ok: false, reason: `expected bigint, got ${formatVal(val)}` };
    case "Symbol":
      return typeof val === "symbol"
        ? { ok: true }
        : { ok: false, reason: `expected symbol, got ${formatVal(val)}` };
    case "Null":
      return val === null
        ? { ok: true }
        : { ok: false, reason: `expected null, got ${formatVal(val)}` };
    case "Undefined":
      return val === undefined
        ? { ok: true }
        : { ok: false, reason: `expected undefined, got ${formatVal(val)}` };
    case "NumberLit": {
      if (typeof val !== "number") {
        return { ok: false, reason: `expected number literal, got ${formatVal(val)}` };
      }
      if (desc.is_nan) {
        return Number.isNaN(val)
          ? { ok: true }
          : { ok: false, reason: `expected NaN, got ${formatVal(val)}` };
      }
      if (desc.is_neg_zero) {
        return Object.is(val, -0)
          ? { ok: true }
          : { ok: false, reason: `expected -0, got ${formatVal(val)}` };
      }
      const expected = bitsHexToF64(desc.bits_hex);
      if (Object.is(expected, 0)) {
        return Object.is(val, +0)
          ? { ok: true }
          : { ok: false, reason: `expected +0, got ${formatVal(val)}` };
      }
      return Object.is(val, expected)
        ? { ok: true }
        : { ok: false, reason: `expected ${expected}, got ${formatVal(val)}` };
    }
    case "StringLit":
      return val === desc.value
        ? { ok: true }
        : { ok: false, reason: `expected ${JSON.stringify(desc.value)}, got ${formatVal(val)}` };
    case "BoolLit":
      return val === desc.value
        ? { ok: true }
        : { ok: false, reason: `expected ${desc.value}, got ${formatVal(val)}` };
    case "RefinedNumber": {
      if (typeof val !== "number") {
        return { ok: false, reason: `expected refined number, got ${formatVal(val)}` };
      }
      if (Number.isNaN(val)) {
        return desc.nan_allowed
          ? { ok: true }
          : { ok: false, reason: `unexpected NaN` };
      }
      if (Object.is(val, -0) && !desc.neg_zero) {
        return { ok: false, reason: `unexpected -0` };
      }
      if (Object.is(val, +0) && !desc.pos_zero) {
        return { ok: false, reason: `unexpected +0` };
      }
      if (desc.is_int && !Number.isInteger(val)) {
        return { ok: false, reason: `expected integer, got ${formatVal(val)}` };
      }
      if (desc.intervals.length > 0 && !desc.intervals.some((iv) => f64InInterval(val, iv))) {
        return { ok: false, reason: `number ${formatVal(val)} outside domain intervals` };
      }
      return { ok: true };
    }
    case "RefinedBigInt": {
      if (typeof val !== "bigint") {
        return { ok: false, reason: `expected refined bigint, got ${formatVal(val)}` };
      }
      if (desc.intervals.length > 0 && !desc.intervals.some((iv) => bigIntInInterval(val, iv))) {
        return { ok: false, reason: `bigint ${formatVal(val)} outside domain intervals` };
      }
      return { ok: true };
    }
    case "RefinedString": {
      if (typeof val !== "string") {
        return { ok: false, reason: `expected refined string, got ${formatVal(val)}` };
      }
      if (desc.len && desc.len.intervals.length > 0) {
        const len = val.length;
        if (!desc.len.intervals.some((iv) => f64InInterval(len, iv))) {
          return { ok: false, reason: `string length ${len} outside domain` };
        }
      }
      if (desc.prefix && !val.startsWith(desc.prefix)) {
        return { ok: false, reason: `string ${formatVal(val)} missing prefix ${JSON.stringify(desc.prefix)}` };
      }
      if (desc.suffix && !val.endsWith(desc.suffix)) {
        return { ok: false, reason: `string ${formatVal(val)} missing suffix ${JSON.stringify(desc.suffix)}` };
      }
      for (const sub of desc.contains) {
        if (!val.includes(sub)) {
          return { ok: false, reason: `string ${formatVal(val)} missing substring ${JSON.stringify(sub)}` };
        }
      }
      for (const lit of desc.excludes_lit) {
        if (val === lit) {
          return { ok: false, reason: `string ${formatVal(val)} matched excluded literal` };
        }
      }
      for (const sub of desc.excludes_sub) {
        if (val.includes(sub)) {
          return { ok: false, reason: `string ${formatVal(val)} contained excluded substring ${JSON.stringify(sub)}` };
        }
      }
      return { ok: true };
    }
    case "Union": {
      for (const m of desc.members) {
        if (checkType(manifest, m, val, seen, depth + 1).ok) {
          return { ok: true };
        }
      }
      return { ok: false, reason: `value ${formatVal(val)} matched no union member` };
    }
    case "Array": {
      if (!Array.isArray(val)) {
        return { ok: false, reason: `expected Array, got ${formatVal(val)}` };
      }
      const limit = Math.min(val.length, 16);
      for (let i = 0; i < limit; i++) {
        const d = Reflect.getOwnPropertyDescriptor(val, i);
        if (d && "value" in d) {
          const r = checkType(manifest, desc.elem, d.value, seen, depth + 1);
          if (!r.ok) return { ok: false, reason: `array[${i}]: ${r.reason}` };
        }
      }
      return { ok: true };
    }
    case "Tuple": {
      if (!Array.isArray(val)) {
        return { ok: false, reason: `expected Tuple Array, got ${formatVal(val)}` };
      }
      for (let i = 0; i < desc.elems.length; i++) {
        const d = Reflect.getOwnPropertyDescriptor(val, i);
        if (d && "value" in d) {
          const r = checkType(manifest, desc.elems[i], d.value, seen, depth + 1);
          if (!r.ok) return { ok: false, reason: `tuple[${i}]: ${r.reason}` };
        }
      }
      return { ok: true };
    }
    case "Promise":
      return { ok: true };
    case "Map":
      return val instanceof Map
        ? { ok: true }
        : { ok: false, reason: `expected Map, got ${formatVal(val)}` };
    case "Set":
      return val instanceof Set
        ? { ok: true }
        : { ok: false, reason: `expected Set, got ${formatVal(val)}` };
    case "Callable":
      return typeof val === "function"
        ? { ok: true }
        : { ok: false, reason: `expected function, got ${formatVal(val)}` };
    case "Object": {
      if (val === null || (typeof val !== "object" && typeof val !== "function")) {
        return { ok: false, reason: `expected object, got ${formatVal(val)}` };
      }
      if (desc.null_proto && Reflect.getPrototypeOf(val) !== null) {
        return { ok: false, reason: `expected null-prototype object` };
      }
      if (desc.frozen && !Object.isFrozen(val)) {
        return { ok: false, reason: `expected frozen object` };
      }
      let seenSet = seen.get(val);
      if (!seenSet) {
        seenSet = new Set();
        seen.set(val, seenSet);
      }
      if (seenSet.has(tyId)) return { ok: true };
      seenSet.add(tyId);

      for (const prop of desc.props) {
        const lookup = lookupOwnOrProtoDataProp(val, prop.name);
        if (lookup.found) {
          const r = checkType(manifest, prop.ty, lookup.value, seen, depth + 1);
          if (!r.ok) {
            return { ok: false, reason: `prop .${prop.name}: ${r.reason}` };
          }
        }
      }
      return { ok: true };
    }
    default:
      return { ok: true };
  }
}

function recordViolation(unitId, exprId, tyId, reason) {
  globalThis.__lyzeStats.violations.push({
    unitId,
    exprId,
    tyId,
    reason,
  });
}

function checkWithPromise(manifest, unitId, exprId, tyId, val) {
  const desc = manifest.types[tyId];
  if (desc && desc.kind === "Promise" && val instanceof Promise) {
    val.then(
      (resolved) => {
        globalThis.__lyzeStats.checked += 1;
        const r = checkType(manifest, desc.inner, resolved, new WeakMap(), 0);
        if (!r.ok) {
          recordViolation(unitId, exprId, desc.inner, `Promise resolved: ${r.reason}`);
        }
      },
      () => {},
    );
    return;
  }
  if (desc && desc.kind === "Union" && val instanceof Promise) {
    const pMember = desc.members.find((m) => manifest.types[m]?.kind === "Promise");
    if (pMember !== undefined) {
      const inner = manifest.types[pMember].inner;
      val.then(
        (resolved) => {
          globalThis.__lyzeStats.checked += 1;
          const r = checkType(manifest, inner, resolved, new WeakMap(), 0);
          if (!r.ok) {
            recordViolation(unitId, exprId, inner, `Promise resolved: ${r.reason}`);
          }
        },
        () => {},
      );
    }
  }
}

globalThis.__lyzeLoadManifest = function loadManifest(manifest) {
  initState();
  globalThis.__lyzeManifests.set(manifest.unit_id, manifest);
};

globalThis.__lyzeW = function lyzeW(unitId, exprId, val) {
  initState();
  const manifest = globalThis.__lyzeManifests.get(unitId);
  if (!manifest) return val;
  const tyId = manifest.expr_types[exprId];
  if (tyId === undefined) return val;
  globalThis.__lyzeStats.checked += 1;
  const r = checkType(manifest, tyId, val, new WeakMap(), 0);
  if (!r.ok) {
    recordViolation(unitId, exprId, tyId, r.reason);
  }
  checkWithPromise(manifest, unitId, exprId, tyId, val);
  return val;
};

globalThis.__lyzeUnreachable = function lyzeUnreachable(unitId, idx) {
  initState();
  globalThis.__lyzeStats.unreachableHit.push({ unitId, idx });
};

initState();
