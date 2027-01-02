# Type-Flow & Refinement Showcases (Slices 1-4)

## Slice 1 — Dual-view flow, predicate alias, and sync callbacks

```js
let label = null;
label = "ratio";
label.length;

function check(x, y) {
  const ok = typeof x === "string" && y !== null;
  if (ok) {
    const xl = x.length; // revealed: number (>= 0, int)
    return xl;
  }
  return 0;
}

const items = ["a", "b"];
let prefix = "id_";
const ids = items.map((s) => prefix.toUpperCase() + s);
prefix = null;
export { check, ids };
```

## Slice 2 — Number intervals, NaN provenance, and template strings

```js
const r = Math.random(); // revealed: number ([0, 1))
const roll = Math.floor(Math.random() * 10); // revealed: number ([0, 9], int)

function buildUrl(slug) {
  if (typeof slug !== "string") return "";
  const url = `https://cdn.example.com/u/${slug}.json`; // revealed: `https://cdn.example.com/u/${string}.json`
  return url;
}

export { r, roll, buildUrl };
```

## Slice 3 — Polymorphic add, divide, and 3-state throws

```js
export const add = (
  a, // warning[cannot-infer-type]: parameter `a`
  b, // warning[cannot-infer-type]: parameter `b`
) => a + b;
export const a1 = add(Math.random(), 5); // revealed: number ([5, 6))
export const a2 = add("id_", 42); // revealed: "id_42"
add(10n, 1); // error[always-throws]: TypeError

export function divide(a, b) {
  if (typeof a !== "number" || typeof b !== "number") throw new TypeError("nums");
  if (b === 0) throw new RangeError("b cannot be 0");
  return a / b;
}

export const ok = divide(10, 2); // revealed: 5
divide(10, 0); // error[always-throws]: RangeError
```

## Slice 4 — Temporal closures, Object.freeze, and Class #state typestate

```js
let db = null;
db = { close() {} };
window.addEventListener("unload", () => db.close());

let tok = "ok";
setTimeout(() => tok.trim(), 0); // error[nullable-access]: null
tok = null;

const cfg = { a: 1 };
Object.freeze(cfg);
cfg.a = 2; // error[always-throws]: frozen object

class Session {
  #state = "closed";
  send(msg) {
    if (this.#state !== "open") throw new Error("Session closed");
    return msg.length;
  }
}
const s = new Session();
s.send("hi"); // error[always-throws]: Error
```

## HTML script with value refinement

```html
<input id="shares" type="number" value="4">
<script type="module">
  const sharesEl = document.querySelector("input");
  if (sharesEl) {
    const label = sharesEl.value.trim();
    const n = Number(label);
    if (Number.isInteger(n) && n >= 1) {
      n; // revealed: number (>= 1, int)
    }
  }
</script>
```

## Wave B — Conditional `#state`, Map.delete aliasing, inline freeze/reduce, temporal heap invalidation, contextual tuple

```js
class Session {
  #state = "closed";
  maybeOpen(cond) {
    if (cond) {
      this.#state = "open";
    }
  }
  send(msg) {
    if (this.#state !== "open") throw new Error("closed");
    return msg;
  }
}

const s1 = new Session();
s1.maybeOpen(true);
s1.send("ok");

const s2 = new Session();
s2.maybeOpen(Math.random() > 0.5);
s2.send("maybe"); // warning[may-throw]: Error

const m = new Map();
const k = "a";
m.set(k, "hello");
m.delete("a");
m.get(k).toUpperCase();

const o1 = Object.freeze({ x: 1 });
o1.x = 2; // error[always-throws]: frozen object

const a2 = Object.freeze([1]);
a2.push(2); // error[always-throws]: frozen object

[].reduce((a, b) => a + b); // error[always-throws]: empty array

/** @returns {[{id: number}, null] | [null, {msg: string}]} */
function getRes() {
  return [{ id: 1 }, null];
}
const [resData, resErr] = getRes();
if (resErr === null) {
  resData.id; // revealed: 1
}
export { getRes };
```

## Wave B — Map.delete aliasing in strict mode

```js strict
const m = new Map();
const k = "a";
m.set(k, "hello");
m.delete("a");
m.get(k).toUpperCase(); // error[nullable-access]: undefined
```

## Wave B — Cross-module class `#private` typestate

```js path=session.js
export class Session {
  #state = "closed";
  send(msg) {
    if (this.#state !== "open") throw new Error("closed");
    return msg;
  }
}
```

```js path=main.js
import { Session } from "./session.js";
const s = new Session();
s.send("before open"); // error[always-throws]: Error
```

## MayThrow warnings at top-level, wrappers, and entrypoint callbacks

```js
function div(a, b) {
  if (b === 0) throw new RangeError("b cannot be 0");
  return a / b;
}

function wrapper(a, b) {
  return div(a, b);
}

const y = Math.random() - 0.5;
const x = div(1, y); // warning[may-throw]: RangeError

const y2 = Math.random() + 0.5;
div(1, y2);

if (y !== 0) {
  div(1, y);
}

try {
  div(1, y);
} catch (e) {
  e;
}

wrapper(1, y); // warning[may-throw]: RangeError

setTimeout(() => {
  div(1, y); // warning[may-throw]: RangeError
}, 0);
```

## Builtin sync throws and 2-channel Promise rejections

```js
await fetch("/api"); // warning[may-throw]: AbortError | NotAllowedError | TypeError
await fetch("/api").catch(() => null);

try {
  const res = await fetch("/api");
  console.log(res.status);
} catch (e) {
  const caught = e; // revealed: TypeError | AbortError | NotAllowedError
  if (e instanceof DOMException) {
    console.log(e.message, caught);
  }
}

async function getData() {
  const res = await fetch("/api");
  return res.json();
}
await getData(); // warning[may-throw]: AbortError | NotAllowedError | SyntaxError | TypeError

function parseRaw(raw) {
  JSON.parse(raw);
  try {
    JSON.parse(raw);
  } catch (e) {
    const err = e; // revealed: SyntaxError
    console.log(err.message);
  }
}
parseRaw("{}"); // warning[may-throw]: SyntaxError
```

## AbortSignal reason tracking and fetch rejection refinement

```js
const res = await fetch("https://google.com", { signal: AbortSignal.timeout(5000) }); // warning[may-throw]: NotAllowedError | TimeoutError | TypeError
console.log(res.status);

const sig = AbortSignal.timeout(5000);
await fetch("https://google.com", { signal: sig }); // warning[may-throw]: NotAllowedError | TimeoutError | TypeError

const combined = AbortSignal.any([new AbortController().signal, AbortSignal.timeout(5000)]);
await fetch("https://google.com", { signal: combined }); // warning[may-throw]: AbortError | NotAllowedError | TimeoutError | TypeError

try {
  await fetch("https://google.com", { signal: AbortSignal.timeout(5000) });
} catch (e) {
  if (e.name === "TimeoutError") {
    const te = e; // revealed: TimeoutError
    console.log(te.message);
  }
}
```
