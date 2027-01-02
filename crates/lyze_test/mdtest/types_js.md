# Type Inference & Checking (JS)

## Primitives and literal widening

```js
export const c = 42; // revealed: 42
export let l = 42; // revealed: 42
export const s = "hello"; // revealed: "hello"
export let ls = "hello"; // revealed: "hello"
export const b = true; // revealed: true
export let lb = true; // revealed: true
export const obj = { k: 1 }; // revealed: { k: number }
export const arr = [1, 2]; // revealed: number[]
```

## Higher-order callbacks and promises

```js
export const doubled = [1, 2, 3].map((x) => x + 1); // revealed: number[]
export const filtered = [1, 2, 3].filter((x) => x > 1); // revealed: number[]
export const formatted = Promise.resolve(42).then((n) => n.toFixed()); // revealed: Promise<string>
```

## Control-flow narrowing

```js
export function narrowTypeof() {
  const v = Math.random() > 0.5 ? "hi" : 42;
  if (typeof v === "string") {
    v; // revealed: "hi"
  }
}

export function narrowEquality() {
  const s = localStorage.getItem("k");
  if (s != null) {
    s; // revealed: string
  }
}

export function narrowTruthy() {
  const el = document.querySelector("input");
  if (el) {
    const v = el.value; // revealed: string
    return v;
  }
  return "";
}

export function narrowEarlyReturn() {
  const el = document.querySelector("input");
  if (!el) return "";
  return el.value; // revealed: string
}

export function narrowDiscriminated() {
  const r =
    Math.random() > 0.5
      ? { kind: "ok", data: 1 }
      : { kind: "err", msg: "boom" };
  if (r.kind === "ok") {
    const d = r.data;
    return d;
  }
  switch (r.kind) {
    case "err": {
      const m = r.msg;
      return m;
    }
  }
  return 0;
}

export function narrowIn(x) {
  if ("length" in x) {
    return x.length;
  }
  return 0;
}

export function narrowArray() {
  const x = Math.random() > 0.5 ? [1, 2] : "hi";
  if (Array.isArray(x)) {
    x; // revealed: number[]
  }
}
```

## Closure narrowing const vs let

```js
const a = localStorage.getItem("a");
let b = localStorage.getItem("b");
let c = localStorage.getItem("c");
if (a && b && c) {
  const f = () => {
    const va = a.length; // revealed: number (>= 0, int)
    const vb = b.length; // revealed: number (>= 0, int)
    const vc = c.length; // error[nullable-access]: null
    return va + vb + vc;
  };
  f();
}
if (Math.random() > 0.5) {
  c = null;
}
```

## Local object and array mutation

```js
const o = {};
o.a = 1;
o.b = "hi";
const a = [];
a.push("x");
export { o, a };
```

## Classes constructor methods new and instanceof

```js
export class Counter {
  step = 1;
  constructor(start) {
    this.count = start;
  }
  value() {
    return this.step;
  }
}
export const c = new Counter(0); // revealed: Counter
export const s = c.value(); // revealed: number
export function check(x) {
  if (x instanceof Counter) {
    return x.step;
  }
  return 0;
}
```

## Destructuring defaults and optional chaining

```js
const src = { a: Math.random() > 0.5 ? 1 : undefined };
export const { a = 0 } = src; // revealed: number
const el = document.querySelector("input");
export const v = el?.value; // revealed: string | undefined
```

## Property not found

```js
const o = { a: 1 };
o.missing; // error[property-not-found]: missing
```

## Not callable

```js
const x = 42;
x(); // error[not-callable]: not callable
```

## Wrong arity

```js path=default.js
function f(a, b) { // warning[cannot-infer-type]: parameter `b`
  return a + b;
}
f(1);
f(1, 2, 3);

/**
 * @param {number} a
 * @param {number} b
 */
function typed(a, b) {
  return a + b;
}
typed(1); // error[wrong-arity]: argument
typed(1, 2, 3); // error[wrong-arity]: argument
typed(1, 2);
```

```js strict path=strict.js
function f(a, b) {
  return a + b;
}
f(1); // error[wrong-arity]: argument
f(1, 2);
```

## Type mismatch

```js
Math.abs("nope"); // error[type-mismatch]: number
```

## Nullable access

```js
const el = document.querySelector("a");
el.href; // error[nullable-access]: null
```

## Floating promise

```js
fetch("/api"); // warning[floating-promise]: Promise
```

## Impossible comparison and typeof typo

```js
const n = 1;
n === "1"; // warning[impossible-comparison]: no overlap
typeof n === "strng"; // warning[impossible-comparison]: typeof
```

## Strict mode unknown parameter

```js strict
export function f(x) {
  return x.foo; // error[property-not-found]: unknown
}
```
