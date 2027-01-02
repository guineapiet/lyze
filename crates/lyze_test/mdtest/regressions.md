# Red-Team Regression Suite

## Finally block checked when try and catch return

```js path=bad.js
export function bad() {
  try {
    return 1;
  } catch {
    return 2;
  } finally {
    const o = { a: 1 };
    o.missing; // error[property-not-found]: missing
  }
}
```

```js path=good.js
export function good() {
  try {
    return 1;
  } catch {
    return 2;
  } finally {
    const o = { a: 1 };
    console.log(o.a);
  }
}
```

## Loop diagnostic emitted once

```js path=while_loop.js
while (Math.random() > 0.5) {
  const o = { a: 1 };
  o.missing; // error[property-not-found]: missing
}
```

```js path=for_loop.js
for (let i = 0; i < 3; i++) {
  const o = { a: 1 };
  o.missing; // error[property-not-found]: missing
}
```

## Try reassignment visible in catch

```js
export function f() {
  let x = 1;
  try {
    x = "boom";
    throw new Error("fail");
  } catch {
    x; // revealed: 1 | "boom"
  }
}
```

## While true break preserves reassignment

```js
let v = 1;
while (true) {
  v = "hello";
  break;
}
v; // revealed: "hello"

export function loopBreak(flag) {
  let s = "init";
  while (flag) {
    s = "changed";
    break;
  }
  return s;
}
```

## Switch fallthrough carries mutations

```js
export function handle(k) {
  let x = 1;
  switch (k) {
    case 1:
      x = "one";
    case 2:
      return x;
    default:
      return x;
  }
}
```

## Closure capture over branch-reassigned let in both orders

```js path=str_then_null.js
let x = "hi";
if (Math.random() > 0.5) {
  x = null;
}
const f = () => x.length; // error[nullable-access]: null
f();
```

```js path=null_then_str.js
let y = null;
if (Math.random() > 0.5) {
  y = "hi";
}
const g = () => y.length; // error[nullable-access]: null
g();
```

## Unreassigned param preserves narrowing in closures

```js
/**
 * @param {string | null} s
 */
export function useParam(s) {
  if (!s) return 0;
  const f = () => s.length;
  return f();
}
```

## Loose equality vs strict equality

```js
export const a = 1 == "1";
export const b = true == 1;
export const c = 1 === "1"; // warning[impossible-comparison]: no overlap
```

## Loose null equality narrows precisely

```js
export function checkNull() {
  const x = Math.random() > 0.5 ? "hi" : null;
  if (x == null) {
    x; // revealed: null
  }
}
```

## Binary operator result types

```js
const tag = Math.random() > 0.5 ? "a" : "b";
export const strAdd = tag + 1; // revealed: string
export const bigAdd = 1n + 2n; // revealed: 3n
export const numBool = 1 + true; // revealed: number
```

## Array rest destructuring

```js
export const [head, ...tail] = [1, 2, 3];
export const tailLen = tail.length; // revealed: number (>= 0, int)
export const tailRef = tail; // revealed: number[]
```

## JSDoc rest parameter

```js
/**
 * @param {...number} nums
 */
export function sum(...nums) {
  return nums.length;
}
sum(1, 2, 3);
sum("bad"); // error[type-mismatch]: number
```

## Optional and default params accept undefined

```js
/**
 * @param {string} name
 * @param {string} [greeting]
 */
export function greet(name, greeting = "hello") {
  return greeting + " " + name;
}
greet("world", undefined);
```

## Class statics getters and method JSDoc

```js
export class Animal {
  static count = 0;
  static create() {
    return new Animal();
  }
}
export const a = Animal.create(); // revealed: Animal

export class Foo {
  get val() {
    return 42;
  }
}
export const fooVal = new Foo().val; // revealed: number

export class Greeter {
  /**
   * @param {string} msg
   */
  hi(msg) {
    return msg;
  }
}
new Greeter().hi("ok");
new Greeter().hi(123); // error[type-mismatch]: string
```

## Async function returns Promise annotation

```js path=good.js
/**
 * @returns {Promise<number>}
 */
export async function ok() {
  return 1;
}
```

```js path=bad.js
/**
 * @returns {Promise<number>}
 */
export async function fail() {
  return "bad"; // error[type-mismatch]: number
}
```

## Multiline JSDoc object param

```js
/**
 * @param {{
 * a: number
 * }} opts
 */
export function takeOpts(opts) {
  return opts.a;
}
takeOpts({ a: 1 });
takeOpts({ a: "bad" }); // error[type-mismatch]: number
```

## Computed object keys

```js
const k = "foo";
const o = { [k]: 42 };
export const v = o.foo; // revealed: number
```

## Forward export without false TDZ

```js
export { lateExport };
const lateExport = 42;
```

## JSDoc-only import is not unused

```js path=types.d.ts
export interface User {
  id: number;
}
```

```js path=main.js
import { User } from "./types.js";
/** @type {User} */
export const u = { id: 1 };
```

## Named function and class expressions are not unused

```js
export const fn = function helper(n) { // warning[cannot-infer-type]: parameter
  return n + 1;
};
export const Cls = class Inner {
  value() {
    return 1;
  }
};
```

## For-of TDZ violation

```js
for (const x of x) { // error[tdz-violation]: Cannot access `x` before initialization
  console.log(x);
}
```

## Unreachable code after try return with finally

```js
export function run() {
  try {
    return 1;
  } finally {
    console.log("ok");
  }
  console.log("dead"); // warning[unreachable-code]: Unreachable code
}
```

## Export star resolves sibling dts

```ts path=only_dts.d.ts
export declare const version: string;
```

```js path=index.js
export * from "./only_dts.js";
```

## Node builtin import resolves cleanly

```js
import fs from "node:fs";
export const exists = fs.existsSync("./index.js");
```

## Common stdlib and DOM patterns pass cleanly

```js
export const parts = "a,b,c".split(/,/);
export const replaced = "abc".replace(/a/g, (m) => m.toUpperCase());
export const flattened = [[1], [2]].flat();
export const sorted = [3, 1, 2].toSorted();
const m = new Map();
m.set("k", 1);
export const entries = m.entries();
export const color = document.querySelector(".foo")?.style.color;
const el = document.querySelector("button");
if (el) {
  el.addEventListener("click", (e) => {
    console.log(e.clientX);
  });
}
```

## Optional chain vs parenthesized optional chain

```js path=ok.js
export const color = document.querySelector(".foo")?.style.color; // revealed: string | undefined
```

```js path=bad.js
export const color = (document.querySelector(".foo")?.style).color; // error[nullable-access]: undefined
```
