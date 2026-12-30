# Cross-File JavaScript Module Tests

## Named, default, and namespace imports

```js path=math.js
export const PI = 3.14;
export function add(a = 0, b = 0) {
  return a + b;
}
export default function double(n = 0) {
  return n * 2;
}
```

```js path=main.js
import double, { add, PI } from "./math.js";
import * as math from "./math.js";

export const sum = add(1, 2); // revealed: 3
export const doubled = double(4); // revealed: 8
export const pi = PI; // revealed: 3.14
export const nsSum = math.add(3, 4); // revealed: 7
```

## Re-exports (named and star)

```js path=base.js
export const answer = 42;
export function label(x = "ok") {
  return x;
}
```

```js path=barrel.js
export { answer as life } from "./base.js";
export * from "./base.js";
```

```js path=consumer.js
import { life, label } from "./barrel.js";

export const n = life; // revealed: 42
export const s = label("hi"); // revealed: "hi"
```

## Cross-file type mismatch and wrong arity

```js path=api.js
/** @param {number} [n] */
export function takeNum(n = 0) {
  return n + 1;
}
```

```js path=caller.js
import { takeNum } from "./api.js";

export const badType = takeNum("nope"); // error[type-mismatch]: not assignable
export const badArity = takeNum(1, 2); // error[wrong-arity]: Expected
```

## Circular ESM imports converge

```js path=a.js
import { b } from "./b.js";
export const a = 1;
export function getB() {
  return b;
}
```

```js path=b.js
import { a } from "./a.js";
export const b = "hi";
export function getA() {
  return a;
}
```

## Unresolved import and unresolved export

```js path=existing.js
export const ok = 1;
```

```js path=broken.js
import { nope } from "./missing.js"; // error[unresolved-import]: Cannot resolve module
import { missingName } from "./existing.js"; // error[unresolved-export]: has no exported member

export const used = nope + missingName;
```
