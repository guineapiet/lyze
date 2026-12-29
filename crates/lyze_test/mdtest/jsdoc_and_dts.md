# JSDoc Annotations & `.d.ts` Declaration Loader

## JSDoc @param and @returns

```js
/**
 * @param {number} a
 * @param {number} b
 * @returns {string}
 */
export function formatSum(a, b) {
  return (a + b).toString();
}

export const ok = formatSum(1, 2); // revealed: string
formatSum("bad", 2); // error[type-mismatch]: number

/**
 * @param {number} x
 * @returns {number}
 */
export function badReturn(x) {
  return x.toString(); // error[type-mismatch]: number
}
```

## JSDoc @type on variables

```js
/** @type {string} */
export const goodName = "alice"; // revealed: string

/** @type {string} */
export let badName = 42; // error[type-mismatch]: string
```

## JSDoc @typedef and @property

```js
/**
 * @typedef {Object} User
 * @property {string} name
 * @property {number} [age]
 */

/**
 * @param {User} u
 * @returns {string}
 */
export function getUserName(u) {
  const n = u.name; // revealed: string
  const a = u.age; // revealed: number | undefined
  u.missing; // error[property-not-found]: missing
  void a;
  return n;
}
```

## JSDoc inside HTML script tag

```html
<script>
/**
 * @param {string} msg
 * @returns {string}
 */
function shout(msg) {
  return msg.toUpperCase();
}
const loud = shout("hi"); // revealed: string
shout(123); // error[type-mismatch]: string
</script>
```

## Sibling .d.ts with overloads, interface, keyof, and indexed access

```js path=math.js
export function parse(input) {
  return input;
}
export const cfg = {};
```

```ts path=math.d.ts
export interface Config {
  host: string;
  port: number;
}
export declare function parse(x: string): number;
export declare function parse(x: number): string;
export declare const cfg: Config;
export declare const configKey: keyof Config;
export declare const portType: Config["port"];
```

```js path=main.js
import { parse, cfg, configKey, portType } from "./math.js";
export const n = parse("42"); // revealed: number
export const s = parse(42); // revealed: string
export const h = cfg.host; // revealed: string
export const p = cfg.port; // revealed: number
export const k = configKey; // revealed: "host" | "port"
export const pt = portType; // revealed: number
```

## Unsupported .d.ts degrades gracefully

```ts path=magic.d.ts
export type Magic = string extends number ? boolean : number;
export declare const val: Magic;
```

```js path=app.js
import { val } from "./magic.js";
export const result = val; // revealed: any /* unmodeled .d.ts */
```

## Non-unit equality narrowing does not subtract non-unit types

```js
/**
 * @param {number} a
 * @param {number} b
 * @returns {number}
 */
function add(a, b) {
  if (a === b) {
    throw new Error("a is equal to b");
  }
  return a + b;
}

export const sum = add(1, 2); // revealed: number

/**
 * @param {number | string} a
 * @param {number} b
 */
export function checkUnion(a, b) {
  if (a !== b) {
    const stillUnion = a; // revealed: number | string
    void stillUnion;
  }
}
```
