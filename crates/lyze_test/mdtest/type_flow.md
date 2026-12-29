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
export const add = (a, b) => a + b;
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
