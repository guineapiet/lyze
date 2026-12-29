# `lyze` Next-Generation Type-Flow & Refinement Theory

> Synthesized from a 3-round peer-reviewed brainstorming swarm of 4 **Gemini Carbon (High)** researchers (`theory-summaries`, `theory-values`, `theory-objects`, `theory-lifecycle`), grounded in `lyze`'s Salsa `RootDatabase`, `ModuleSummary` early cutoff, first-class `.html` pipeline, and [design-principles](.agents/skills/design-principles/SKILL.md).

---

## 1. The Unified Core Architecture

Instead of treating plain JavaScript as flat, lossy static signatures (`(any, any) => string`), `lyze` models every program through **two cleanly separated layers** so it stays cycle-safe (`Send + Sync + 'static`, zero `Rc<RefCell<T>>`), local, and Salsa early-cutoff friendly:

```mermaid
flowchart LR
    HIR["Owned HIR (lyze_hir)"] --> CFA["Local Flow Analysis (lyze_types)"]
    CFA --> VAL["Immutable Value Domains in TypeStore<br/>NumDomain | StrDomain | BigIntDomain | SymbolDomain"]
    CFA --> HEAP["Per-Function HeapOverlay (AllocId + heap_rev)<br/>ArrayFact | ShapeFact | CollectionFact | Typestate"]
    CFA --> LIFE["Dual-View Variable State<br/>(tau_flow, tau_life) + bind_rev + 3-Tier Closures"]
    CFA --> SUM["Demand-Sliced Canonical ExportedFnSummary<br/>SymDAG + ROBDD Guards + Dual-Channel Throws + ParamContract"]
    SUM --> MOD["ModuleSummary (Salsa Early Cutoff)"]
    CFA --> MSG["fn_throw_messages (Non-Cutoff Side-Query)"]
```

### Key Architectural Invariants
1. **Immutable Primitives vs. Mutable Heap Split:**
   - **Value refinements (`NumDomain`, `StrDomain`, `BigIntDomain`, `SymbolDomain`)** live directly inside interned `Ty` / `ExportedTy` (primitives have value semantics and no aliasing).
   - **Reference refinements (`ArrayFact`, `ShapeFact`, `CollectionFact`, Class `#state`)** live in `FlowEnv`'s per-function `HeapOverlay` keyed by local `AllocId` (access-path depth ≤ 3) and cross module boundaries *only* via canonical `ExportedFnSummary` guarded deltas and 16-bit `ParamContract` masks.
2. **Dual-Counter $O(1)$ Revision Stamping (`bind_rev[BindingId]` + `heap_rev[AllocId]`):**
   - Reassigning `let x` bumps `bind_rev[x]`; mutating an object/array/map/class (`alias.pop()`, `map.delete(k)`, `conn.close()`) bumps `heap_rev[AllocId]` in $O(1)$.
   - This single mechanism lazily invalidates **all** relational witnesses across local aliases without graph scanning: `PredicateAlias`, 1-hop `UpperBoundEdge` (`i < arr.length`), `HasKeyWitness` (`map.has(k)` / `Object.hasOwn`), and `TupleCorrelation` (`[data, err]`).
3. **100% Salsa Early Cutoff Preserved:**
   - **Backward demand slicing** strips `console.*`, local temporaries, comments, and dead code from `ExportedFnSummary`.
   - **Canonical ROBDD guards + `Guard::InDomain`** make `if (!s)` ↔ `if (s === "")` ↔ `if (s.length === 0)` and `if (a < 0) throw E; if (a > 10) throw E;` ↔ `if (a < 0 || a > 10) throw E;` byte-identical.
   - **Message-literal erasure** stores literal error prose (`"b cannot be 0"`) in a separate non-cutoff Salsa side-query `fn_throw_messages(db, unit)` (mirroring `HirUnit` vs. `HirSourceMap`), so fixing a typo in an error message causes **zero** downstream module invalidation.

---

## 2. Domain 1 — Compiled Local Type-Flow Summaries & 3-State Throws

### `ExportedFnSummary` Structure
Each function compiles locally once into a compact, hash-consed arena:
- **Symbolic Value DAG** (`SymNode`, soft cap `64` after slicing): `Const(ExportedTy)` (eagerly folded parameter-independent expressions like `Math.random()`), `Param(u16)`, `This`, `RestArgs`, `Prop` (data slot or getter `FnSummary`), `Unary`, `Binary` (exact JS `+` / `ToPrimitive` / arithmetic / comparison rules), `Phi`, `CallHoF`.
- **Canonical Guard ROBDD** (soft cap `32` nodes): Prevents $2^N$ DNF blowup on sequential guards ($N$ guards = $O(N)$ BDD nodes). Uses a **4-bit IEEE-754 relation mask (`LT | EQ | GT | UNORD`)** so negation is exact bitwise complement (`!(x < lo)` preserves `NaN`, while `x >= lo` eliminates `NaN`).
- **4 Observable Channels:**
  1. `returns: [(GuardId, SymId, HeapDelta)]` — return values paired with return-correlated heap transitions (e.g. `conn.tryOpen()` correlates `true` with `#state := "open"` and `false` with `#state := "closed"`).
  2. `throws: [GuardedThrow { guard, err_shape, kind, havoc }]` — distinguishes `GuardCheck` (parameter contract guards) from `DomainFailure` (runtime/value/state throws) and records `havoc` (partial mutations before throwing).
  3. `post_guard: GuardId` — normal-return postcondition (unlocks **zero-annotation `assert(cond)` narrowing**).
  4. `params: [ParamContract]` — 16-bit per-param `{ mutation: ReadOnly | PropWrite | LengthGrowOnly | MayMutate, calls_methods: bool, escape: NoEscape | ReturnAlias | HeapEscapes, callback: NotCalled | SyncOnce | SyncMany | DeferredEscaped }`.

### Monotone Dual-Channel 3-State Throw Algebra
Because naive `Never / May / Always` is non-monotone across recursion, fixed-point inference tracks two monotone channels `(CanReturn: GuardId, CanThrow: Vec<GuardedThrow>)` starting at `False` (`∅`) and growing via `∨` + widening (converging in ≤ 3 Salsa `cycle_fn` steps). At any call site under caller state `In`:
- **`Never`**: `∀E, !sat(In ∧ G_E)` → caller guard discharged the throw (`// throws: never`).
- **`Always(E)`**: `!sat(In ∧ CanReturn) ∧ ∃E, sat(In ∧ G_E)` → return type becomes `never`, flags `error[always-throws]`, and marks trailing code `unreachable-code`.
- **`May(E)`**: `sat(In ∧ CanReturn) ∧ ∃E, sat(In ∧ G_E)` → surfaces calmly in hover/`signatureHelp` (`// may throw: RangeError`), feeds `try/catch` (`catch (e)` gets exact union `E1 | E2`, selective `if (e instanceof RangeError) return 0; throw e;` subtracts `RangeError`), and maps to 2-channel `Promise<Ok, Err>` for `async` functions.

---

## 3. Domain 2 — Value Refinements (Numbers, Strings, BigInt, Symbols, Booleans)

### `NumDomain`: Disjoint Intervals + Integrality + 3-State `NaN` Provenance
```rust
struct NumDomain {
    intervals: SmallVec<[Interval; 4]>, // sorted, disjoint; Open(±∞) = finite, Closed(±∞) = ±Infinity
    is_int: bool,                       // cross-reduces open bounds: (0, 10] -> [1, 10]
    nan: NanState,                      // Absent < Latent < Explicit
    zero_sign: ZeroSign,                // Pos | Neg | Both (active only when 0 ∈ intervals)
}
```
- **3-State `NanState` Provenance (Confirmed Design):**
  - **`Absent`**: Literals, `.length`, `Math.random()`, `x | 0`, `Number.isFinite`, `!(x >= lo && x <= hi)`, `Number(digitStr)`.
  - **`Latent`**: Generic `number` params / `.d.ts` numbers. After `if (b < 0 || b > 10) throw`, `b` has `intervals: [0, 10], nan: Latent` — displayed cleanly as **`number ([0, 10])`** in default mode without `| NaN` spam, while still avoiding false tautologies (`b === b`) and surfacing in `--strict`.
  - **`Explicit`**: Actively produced by `Number(unvalidatedStr)`, `parseInt`, `0 / 0`, `Math.sqrt(possiblyNeg)`, `input.valueAsNumber`, or `NaN`. Survives `<` / `>` checks (catching `clamp(NaN, 0, 100)` → `number ([0, 100] | NaN)`) and warns at finite-only sinks.
- **JS-Accurate Arithmetic & Builtins:**
  - `b * 10` on `[0, 10]` → `[0, 100]`; `Math.floor(Math.random() * 10)` → `number ([0, 9], int)`.
  - JS `%` follows the **dividend's sign** (`[-20, 20] % 3` → `[-2, 2], int`), catching negative-index bugs on `ring[offset % 3]`.
  - Loop convergence via threshold widening $\nabla_T$ in ≤ 3 passes.

### `StrDomain`: 7-Way Reduced Product (No Heavy Automata/SMT)
`{ len: NumDomain (int >= 0), prefix (≤32), suffix (≤32), contains (≤4), excludes_lit (≤8), excludes_sub (≤4), charset: CharClassMask }`
- **`.trim()` trap caught:** `if (raw.length > 0)` proves `raw: string (!= "")`, **but** `raw.trim()` resets `len` to `>= 0` (since `"   ".trim() === ""`).
- **`includes` → `split` length proof:** If `addr.includes(":")`, `addr.split(":")` produces a dense array of `len >= 2`, so `const [host, portStr] = addr.split(":")` types **both** as `string` (no `| undefined`).
- **Anchored regexes → `NaN`-free `Number()`:** `/^[1-9]\d{0,4}$/.test(portStr)` proves `charset: DIGIT`, `len: [1, 5]`, `prefix != "0"` → `Number(portStr)` infers **`number ([1, 99999], int)` with `nan: Absent`**.
- **URL & Path Traversal discharge:** Template interpolation `` `https://cdn.example.com/u/${slug}.json` `` preserves `prefix`, `suffix`, and `excludes_sub: {".."}` to discharge `startsWith("https://")`, `endsWith(".json")`, and `!includes("..")` guards statically.

### `BigIntDomain` & `SymbolDomain`
- **`BigIntDomain`:** Exact integer intervals catch native `BigInt` `RangeError`s on `/ 0n`, `% 0n`, and `** negative` (e.g., `periods >= 0n` & `shares >= 1n` prove `RangeError`-free).
- **`SymbolDomain`:** `Unique(DefId)` enables exact sentinel subtraction (`const UNSET = Symbol(); if (slot === UNSET) slot = compute();`) and catches `` `${sym}` `` / `sym + ""` as `AlwaysThrows(TypeError)`.

---

## 4. Domain 3 — Objects, Arrays, Collections & Class Typestate

1. **Arrays (`ArrayFact { elem, len, prefix, dense }`):**
   - `arr[i]` narrows `T | undefined` → **`T`** iff `arr.dense && i.is_int && i.nan == Absent && 0 <= i.lo && i.hi < arr.len.lo` — catching both sparse arrays (`new Array(3)[0]`) AND float indices (`arr[Math.random() * arr.length]`).
   - 1-hop `UpperBoundEdge` (`i < len(AllocId@r0)`) proves `arr[i]` safe inside `for (let i = 0; i < arr.length; i++)` and invalidates immediately in $O(1)$ if `arr` *or any alias* mutates (`heap_rev` bumps).
   - Exact 4-case ECMA-262 `.reduce(fn)` (no `initialValue`): `len == 0` → `AlwaysThrows(TypeError)`; `len == 1 && dense` → `NeverThrows` without invoking `fn`; `len >= 2 && dense` → propagates `fn` throws only; `len >= 0` → `MayThrow(TypeError)`.
   - UTF-16 vs. code-point spread: `[...s].length` equals `s.len` when ASCII-only, widening to `[ceil(lo/2), hi]` when `NON_ASCII` is possible (`"🚀".length === 2` vs `[..."🚀"].length === 1`).
2. **Objects & `Object.freeze`:**
   - Imperative shape evolution (`const o = {}; o.a = 1; delete o.a;`), `Object.hasOwn(o, k)` attaching `HasKeyWitness`, and `"k" in dict` discharging the `Object.prototype` warning whenever `k`'s `StrDomain` is disjoint from prototype keys (e.g., `prefix: "item_"` or `charset: DIGIT`).
   - `Object.freeze(o)` transitions `MutabilityTier` to `Frozen` (monotonic & alias-immune; writes/pushes become `AlwaysThrows(TypeError)`).
3. **Maps & Sets (`CollectionFact`):**
   - `if (map.has(k)) map.get(k)` and branch-joined `if (!cache.has(k)) cache.set(k, v); cache.get(k)` both prove `k ∈ must_have`, returning `V` (never `V | undefined`).
   - Fresh object literal `byObj.get({ id: 1 })` warns that a fresh allocation can never match an existing `Map` key.
4. **Zero-Annotation Class Typestate (Re-Entrancy Sound):**
   - Methods compile `FnSummary` guards & `HeapDelta`s on `this.#state` (`open()` requires `"closed"` → sets `"open"`; `send()` requires `"open"`; `tryOpen()` returns `true` + `"open"` or `false` + `"closed"`).
   - **Re-entrancy soundness:** External functions cannot touch `#state` lexically, *but* could call `conn.close()`. Passing `conn` to `console.log(conn)` (`calls_methods: false`) preserves `#state: "open"`, whereas passing `conn` to an opaque `unknownHook(conn)` soundly widens `#state` to `"closed" | "open"`.

---

## 5. Domain 4 — Dual-View Variable Typing, 3-Tier Closures & Crisp UX

### Dual-View Variable Typing: $(\tau_{\text{flow}}(b, \ell),\ \tau_{\text{life}}(b))$
- **Current Flow Type $\tau_{\text{flow}}(b, \ell)$:** Strong-updated along feasible paths with **no premature `let` literal widening** (widen only at loop back-edges and unannotated mutable exports).
  - For `let x = null; x = "hello"; mayThrowIfNull(x);`, at `mayThrowIfNull(x)` we have $\tau_{\text{flow}}(x) = \text{"hello"}$ → **zero warning**, while $\tau_{\text{life}}(x) = \text{null} \mid \text{"hello"}$.
- **Lifecycle Type $\tau_{\text{life}}(b)$:** Join of $\tau_{\text{init}}(b)$ and all reachable writes in scope (excluding dead branches and TDZ errors; coalescing >4 literals of one primitive sort). Works identically for mutating `const` objects (`const cfg = {}; cfg.host = "localhost";`).

### 3-Tier Temporal Closure Capture Lattice
Driven by `ParamContract::CallbackTemporal` and evaluated via a cycle-safe deferred worklist:
- **Tier 0 (Effectively Immutable):** `const` (unmutated) or `let`/param with 0 writes reachable after $\ell_{\text{def}}$ → captures exact $\tau_{\text{flow}}(\ell_{\text{def}})$.
- **Tier 1 (Sync Non-Escaping — `SyncOnce` / `SyncMany`):** IIFE, `new Promise`, `.map`/`.filter`/`.forEach`/`.reduce` → captures exact $\tau_{\text{flow}}(\ell_{\text{def}})$ (downstream `prefix = null` *after* `.map` cannot travel backward in time).
- **Tier 2 (Deferred / Escaped — `DeferredEscaped`):** `setTimeout`, `addEventListener`, `.then`, returned closures → captures **post-capture reachable lifecycle** $\tau_{\text{post}}(b, \ell_{\text{def}})$ and $\mathcal{H}_{\text{post}}(\text{AllocId}, \ell_{\text{def}})$ over **ECMA-262 `ScopeActivation` cells**:
  - `let db = null; db = openDb(); window.onunload = () => db.close();` → `db = null` is strictly prior, so $\tau_{\text{post}}(\text{db}) = \text{Db}$ (**zero false positives**).
  - `let tok = "ok"; const f = () => tok.trim(); tok = null;` → catches `tok` possibly `null`.
  - `for (var i = 0; i < items.length; i++) setTimeout(() => items[i].trim())` → shared `var` cell widens $\tau_{\text{post}}(i)$ to `[0, len]`, **catching the classic JS loop-closure bug**, while `for (let i = 0; ...)` allocates per-iteration cells and **proves it safe**.

### The 5 Crisp UX Laws ("Magical, Never Prover Soup")
1. **Elide lifecycle when identical** ($\tau_{\text{flow}} == \tau_{\text{life}}$ and $\mathcal{H}_{\text{flow}} == \mathcal{H}_{\text{life}}$).
2. **Collision-free dual-view rendering:**
   - Simple types: `(let) x: null (null | "hello")`
   - Refined types or mutating shapes (avoiding nested `((...))`):
     ```js
     (let) qty: number ([1, 99], int)
     // lifecycle: null | number ([1, 99], int)
     ```
3. **Human-scale refinements (≤ 2 clauses, honest JS surface types):** `number ([0, 10])`, `number (!= 0)`, `number ([0, 9], int)`, template-literal sugar `` `https://${string}.json` ``, `string (!= "")`, `User[] (len >= 1)`, `Session (#state: "open")`.
4. **Compact declaration-only inlay hints (≤ 25 chars):** Show `: null | "hello"` on `let x = null;` (never dual-view or `@throws` noise).
5. **Non-spammy throw surfacing (Confirmed Design):** `AlwaysThrows` = error diagnostic at call site (prose fetched from `fn_throw_messages`); `MayThrow` = calm hover/`signatureHelp` line in `default` mode (`// may throw: RangeError (if b === 0)`); discharged = `// throws: never`; strict unhandled-throw checking opt-in (`--strict` / `@noThrow`).

---

## 6. Combined Multi-Domain Showcases (What This Model Achieves)

### Showcase A: Polymorphic `add`, Discharged `divide`, `assert`, & Dual-View Lifecycle
```js
export const add = (a, b) => a + b;
const a1 = add(Math.random(), 5);       // => number ([5, 6)), throws: never
const a2 = add("id_", 42);              // => "id_42", throws: never
const a3 = add(10n, 1);                 // error[always-throws]: bigint + number always throws TypeError

export function divide(a, b) {
  console.debug("div", a, b);           // sliced out -> 100% Salsa early cutoff
  if (typeof a !== "number" || typeof b !== "number") throw new TypeError("nums");
  if (b === 0) throw new RangeError("b cannot be 0");
  return a / b;
}

export function anotherFunction(a, b) {
  let label = null;                     // hover: (let) label: null (null | "ratio")
  label = "ratio";                      // hover: (let) label: "ratio" (null | "ratio")
  mayThrowIfNull(label);                // throws: never!
  if (b === 0) return 0;                // b narrowed to != 0
  return divide(a, b);                  // RangeError eliminated! (throws: never for numeric a, b)
}

divide(10, 0);                          // error[always-throws]: always throws RangeError ("b cannot be 0")
```

### Showcase B: Strings → `split` Bounds → Regex → `NaN`-Free `Number()` → URL Discharge
```js
function loadJsonAsset(url) {
  if (!url.startsWith("https://")) throw new Error("insecure");
  if (!url.endsWith(".json")) throw new Error("not json");
  if (url.includes("..")) throw new Error("traversal");
  return fetch(url);
}

export function fetchUserAsset(addr, slug) {
  const ok = typeof addr === "string" && addr.includes(":") && /^[a-z0-9_-]{1,20}$/.test(slug);
  if (!ok) throw new TypeError("bad input");
  const [host, portStr] = addr.split(":");          // len >= 2 -> both `string` (not `| undefined`)
  if (!/^[1-9]\d{0,4}$/.test(portStr)) throw new SyntaxError("bad port");
  const port = Number(portStr);                     // number ([1, 99999], int), nan: Absent!
  if (port > 65535) throw new RangeError("port");
  const url = `https://${host}:${port}/u/${slug}.json`; // hover: `https://${string}.json`
  return loadJsonAsset(url);                        // all 3 guards discharged -> throws: never!
}
```

### Showcase C: Class Typestate, `Map` Witness, Array Bounds, & Alias Invalidation
```js
class Session {
  #state = "closed";
  tryOpen(tok) {
    if (!tok) return false;             // Return edge 1: false, HeapDelta: {}
    this.#state = "open";
    return true;                        // Return edge 2: true,  HeapDelta: { #state := "open" }
  }
  send(msg) {
    if (this.#state !== "open") throw new Error("Session closed");
    return msg.length;
  }
  close() { this.#state = "closed"; }
}

export function dispatch(cache, key, tok, items, unknownHook) {
  if (!cache.has(key)) cache.set(key, "ping");
  const msg = cache.get(key);           // string (branch-joined must_have!)

  const s = new Session();              // hover: (const) s: Session (#state: "closed")
  if (!s.tryOpen(tok)) return 0;        // fallthrough -> #state: "open"
  s.send(msg);                          // throws: never!

  if (items.length > 0) {
    const alias = items;
    const total = items.map(x => x * 2).reduce((a, b) => a + b); // len >= 1 -> reduce throws: never!
    alias.pop();                        // bumps heap_rev[AllocId] -> invalidates `items` len!
    items[0].toFixed();                 // warns: items[0] possibly undefined
  }

  unknownHook(s);                       // opaque call may call s.close() -> widens #state
  return s.send(msg);                   // hover: // may throw: Error (if s.#state !== "open")
}
```

### Showcase D: First-Class `.html` `<script type="module">` + Import Map + `.trim()` Trap + Dual-View
```html
<input id="shares" type="number" value="4">
<input id="memo" value="   ">
<script type="importmap">{ "imports": { "#math": "./math.js" } }</script>
<script type="module">
  import { divide } from "#math";

  const sharesEl = document.querySelector("input"); // HTMLInputElement | null
  let lastShare = null;                             // hover: (let) lastShare: null
                                                    //        // lifecycle: null | number ((0, 100])
  if (sharesEl) {
    const label = sharesEl.value.trim();            // string (len >= 0 — `.trim()` drops non-empty!)
    const n = Number(label);                        // number ([-∞, +∞] | ExplicitNaN)
    if (Number.isInteger(n) && n >= 1) {
      // n: number (>= 1, int), nan: Absent, != 0!
      lastShare = divide(100, n);                   // number ((0, 100]) // throws: never!
    }
  }
</script>
```

---

## 7. Explicit Non-Goals & Deferred Future Extensions

### Explicit Non-Goals (Keeping `<50ms` LSP Latency & Zero Prover Soup)
- **No Octagons / Polyhedra / SMT solvers** (`a + b < c - d` breaks `<50ms` LSP latency & IEEE-754 semantics; 1-hop `i < len(AllocId@r)` captures 90%+ of real loops in $O(1)$).
- **No full NFA/DFA regex intersection** or unbounded string-concatenation grammars (`MAX_AFFIX = 32`).
- **No inter-procedural points-to heap graphs** (bounded access-path depth ≤ 3; widen escaped objects cleanly via `ParamContract`).
- **No Java-style checked-exception spam** in `default` mode (`AlwaysThrows` = error; `MayThrow` = hover/signature info, opt-in strict enforcement via `--strict` / `@noThrow`).

### Deferred Future Extensions (Revisit Later)
- **HTML DOM Cross-Referencing (`html_dom_id`):** Cross-referencing `document.getElementById("qty")` against elements in the host `.html` file (parse-order blocking-`<script>` detection, inert `<template>` warnings, and `<input min/max>` via `checkValidity()`) is intentionally deferred for now and can be layered cleanly on top of `parse_html_raw` later without changing the core type-flow engine.

---

## 8. Recommended Staged Implementation Roadmap
1. **Slice 1 — Dual-View Hover & Flow Foundation:** Fix `hover_in_unit` (`expr_types` + dual-view `(τ_flow, τ_life)` with UX Laws 1–4), remove premature `let` literal widening, add `bind_rev` `PredicateAlias`, and preserve Tier-0/Tier-1 sync callback narrowings (`items.map(...)`).
2. **Slice 2 — Value Refinements (`NumDomain` + `StrDomain` Core):** Disjoint interval sets ($K=4$, `is_int`, 3-state `NanState`, interval arithmetic, loop threshold widening, `Math.*`/`.length`) + `StrDomain` (`len`, `prefix`/`suffix`, `.trim()` trap, template-literal display sugar) + algebraic laws in `invariants.rs`.
3. **Slice 3 — Compiled Local `FnSummary` + 3-State Throws:** Demand-sliced `SymNode` DAG + canonical ROBDD `Guard::InDomain` + dual-channel `(CanReturn, CanThrow)` + `fn_throw_messages` side-query + polymorphic `add`/`divide`/`anotherFunction`/`assert`/`try-catch` narrowing + `error[always-throws]`.
4. **Slice 4 — Temporal Closures (`τ_post` + `ScopeActivation`) & Heap Refinements:** Deferred Tier-2 closure worklist (`var` vs `let` loop cells), `AllocId` + `heap_rev` (`ArrayFact` + 1-hop `i < arr.length`, `Map.has`, `Object.freeze`, Class `#state` typestate + return-correlated `HeapDelta`), and `StrDomain` regex/`split`/`BigInt`/`Symbol` extensions.
