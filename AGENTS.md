---
description: Always-on engineering, type-soundness, testing, and anti-regression rules for lyze-rs.
---

# `lyze-rs` Engineering & Anti-Regression Rules (`AGENTS.md`)

`lyze` is a high-precision static analyzer, Hindley-Milner-style polymorphic type inferencer, V8/MDN runtime-exception & domain checker, proof-certificate generator (`formal/` Lean 4 + `lyze_proof`), and LSP server for plain JavaScript (`.js`, `.mjs`, `.cjs`) and HTML (`.html`, `.htm` `<script>`, `<script type="module">`, `<script type="importmap">`).

**Regressions in type precision, soundness, bug-catching recall, or false-positive rate are unacceptable.** Follow every rule below on every change.

---

## 1. Verify First — Never Loosen Types to Silence Errors

Before editing code for any bug report, user snippet, corpus diagnostic, or dogfood finding:

1. **Reproduce empirically** with `./target/release/lyze check`, `./target/release/lyze explain <file>[:<line>:<col>]`, `./target/release/lyze lsp`, and **live V8 (`node -e ...`)**. Never guess root causes from prose reports alone.
2. **Triage into *True Bug* vs. *Loosening Trap*:**
   - **True Bug (Fix):** Sharpens type inference, matches ECMA-262 / WHATWG / MDN / V8 runtime semantics, or discharges a provably safe construct *without* losing type information.
   - **Loosening Trap (REJECT):** Any change that silences diagnostics by:
     - Ignoring explicit required JSDoc `@param` arity or `@returns` / `@override` / `@abstract` contracts,
     - Allowing untyped `[]`, `{}`, or concrete literals to inhabit a rigid outer `@template T` skolem type parameter,
     - Weakening `--strict` (where unannotated parameters must remain `Ty::Unknown`) or `--certified` soundness checks,
     - Falling back to `Ty::Any`, `Ty::Dynamic`, or `Ty::Unknown` where a concrete or polymorphic `Ty::TypeParam` (`T1, T2, ...`) type is derivable.
3. **Zero Internal `Ty::Any`:** Never construct `TypeStore::ANY` for inference fallbacks, stdlib bridges, or unmodeled syntax. `Ty::Any` is reserved strictly for explicit user-written `any` annotations (`stats.any == 0` on plain JS).

---

## 2. Mandatory 4-Part Unit Test Standard (Ban Vacuous `0`-Error Tests)

A test that only checks `assert!(diagnostics.is_empty())` is **vacuous**: an analyzer that silently degrades an inferred signature to `any /* unannotated */` or silently drops a JSDoc `@tag` passes `diagnostics.is_empty()` while destroying type checking.

Every type-system, JSDoc, `.d.ts`/stdlib, narrowing, summary, or IDE change **must** add permanent unit/integration tests in `crates/lyze_test/tests/` (or the affected crate's test suite) covering **all four parts**:

1. **Exact Inferred Signature & Non-Collapse:** Assert the exact inferred signature / hover / `explain` type string (e.g. `(f: (arg0: T1) => T2, g: (arg0: T2) => T3) => (x: T1) => T3`), `stats.any == 0`, and absence of unexpected `any /* ... */` taint.
2. **Valid End-to-End Consumption:** Call the function/API across all supported overload arities and consume its return value (`0` errors)—never stop at `const f = promisify(execFile); void f;`.
3. **Paired Negative / Fault-Injection Probe:** Include at least one mutated invalid call or body that **must fail** with the specific diagnostic code (`type-mismatch`, `property-not-found`, `always-throws`, `wrong-arity`, `nullable-access`, etc.), proving the fix did not pass by becoming permissive.
4. **Feature-Interaction & Surface-Syntax Matrix:** Test the changed construct *composed* with interacting features, not just in isolation:
   - Enclosing `@template T` scopes × inner closures, HOF callbacks, and mutable collections (`Map`, `Set`, `WeakMap`),
   - Multi-overload callees invoked at 1-arg, 2-arg, and 3+-arg arities,
   - **Both** multi-line JSDoc and compact single-line multi-tag JSDoc (`/** @template T @param {T} x @returns {T} */`),
   - Cross-module boundaries: ESM ↔ CJS ↔ HTML `<script type="module">` + `<script type="importmap">`,
   - Strictness tiers: `default`, `--strict-null`, `--strict`, and `--certified` / `--verify-proofs`.

**Promote External Repros Immediately:** Every bug or feature-interaction edge case discovered in dogfood projects, real-world corpora, red-team audits, or user prompts **must** be distilled into a permanent `cargo test` inside `crates/lyze_test/tests/`—never left only in `/tmp` or external `scratch/` directories.

**Cement Uncovered Critical Behavior Immediately:** Whenever you encounter, inspect, or rely on critical existing behavior that lacks a dedicated 4-part unit test cementing it, you **must** add a permanent unit test in `crates/lyze_test/tests/` (or the owning crate's test suite) in the same change—even if you did not modify that code path.

---

## 3. Architecture, Layering & Type-System Invariants

- **One Salsa Engine, Zero Drift:** `lyze check` (CLI, `--watch`, `human`/`json`/`sarif`) and `lyze lsp` (pull + push diagnostics, hover, definition, references, rename, completion, signatureHelp, inlayHint, codeAction) run over one shared Salsa `RootDatabase` and `FileKind` + `JsUnit::{Standalone, Embedded}` pipeline. Never create synthetic virtual-`.js` URIs, never fork CLI vs. LSP checking logic, and never advertise HTML document/range formatting.
- **Parser Isolation & Early Cutoff:** Keep `oxc_*` and `html5gum` strictly inside `lyze_syntax` and `lyze_hir`. Drop `oxc_allocator` arenas immediately inside lowering (zero `'ast` leaks, zero `unsafe`). Keep `HirUnit` and `HtmlStructure` offset-free (byte offsets live only in `HirSourceMap` / `HtmlSourceMap`) so whitespace, comment, and non-script HTML edits trigger Salsa early cutoff. All potentially cyclic Salsa queries must define `cycle_initial` and `cycle_fn`.
- **Quantified vs. Rigid `TypeParam`s:** Always distinguish a signature's own quantified type parameters (`sig.tp_base .. sig.tp_base + sig.tp_count`) from rigid outer `@template` skolem type parameters (`rigid_template_tp_mask`). Never instantiate an enclosing function's rigid `@template` parameter at an inner call site, and never leave a contravariant `Ty::Never` parameter slot on a generalized HOF callback parameter.
- **Variance Polarity at `.d.ts` / Stdlib Boundaries:** Track positive vs. negative parameter polarity when bridging `.d.ts` `any` (top-level negative parameter `any -> unknown` accepts all caller values; nested callback parameter `cb: (x: ...) => ...` flips to positive polarity so contravariance never rejects typed callbacks).

---

## 4. Strict Code Hygiene & Repository Constraints

- **Zero Rust Comments:** Comments (`//`, `///`, `//!`, `/* */`) are **completely banned** across all `crates/**/*.rs` files (enforced by `cargo test -p lyze_test --test no_comments`). JS/HTML comments inside string literals or `.md` test fixtures are allowed.
- **Focused Modules (`< 800` Lines):** Every file under `crates/*/src/**/*.rs` **must** be `< 800` lines (enforced by `cargo test -p lyze_test --test arch_boundaries`). Split large modules cleanly by responsibility *before* adding new code.
- **Totality & Zero Warnings:** `unsafe_code = "forbid"` workspace-wide. Zero non-test `.unwrap()`, `.expect()`, `panic!()`, `unreachable!()`, `todo!()`, `dbg!()`, or `#[allow(dead_code)]`. `cargo clippy --workspace --all-targets -- -D warnings` must pass with `0` warnings.
- **User-Facing Docs (`docs/`, `README.md`):** Write clear, straightforward explanations for JavaScript/HTML developers; do not mention Rust as the implementation language in user-facing website/README prose.

---

## 5. Mandatory Pre-Commit Done Gate

No bug fix, feature, refactor, or PR is done until **every** check below passes:

1. **Unified Verification Suite:**
   ```bash
   ./tools/verify_all.sh --fast
   ```
   This runs and enforces:
   - Lean 4 mechanized kernel build (`formal/`) & Rust↔Lean vector equivalence (`lean_kernel_equiv`),
   - `cargo fmt --all -- --check` and `cargo clippy --workspace --all-targets -- -D warnings`,
   - Full `cargo test --workspace` (including `no_comments`, `arch_boundaries`, `es_v8_conformance`, `stdlib_conformance`, `proof_checker`, `certified_soundness`, `witness_soundness`, `v8_operator_cube`, `salsa_bisimulation`, `provable_redteam`, `dogfood_feature_interactions`, and all `mdtest`/regression suites),
   - Differential V8 runtime soundness fuzzer (`tools/fuzz_v8_soundness.mjs`),
   - Metamorphic soundness & anti-collapse fuzzer (`tools/fuzz_metamorphic.mjs`, Laws `M1`–`M9`, including `M8` single-line↔multi-line JSDoc equivalence and `M9` generative parametricity/skolem/V8-crash recall),
   - Stateful incremental LSP equivalence fuzzer (`tools/fuzz_lsp_incremental.py`),
   - 45-pair historical OSS bug benchmark (`tools/historical_bugs.py` — `0` crashes, `100%` `fixed_clean`, non-regressing `solved`),
   - Real-world JS & HTML corpora sweep (`./tools/corpora.sh check --quick` — `0` panics, `0` invariant traps, non-regressing error ceilings and `concrete %` / `tainted %` / `any %` ratchets).
2. **Independent Adversarial Red-Team Pass:** For any milestone or non-trivial type-checker, stdlib, or LSP change, a non-author agent must actively red-team the diff across positive, negative, and cross-feature interaction cases, locking every finding as a permanent `cargo test` until `0` failures remain.
3. **Deeper Guidance:** Activate [design-principles](.agents/skills/design-principles/SKILL.md), [empirical-research](.agents/skills/empirical-research/SKILL.md), and [project-goals](.agents/skills/project-goals/SKILL.md) when designing architecture, evaluating uncertain trade-offs, or closing milestones.
