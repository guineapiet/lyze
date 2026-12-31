# lyze

A fast type checker and language server written in Rust for plain JavaScript and HTML.

Check `.js`, `.mjs`, `.cjs`, `.jsx`, and `.html` files as they are—no TypeScript conversion, no build step, and no config file required.

- **Website & documentation:** [guineapiet.github.io/lyze](https://guineapiet.github.io/lyze/)
- **Source:** [github.com/guineapiet/lyze](https://github.com/guineapiet/lyze)

## What it does

- **Works on plain JS and HTML:** Understands `<script>`, `<script type="module">`, and `<script type="importmap">` in `.html` files. Reads JSDoc annotations and `node_modules` `.d.ts` files automatically when present.
- **Follows values, ranges, and exceptions:** Tracks `typeof` checks, null checks, numeric ranges (such as `Math.random()` and `b !== 0`), and thrown errors across functions and files.
- **Fast single binary:** Built in Rust with browser DOM types and all 67 Node.js built-in modules included. Checks a typical 3,000-line project in ~75ms (~44,000 lines/sec across large codebases).

## Install

```sh
git clone https://github.com/guineapiet/lyze.git
cd lyze
cargo install --path crates/lyze_cli
```

## Quick Start

```sh
lyze check                  # Check current directory (.js, .mjs, .cjs, .jsx, .html)
lyze check index.html       # Check a specific HTML or JS file
lyze check --watch          # Re-check automatically when files change
```

`lyze` respects `.gitignore`, skips `node_modules` and `dist` automatically (while still reading `.d.ts` types for packages you import), and exits with `0` when clean or `1` when errors are found.

## Example

Plain JavaScript with no type annotations:

```js
export function divide(a, b) {
  if (typeof a !== "number" || typeof b !== "number") {
    throw new TypeError("expected numbers");
  }
  if (b === 0) {
    throw new RangeError("b cannot be zero");
  }
  return a / b;
}

export function safeCaller(x, y) {
  if (y === 0) return 0;
  return divide(x, y);
}

console.log(divide(10, 2));
console.log(divide(10, Math.random() - 0.5));
console.log(divide(10, 0));
```

Output of `lyze check math.js`:

```text
may-throw

  ⚠ Call may throw `RangeError`
    ╭─[math.js:17:13]
 16 │ console.log(divide(10, 2));
 17 │ console.log(divide(10, Math.random() - 0.5));
    ·             ───────────────────────────────
 18 │ console.log(divide(10, 0));
    ╰────
  help: Guard the arguments before calling or wrap in `try { ... } catch`
always-throws

  × Call always throws RangeError ("b cannot be zero")
    ╭─[math.js:18:13]
 17 │ console.log(divide(10, Math.random() - 0.5));
 18 │ console.log(divide(10, 0));
    ·             ─────────────
    ╰────
Found 1 error(s) and 1 warning(s) in 1 file(s).
```

To inspect how `lyze` inferred a type at any position:

```sh
lyze explain math.js:8:14
```

```text
Explain math.js:8:14
  node: Ident `b` (8:14-8:15)
  flow_type: number (!= 0)
  binding_kind: param
  init_type: any /* unannotated */
  lifecycle_type: any /* unannotated */
  anatomy: id=318 kind=RefinedNumber number (!= 0)
  flow_timeline:
    2:7 Narrow(else (!cond)) -> number `typeof a !== "number" || typeof b !== "number"`
    5:7 Narrow(if (cond)) -> 0 `b === 0`
    5:7 Narrow(else (!cond)) -> number (!= 0) `b === 0`
  epistemic: exprs=54 concrete=87.0% dynamic=9.3% (UnannotatedParam=5) unknown=0.0% error=0.0% never=3.7%
```

## Editor Setup (`lyze lsp`)

`lyze lsp` runs over `stdio` and supports push and pull diagnostics, hover types with MDN and Node.js docs, autocompletion, signature help, go-to-definition, find references, workspace-wide cross-file rename, inlay hints, and quick-fix code actions.

### Neovim 0.11+

See [`editors/nvim/lyze.lua`](editors/nvim/lyze.lua):

```lua
vim.lsp.config("lyze", {
  cmd = { "lyze", "lsp" },
  filetypes = { "javascript", "javascriptreact", "html" },
  root_markers = { "jsconfig.json", "tsconfig.json", "package.json", ".git" },
})
vim.lsp.enable("lyze")
```

### Helix (`~/.config/helix/languages.toml`)

```toml
[language-server.lyze]
command = "lyze"
args = ["lsp"]

[[language]]
name = "javascript"
language-servers = ["lyze"]

[[language]]
name = "html"
language-servers = ["lyze"]
```

For VS Code, Zed, Emacs, Sublime LSP, or other editors, configure a language server running `lyze lsp` over `stdio` for `javascript`, `javascriptreact`, and `html`.

## Strictness Modes & Flags

| Command | Description |
| --- | --- |
| `lyze check` | Default mode for plain JS and HTML. Catches definite bugs and always-throwing calls; warns on `may-throw` and unused bindings. |
| `lyze check --strict-null` | Enforces `null` and `undefined` checks before property access or calls. |
| `lyze check --strict` | Full strict mode: flags unannotated parameters and unknown property accesses. |
| `lyze check --verify-proofs` | Verifies every inferred type and narrowing step with the independent small-TCB proof checker. |
| `lyze check --certified` | Strictest mode: combines `--strict`, `--strict-null`, `--strict-throws`, proof verification, and forbids unannotated dynamic escape hatches. |

Additional flags: `--watch`, `--deny-warnings`, `--stats`, `--format json`, `--dump-types`, `--format sarif`, and `lyze explain <file[:line:col]>`.

## Further Reading

- [`TYPE_FLOW_THEORY.md`](TYPE_FLOW_THEORY.md)
- [`RESEARCH.md`](RESEARCH.md)
- [`editors/nvim/lyze.lua`](editors/nvim/lyze.lua)
