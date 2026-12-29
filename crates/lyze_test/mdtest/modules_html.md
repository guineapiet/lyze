# HTML Import Map and Script Loading Tests

## Import map bare specifier, trailing slash prefix, and scopes

```js path=vendor/utils.js
export function greet(name = "world") {
  return name.toUpperCase();
}
```

```js path=vendor/pkg/core.js
export const version = 1;
```

```js path=vendor/alt/core.js
export const version = "alt";
```

```js path=app/main.js
import { greet } from "utils";
import { version } from "pkg/core.js";

export const msg = greet("lyze"); // revealed: string
export const v = version; // revealed: "alt"
```

```html path=index.html
<script type="importmap">
{
  "imports": {
    "utils": "/vendor/utils.js",
    "pkg/": "/vendor/pkg/"
  },
  "scopes": {
    "/app/": {
      "pkg/": "/vendor/alt/"
    }
  }
}
</script>
<script type="module" src="/app/main.js"></script>
```

## Import map with base href

```js path=sub/helper.js
export const tag = "ok";
```

```html path=page.html
<base href="/sub/">
<script type="importmap">
{
  "imports": {
    "helper": "./helper.js"
  }
}
</script>
<script type="module">
import { tag } from "helper";
const x = tag; // revealed: "ok"
console.log(x);
</script>
```

## Multiple import maps merge first-wins with shadowed warning

```js path=v1.js
export const from = "v1";
```

```js path=v2.js
export const from = "v2";
```

```html path=multi.html
<script type="importmap">
{
  "imports": {
    "mod": "./v1.js"
  }
}
</script>
<script type="importmap">{ "imports": { "mod": "./v2.js" } }</script> <!-- warning[importmap-invalid]: shadowed by an earlier import map -->
<script type="module">
import { from } from "mod";
const chosen = from; // revealed: "v1"
console.log(chosen);
</script>
```

## Transitive import map propagation

```js path=lib/util.js
export function double(n = 0) {
  return n * 2;
}
```

```js path=src/helper.js
import { double } from "util";
export const answer = double(21);
```

```js path=src/entry.js
import { answer } from "./helper.js";
export const result = answer; // revealed: number
```

```html path=transitive.html
<script type="importmap">
{
  "imports": {
    "util": "/lib/util.js"
  }
}
</script>
<script type="module" src="/src/entry.js"></script>
```

## External classic script globals, defer, and cross-file collision

```js path=globals.js
const appTitle = "lyze";
let shared = 1;
```

```js path=late.js
const deferredVal = 42;
```

```html path=classic.html
<script src="./globals.js"></script>
<script defer src="./late.js"></script>
<script>
const title = appTitle; // revealed: "lyze"
const shared = 2; // error[redeclared-binding]: Cannot redeclare global binding
console.log(title, shared);
</script>
<script type="module">
const dv = deferredVal; // revealed: 42
console.log(dv);
</script>
```

## Missing external script src emits unresolved-import

```html path=missing.html
<script src="./does-not-exist.js"></script> <!-- error[unresolved-import]: Cannot resolve script -->
```

## Remote CDN import degrades to external URL dynamic type

```html path=cdn.html
<script type="module">
import preact from "https://esm.sh/preact";
const p = preact; // revealed: any /* external URL */
console.log(p);
</script>
```
