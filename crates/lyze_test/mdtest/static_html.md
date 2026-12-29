# HTML Static Analysis Tests (Milestone 1)

## Classic script global sharing across inline scripts

```html path=shared.html
<script>
const config = { debug: true };
</script>
<script>
console.log(config);
</script>
```

## Cross-script classic redeclaration and restricted global

```html path=collisions.html
<script>
const shared = 1;
</script>
<script>
var shared = 2; // error[redeclared-binding]: Cannot redeclare global binding `shared` across classic scripts
</script>
<script>
let window = 3; // error[redeclared-binding]: Cannot redeclare restricted global `window` with `let`
</script>
```

## Blocking script vs defer script ordering

```js path=deferred.js
var deferredValue = 1;
```

```html path=ordering.html
<script defer src="./deferred.js"></script>
<script>
console.log(deferredValue); // error[unresolved-reference]: Cannot find name `deferredValue`
</script>
<script type="module">
console.log(deferredValue);
</script>
```

## Module script reads classic globals and isolates its own bindings

```html path=module_scope.html
<script>
const globalGreeting = "hi";
</script>
<script type="module">
console.log(globalGreeting);
const moduleOnlyUnused = 1; // warning[unused-binding]: Unused binding `moduleOnlyUnused`
</script>
```

## Importmap validation errors and warnings

```html path=bad_json.html
<script type="importmap">{ invalid }</script> <!-- error[importmap-invalid]: Expected string key in JSON object -->
```

```html path=slash_mismatch.html
<script type="importmap">{ "imports": { "pkg/": "./vendor/pkg" } }</script> <!-- warning[importmap-invalid]: ends with `/` -->
```

```html path=disallowed_src.html
<script type="importmap" src="./map.json"></script> <!-- error[importmap-invalid]: src -->
```

```html path=late_base.html
<script type="importmap">{ "imports": { "a": "./a.js" } }</script>
<base href="/app/"> <!-- warning[importmap-invalid]: base href -->
```

## Template inert scripts ignored and external classic script suppresses unresolved

```js path=vendor.js
var providedByVendor = 1;
```

```html path=template_and_external.html
<template>
  <script>
  const x = unknownInsideTemplate;
  </script>
</template>
<script src="./vendor.js"></script>
<script>
console.log(providedByVendor);
</script>
```
