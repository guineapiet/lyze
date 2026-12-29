# HTML Embedded Script Syntax Tests

## Classic script rejects top-level await

```html path=classic.html
<script>
const data = await fetch("/api"); // error[js-syntax]: await
</script>
```

## Module script allows top-level await

```html path=module.html
<script type="module">
const data = await fetch("/api").catch(() => null);
export const status = data?.status;
</script>
```

## Multiple script tags preserve accurate host line numbers

```html path=multi.html
<!doctype html>
<html>
<body>
<script>
const ok = 1;
</script>
<div>Some markup between scripts</div>
<script>
const broken = ; // error[js-syntax]: Unexpected token
</script>
<script type="module">
export const alsoBroken = ; // error[js-syntax]: Unexpected token
</script>
</body>
</html>
```

## Import map and template scripts are ignored

```js path=external.js
var externalVal = 1;
```

```html path=ignored.html
<script type="importmap">{ "imports": { "app": "./app.js" } }</script>
<template><script>const ignored = ;</script></template>
<script type="application/json">{ not javascript }</script>
<script src="./external.js">const ignoredToo = ;</script>
```

## Unclosed script tag reports html-syntax error

```html path=unclosed.html
<div>hello</div>
<script>const x = 1; <!-- error[html-syntax]: Unclosed -->
```

## Multi-file JS and HTML blocks in one test case

```html path=index.html
<script type="module" src="./main.js"></script>
<script>
const inlineOk = 42;
</script>
```

```js path=main.js
const bad = ; // error[js-syntax]: Unexpected token
```
