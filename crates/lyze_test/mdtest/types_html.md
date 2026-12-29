# Type Inference & Checking (HTML)

## DOM querySelector narrowing

```html
<script>
const el = document.querySelector("input");
el.value; // error[nullable-access]: null
if (el) {
  const v = el.value; // revealed: string
  console.log(v);
}
</script>
```

## DOM createElement

```html
<script>
const btn = document.createElement("button"); // revealed: HTMLButtonElement
console.log(btn.disabled);
</script>
```

## Cross-script typed classic globals

```html
<script>
const count = 42;
const cfg = { port: 8080 };
</script>
<script>
count.toUpperCase(); // error[property-not-found]: toUpperCase
</script>
<script type="module">
const p = cfg.port; // revealed: number
console.log(p);
</script>
```

## Module top-level await fetch and localStorage

```html
<script type="module">
const res = await fetch("/api"); // warning[may-throw]: AbortError | NotAllowedError | TypeError
const resType = res; // revealed: Response
const status = resType.status; // revealed: number
const saved = localStorage.getItem("k"); // revealed: string | null
console.log(status, saved);
</script>
```
