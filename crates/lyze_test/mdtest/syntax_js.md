# JavaScript Syntax Tests

## Valid ESM module

```js path=greet.js
export function greet(name = "world") {
  return `hello ${name}`;
}
```

```js path=app.js
import { greet } from "./greet.js";

export const message = greet("lyze");
export default function run() {
  return message.toUpperCase();
}
```

## Valid CommonJS module

```cjs
const fs = require("node:fs");

function readConfig(path) {
  return JSON.parse(fs.readFileSync(path, "utf8"));
}

module.exports = { readConfig };
```

## Syntax error in const initializer

```js
const x = ; // error[js-syntax]: Unexpected token
```

## Valid JSX component

```jsx path=Counter.jsx
export function Counter({ count }) {
  return (
    <button type="button">
      Count: <span>{count}</span>
    </button>
  );
}
```

## Invalid JSX element

```jsx path=Broken.jsx
export const App = () => <div>; // error[js-syntax]: Expected
```

## Incomplete expression

```js
const result = 1 + ; // error[js-syntax]: Unexpected token
```

## Valid type declaration file

```d.ts path=types.d.ts
export declare function greet(name: string): string;
```
