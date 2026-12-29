# JavaScript Static Analysis Tests (Milestone 1)

## Unresolved reference and typeof exemption

```mjs
const known = 1;
const bad = missingName; // error[unresolved-reference]: Cannot find name `missingName`
const safeType = typeof alsoMissing;
export { known, bad, safeType };
```

## TDZ violation synchronous and self-initializer vs closure

```mjs
export const lazy = () => declaredLater;
const declaredLater = 10;

console.log(beforeInit); // error[tdz-violation]: Cannot access `beforeInit` before initialization
let beforeInit = 20;

const selfRef = selfRef + 1; // error[tdz-violation]: Cannot access `selfRef` before initialization

export { beforeInit, selfRef };
lazy();
```

## Lexical redeclaration vs valid var redeclaration

```mjs
let dup = 1;
let dup = 2; // error[redeclared-binding]: Cannot redeclare binding `dup`
export { dup };

export function varAllowed() {
  var x = 1;
  var x = 2;
  return x;
}
```

## Unused binding warnings and exemptions

```mjs
export const exported = 1;
const _ignored = 2;
const unusedLocal = 3; // warning[unused-binding]: Unused binding `unusedLocal`

export function withParams(a, b) {
  return b;
}

export function withTrailing(a, b, unusedEnd) { // warning[unused-binding]: Unused binding `unusedEnd`
  return b;
}

export function withCatch() {
  try {
    return 1;
  } catch (err) {
    return 0;
  }
}
```

## Unreachable code warning and hoisted function exemption

```mjs
export function deadAfterReturn() {
  return 1;
  console.log("never"); // warning[unreachable-code]: Unreachable code
}

export function hoistedAfterReturn() {
  return helper();
  function helper() {
    return 42;
  }
}
```
