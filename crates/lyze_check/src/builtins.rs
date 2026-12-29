use lyze_stdlib::StdlibRegistry;
use lyze_types::EnvKind;

const ES_GLOBALS: &[&str] = &[
    "AbortController",
    "AbortSignal",
    "AggregateError",
    "Array",
    "ArrayBuffer",
    "BigInt",
    "BigInt64Array",
    "BigUint64Array",
    "Blob",
    "Boolean",
    "CustomEvent",
    "DataView",
    "Date",
    "Error",
    "EvalError",
    "Event",
    "EventTarget",
    "File",
    "Float32Array",
    "Float64Array",
    "FormData",
    "Function",
    "Headers",
    "Infinity",
    "Int16Array",
    "Int32Array",
    "Int8Array",
    "Intl",
    "JSON",
    "Map",
    "Math",
    "NaN",
    "Number",
    "Object",
    "Promise",
    "Proxy",
    "RangeError",
    "ReadableStream",
    "ReferenceError",
    "Reflect",
    "RegExp",
    "Request",
    "Response",
    "Set",
    "SharedArrayBuffer",
    "String",
    "Symbol",
    "SyntaxError",
    "TextDecoder",
    "TextEncoder",
    "TransformStream",
    "TypeError",
    "URIError",
    "URL",
    "URLSearchParams",
    "Uint16Array",
    "Uint32Array",
    "Uint8Array",
    "Uint8ClampedArray",
    "WeakMap",
    "WeakSet",
    "WebSocket",
    "WritableStream",
    "arguments",
    "atob",
    "btoa",
    "clearInterval",
    "clearTimeout",
    "console",
    "crypto",
    "decodeURI",
    "decodeURIComponent",
    "encodeURI",
    "encodeURIComponent",
    "eval",
    "fetch",
    "globalThis",
    "isFinite",
    "isNaN",
    "parseFloat",
    "parseInt",
    "performance",
    "queueMicrotask",
    "setInterval",
    "setTimeout",
    "structuredClone",
    "undefined",
];

const BROWSER_GLOBALS: &[&str] = &[
    "Audio",
    "CSS",
    "CSSStyleDeclaration",
    "DOMParser",
    "DOMTokenList",
    "Document",
    "DocumentFragment",
    "Element",
    "FileReader",
    "HTMLCollection",
    "HTMLElement",
    "Image",
    "InputEvent",
    "IntersectionObserver",
    "KeyboardEvent",
    "MouseEvent",
    "MutationObserver",
    "Node",
    "NodeList",
    "Option",
    "ResizeObserver",
    "Window",
    "Worker",
    "XMLHttpRequest",
    "alert",
    "cancelAnimationFrame",
    "confirm",
    "customElements",
    "document",
    "getComputedStyle",
    "history",
    "indexedDB",
    "localStorage",
    "location",
    "matchMedia",
    "navigator",
    "prompt",
    "requestAnimationFrame",
    "screen",
    "self",
    "sessionStorage",
    "window",
];

const NODE_CJS_GLOBALS: &[&str] = &[
    "Buffer",
    "__dirname",
    "__filename",
    "exports",
    "global",
    "module",
    "process",
    "require",
];

const RESTRICTED_GLOBALS: &[&str] = &[
    "Infinity",
    "NaN",
    "document",
    "globalThis",
    "location",
    "undefined",
    "window",
];

#[inline]
pub(crate) fn is_es_global(name: &str) -> bool {
    ES_GLOBALS.binary_search(&name).is_ok()
}

#[inline]
pub(crate) fn is_browser_global(name: &str) -> bool {
    BROWSER_GLOBALS.binary_search(&name).is_ok()
}

#[inline]
pub(crate) fn is_node_cjs_global(name: &str) -> bool {
    NODE_CJS_GLOBALS.binary_search(&name).is_ok()
}

#[inline]
pub(crate) fn is_restricted_global(name: &str) -> bool {
    RESTRICTED_GLOBALS.binary_search(&name).is_ok()
}

pub(crate) fn is_builtin_global(name: &str, env: EnvKind) -> bool {
    let include_dom = !matches!(env, EnvKind::NodeCjs);
    if StdlibRegistry::global().has_global(name, include_dom) {
        return true;
    }
    match env {
        EnvKind::NodeCjs => is_es_global(name) || is_node_cjs_global(name),
        EnvKind::Browser => is_es_global(name) || is_browser_global(name),
        EnvKind::Universal => {
            is_es_global(name) || is_browser_global(name) || is_node_cjs_global(name)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn assert_strictly_sorted(list: &[&str], label: &str) {
        for pair in list.windows(2) {
            assert!(
                pair[0] < pair[1],
                "{label} is not strictly sorted: {:?} >= {:?}",
                pair[0],
                pair[1]
            );
        }
    }

    #[test]
    fn global_tables_are_strictly_sorted() {
        assert_strictly_sorted(ES_GLOBALS, "ES_GLOBALS");
        assert_strictly_sorted(BROWSER_GLOBALS, "BROWSER_GLOBALS");
        assert_strictly_sorted(NODE_CJS_GLOBALS, "NODE_CJS_GLOBALS");
        assert_strictly_sorted(RESTRICTED_GLOBALS, "RESTRICTED_GLOBALS");
    }
}
