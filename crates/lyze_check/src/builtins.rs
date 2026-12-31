use lyze_stdlib::StdlibRegistry;
use lyze_types::EnvKind;

const FALLBACK_ES_GLOBALS: &[&str] = &[
    "AbortController",
    "AbortSignal",
    "Infinity",
    "NaN",
    "Request",
    "Response",
    "TextDecoder",
    "TextEncoder",
    "URL",
    "URLSearchParams",
    "arguments",
    "atob",
    "btoa",
    "clearInterval",
    "clearTimeout",
    "console",
    "crypto",
    "fetch",
    "globalThis",
    "performance",
    "queueMicrotask",
    "setInterval",
    "setTimeout",
    "structuredClone",
    "undefined",
];

const FALLBACK_NODE_CJS_GLOBALS: &[&str] =
    &["__dirname", "__filename", "exports", "module", "require"];

const FALLBACK_NODE_GLOBALS: &[&str] = &["Buffer", "global", "process"];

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
pub(crate) fn is_restricted_global(name: &str) -> bool {
    RESTRICTED_GLOBALS.binary_search(&name).is_ok()
}

pub(crate) fn is_builtin_global(name: &str, env: EnvKind) -> bool {
    if StdlibRegistry::global().has_global_for_packs(
        name,
        env.include_dom(),
        env.include_node(),
        env.include_node_cjs(),
    ) {
        return true;
    }
    if FALLBACK_ES_GLOBALS.binary_search(&name).is_ok() {
        return true;
    }
    if env.include_node() && FALLBACK_NODE_GLOBALS.binary_search(&name).is_ok() {
        return true;
    }
    if env.include_node_cjs() && FALLBACK_NODE_CJS_GLOBALS.binary_search(&name).is_ok() {
        return true;
    }
    false
}
