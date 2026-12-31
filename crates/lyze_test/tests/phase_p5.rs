use std::path::PathBuf;
use std::sync::Arc;

use lyze_check::{CheckOptions, check_file, check_file_with_options};
use lyze_db::{Durability, FileKind, RootDatabase};
use lyze_resolve::{ResolutionResult, ResolveMode, resolve_specifier};
use lyze_stdlib::StdlibRegistry;

#[test]
fn cjs_exports_and_require_propagate_nullable_param_readonly_and_throws() {
    let mut db = RootDatabase::new();
    let store = db.set_file(
        PathBuf::from("/proj/store.cjs"),
        FileKind::Js,
        Arc::from(
            "function getUserById(id) {\n\
               if (id === 1) return { id: 1, email: 'a@b.com' };\n\
               return undefined;\n\
             }\n\
             /**\n\
              * @param {string[]} parts\n\
              * @param {string} sep\n\
              */\n\
             function joinDocs(parts, sep) { return parts.join(sep); }\n\
             class CompilerOptions {\n\
               constructor(mode) {\n\
                 /** @readonly */\n\
                 this.mode = mode;\n\
               }\n\
             }\n\
             function parseEndpoint(raw) { return new URL(raw); }\n\
             module.exports = { getUserById, joinDocs, CompilerOptions, parseEndpoint };\n",
        ),
        Durability::LOW,
    );
    let _ = store;

    let consumer = db.set_file(
        PathBuf::from("/proj/index.cjs"),
        FileKind::Js,
        Arc::from(
            "const { getUserById, joinDocs, CompilerOptions, parseEndpoint } = require('./store.cjs');\n\
             const user = getUserById(99);\n\
             const email = user.email.toLowerCase();\n\
             const out = joinDocs(123, ', ');\n\
             const cfg = new CompilerOptions('production');\n\
             cfg.mode = 'development';\n\
             const u = parseEndpoint('not a valid url');\n\
             console.log(email, out, cfg, u);\n",
        ),
        Durability::LOW,
    );

    let diags = check_file_with_options(
        &db,
        consumer,
        CheckOptions {
            strict: false,
            verify_invariants: false,
            ..Default::default()
        },
    );
    let codes: Vec<&str> = diags.iter().map(|d| d.code).collect();
    assert!(
        codes.contains(&"nullable-access"),
        "expected nullable-access, got: {diags:#?}"
    );
    assert!(
        codes.contains(&"type-mismatch"),
        "expected type-mismatch, got: {diags:#?}"
    );
    assert!(
        codes.contains(&"readonly-assign"),
        "expected readonly-assign, got: {diags:#?}"
    );

    let strict_diags = check_file_with_options(
        &db,
        consumer,
        CheckOptions {
            strict: true,
            verify_invariants: false,
            ..Default::default()
        },
    );
    let strict_codes: Vec<&str> = strict_diags.iter().map(|d| d.code).collect();
    assert!(
        strict_codes.contains(&"may-throw") || strict_codes.contains(&"always-throws"),
        "expected may-throw or always-throws in strict mode, got: {strict_diags:#?}"
    );
}

#[test]
fn cjs_named_exports_assignment_works() {
    let mut db = RootDatabase::new();
    db.set_file(
        PathBuf::from("/cjs_named/math.cjs"),
        FileKind::Js,
        Arc::from(
            "/** @param {number} x */\n\
             exports.double = function(x) { return x * 2; };\n\
             /** @param {string} s */\n\
             module.exports.upper = function(s) { return s.toUpperCase(); };\n",
        ),
        Durability::LOW,
    );
    let app = db.set_file(
        PathBuf::from("/cjs_named/app.cjs"),
        FileKind::Js,
        Arc::from(
            "const { double, upper } = require('./math.cjs');\n\
             const a = double('nope');\n\
             const b = upper(123);\n\
             console.log(a, b);\n",
        ),
        Durability::LOW,
    );
    let diags = check_file(&db, app);
    let mismatches = diags.iter().filter(|d| d.code == "type-mismatch").count();
    assert!(
        mismatches >= 2,
        "expected at least 2 type-mismatch diagnostics, got: {diags:#?}"
    );
}

#[test]
fn workspace_self_package_import_resolves() {
    let mut db = RootDatabase::new();
    db.set_virtual_file(
        PathBuf::from("/pkg/package.json"),
        Arc::from(r#"{"name": "my-self-pkg", "module": "./src/index.js"}"#),
    );
    let entry = db.set_file(
        PathBuf::from("/pkg/src/index.js"),
        FileKind::Js,
        Arc::from("export const value = 42;\n"),
        Durability::LOW,
    );
    let plugin = db.set_file(
        PathBuf::from("/pkg/src/plugin/foo.js"),
        FileKind::Js,
        Arc::from("import { value } from 'my-self-pkg';\nexport const doubled = value * 2;\n"),
        Durability::LOW,
    );
    let res = resolve_specifier(&db, plugin, "my-self-pkg", ResolveMode::Esm, None);
    assert_eq!(res, ResolutionResult::LocalFile(entry.path(&db).clone()));
    let diags = check_file(&db, plugin);
    assert!(
        !diags.iter().any(|d| d.code == "unresolved-import"),
        "unexpected unresolved-import: {diags:#?}"
    );
}

#[test]
fn typeof_guarded_global_exempt_only_in_branch() {
    let mut db = RootDatabase::new();
    let guarded = db.set_file(
        PathBuf::from("/t/guarded.js"),
        FileKind::Js,
        Arc::from(
            "if (typeof __MY_DEVTOOLS__ !== 'undefined') {\n\
               __MY_DEVTOOLS__.log('ok');\n\
             }\n\
             typeof __OTHER_TOOL__ !== 'undefined' && __OTHER_TOOL__.run();\n\
             const val = typeof __TERNARY_TOOL__ === 'object' ? __TERNARY_TOOL__.x : 0;\n\
             console.log(val);\n",
        ),
        Durability::LOW,
    );
    let diags = check_file(&db, guarded);
    let unresolved: Vec<_> = diags
        .iter()
        .filter(|d| d.code == "unresolved-reference")
        .collect();
    assert!(
        unresolved.is_empty(),
        "expected no unresolved-reference inside typeof guards, got: {unresolved:#?}"
    );

    let unguarded = db.set_file(
        PathBuf::from("/t/unguarded.js"),
        FileKind::Js,
        Arc::from("__MY_DEVTOOLS__.log('bad');\n"),
        Durability::LOW,
    );
    let diags = check_file(&db, unguarded);
    assert!(
        diags.iter().any(|d| d.code == "unresolved-reference"),
        "expected unresolved-reference outside typeof guard, got: {diags:#?}"
    );
}

#[test]
fn modern_stdlib_globals_and_members_exist() {
    let reg = StdlibRegistry::global();
    assert!(reg.has_global("Float16Array", false));
    assert!(reg.has_global("setImmediate", false));
    assert!(reg.has_global("clearImmediate", false));
    assert!(reg.has_global("GPUBufferUsage", true));
    assert!(reg.has_global("GPUTextureUsage", true));
    assert!(reg.lookup_interface("GPUDevice").is_some());
    assert!(reg.lookup_interface("XRSystem").is_some());

    let mut db = RootDatabase::new();
    let file = db.set_file(
        PathBuf::from("/modern/app.js"),
        FileKind::Js,
        Arc::from(
            "const f = new Float16Array(4);\n\
             const g = navigator.gpu;\n\
             const x = navigator.xr;\n\
             setImmediate(() => console.log(f.length, g, x));\n",
        ),
        Durability::LOW,
    );
    let diags = check_file(&db, file);
    let errors: Vec<_> = diags
        .iter()
        .filter(|d| d.code == "unresolved-reference" || d.code == "property-not-found")
        .collect();
    assert!(
        errors.is_empty(),
        "unexpected errors for modern stdlib: {errors:#?}"
    );
}
