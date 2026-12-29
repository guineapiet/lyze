use std::sync::Arc;

use lyze_db::{Db, FileKind, JsUnit, ScriptId, SourceFile};
use lyze_syntax::{JsParseMode, ScriptKind, SyntaxDiagnostic, parse_js_with};

use crate::hir::{HirSourceMap, HirUnit};
use crate::html::{html_script_body, html_structure};
use crate::lower::lower_program;

#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct LoweredUnit {
    hir: Arc<HirUnit>,
    source_map: Arc<HirSourceMap>,
    syntax_diagnostics: Arc<[SyntaxDiagnostic]>,
}

pub fn unit_parse_mode(db: &dyn Db, unit: JsUnit) -> Option<JsParseMode> {
    match unit {
        JsUnit::Embedded { host, script } => {
            let structure = html_structure(db, host);
            let desc = structure.scripts.get(script.0 as usize)?;
            match desc.kind {
                ScriptKind::Classic => Some(JsParseMode::Script),
                ScriptKind::Module => Some(JsParseMode::Module),
                ScriptKind::ImportMap | ScriptKind::SpeculationRules | ScriptKind::Data => None,
            }
        }
        JsUnit::Standalone(file) => match file.kind(db) {
            FileKind::Dts => Some(JsParseMode::Dts),
            FileKind::Jsx => Some(JsParseMode::JsxModule),
            FileKind::Js => {
                let ext = file.path(db).extension().and_then(|e| e.to_str());
                if ext.is_some_and(|e| e.eq_ignore_ascii_case("cjs")) {
                    Some(JsParseMode::Script)
                } else if ext.is_some_and(|e| e.eq_ignore_ascii_case("mjs")) {
                    Some(JsParseMode::Module)
                } else {
                    Some(JsParseMode::Unambiguous)
                }
            }
            FileKind::Html => None,
        },
    }
}

pub fn unit_hir(db: &dyn Db, unit: JsUnit) -> Arc<HirUnit> {
    match unit {
        JsUnit::Standalone(file) => standalone_hir(db, file).clone(),
        JsUnit::Embedded { host, script } => embedded_hir(db, host, script).clone(),
    }
}

pub fn unit_source_map(db: &dyn Db, unit: JsUnit) -> Arc<HirSourceMap> {
    match unit {
        JsUnit::Standalone(file) => standalone_source_map(db, file).clone(),
        JsUnit::Embedded { host, script } => embedded_source_map(db, host, script).clone(),
    }
}

pub fn unit_syntax_diagnostics(db: &dyn Db, unit: JsUnit) -> Arc<[SyntaxDiagnostic]> {
    match unit {
        JsUnit::Standalone(file) => standalone_syntax_diagnostics(db, file).clone(),
        JsUnit::Embedded { host, script } => embedded_syntax_diagnostics(db, host, script).clone(),
    }
}

#[salsa::tracked]
fn lower_standalone_raw(db: &dyn Db, file: SourceFile) -> Arc<LoweredUnit> {
    let Some(mode) = unit_parse_mode(db, JsUnit::Standalone(file)) else {
        return Arc::new(LoweredUnit::default());
    };
    let (hir, source_map, syntax_diagnostics) =
        parse_js_with(file.text(db), mode, |program, diags| {
            let (hir, source_map) = lower_program(program, mode, !diags.is_empty());
            (hir, source_map, Arc::from(diags))
        });
    Arc::new(LoweredUnit {
        hir: Arc::new(hir),
        source_map: Arc::new(source_map),
        syntax_diagnostics,
    })
}

#[salsa::tracked]
fn lower_embedded_raw(db: &dyn Db, host: SourceFile, script: ScriptId) -> Arc<LoweredUnit> {
    let Some(mode) = unit_parse_mode(db, JsUnit::Embedded { host, script }) else {
        return Arc::new(LoweredUnit::default());
    };
    let Some(body) = html_script_body(db, host, script) else {
        return Arc::new(LoweredUnit::default());
    };
    let (hir, source_map, syntax_diagnostics) = parse_js_with(body, mode, |program, diags| {
        let (hir, source_map) = lower_program(program, mode, !diags.is_empty());
        (hir, source_map, Arc::from(diags))
    });
    Arc::new(LoweredUnit {
        hir: Arc::new(hir),
        source_map: Arc::new(source_map),
        syntax_diagnostics,
    })
}

#[salsa::tracked]
fn standalone_hir(db: &dyn Db, file: SourceFile) -> Arc<HirUnit> {
    lower_standalone_raw(db, file).hir.clone()
}

#[salsa::tracked]
fn embedded_hir(db: &dyn Db, host: SourceFile, script: ScriptId) -> Arc<HirUnit> {
    lower_embedded_raw(db, host, script).hir.clone()
}

#[salsa::tracked]
fn standalone_source_map(db: &dyn Db, file: SourceFile) -> Arc<HirSourceMap> {
    lower_standalone_raw(db, file).source_map.clone()
}

#[salsa::tracked]
fn embedded_source_map(db: &dyn Db, host: SourceFile, script: ScriptId) -> Arc<HirSourceMap> {
    lower_embedded_raw(db, host, script).source_map.clone()
}

#[salsa::tracked]
fn standalone_syntax_diagnostics(db: &dyn Db, file: SourceFile) -> Arc<[SyntaxDiagnostic]> {
    lower_standalone_raw(db, file).syntax_diagnostics.clone()
}

#[salsa::tracked]
fn embedded_syntax_diagnostics(
    db: &dyn Db,
    host: SourceFile,
    script: ScriptId,
) -> Arc<[SyntaxDiagnostic]> {
    lower_embedded_raw(db, host, script)
        .syntax_diagnostics
        .clone()
}

#[cfg(test)]
mod tests {
    use std::path::PathBuf;
    use std::sync::atomic::{AtomicUsize, Ordering};

    use lyze_db::{Durability, RootDatabase, Setter};

    use super::*;
    use crate::hir::{BindingId, BindingKind};

    static DOWNSTREAM_CALLS: AtomicUsize = AtomicUsize::new(0);

    #[salsa::tracked]
    fn downstream_binding_count(db: &dyn Db, file: SourceFile) -> usize {
        DOWNSTREAM_CALLS.fetch_add(1, Ordering::SeqCst);
        unit_hir(db, JsUnit::Standalone(file)).bindings.len()
    }

    fn make_file(db: &RootDatabase, path: &str, kind: FileKind, text: &str) -> SourceFile {
        SourceFile::builder(PathBuf::from(path), kind, Arc::from(text))
            .durability(Durability::LOW)
            .new(db)
    }

    fn find_binding<'a>(hir: &'a HirUnit, name: &str) -> &'a crate::hir::BindingData {
        hir.bindings
            .iter()
            .find(|b| &*b.name == name)
            .unwrap_or_else(|| panic!("binding `{name}` not found in {:?}", hir.bindings))
    }

    fn find_refs<'a>(hir: &'a HirUnit, name: &str) -> Vec<&'a crate::hir::ReferenceData> {
        hir.references.iter().filter(|r| &*r.name == name).collect()
    }

    #[test]
    fn hoisting_var_and_function_forward_call() {
        let db = RootDatabase::default();
        let file = make_file(
            &db,
            "/hoist.js",
            FileKind::Js,
            "foo();\nfunction foo() { return x; }\nvar x = 1;\n",
        );
        let hir = unit_hir(&db, JsUnit::Standalone(file));
        assert!(!hir.has_syntax_errors);

        let foo_binding = find_binding(&hir, "foo");
        assert_eq!(foo_binding.kind, BindingKind::Function);
        assert!(foo_binding.is_read);

        let foo_refs = find_refs(&hir, "foo");
        assert_eq!(foo_refs.len(), 1);
        assert!(!foo_refs[0].is_tdz);
        assert!(foo_refs[0].resolved.is_some());

        let x_refs = find_refs(&hir, "x");
        assert_eq!(x_refs.len(), 1);
        assert!(!x_refs[0].is_tdz);
        assert!(x_refs[0].resolved.is_some());
    }

    #[test]
    fn block_scoping_and_shadowing() {
        let db = RootDatabase::default();
        let file = make_file(
            &db,
            "/block.js",
            FileKind::Js,
            "const x = 1; { const x = 2; x; } x;\n",
        );
        let hir = unit_hir(&db, JsUnit::Standalone(file));
        let x_bindings: Vec<_> = hir
            .bindings
            .iter()
            .enumerate()
            .filter(|(_, b)| &*b.name == "x")
            .collect();
        assert_eq!(x_bindings.len(), 2);
        assert_ne!(x_bindings[0].1.scope, x_bindings[1].1.scope);
        assert!(hir.redeclarations.is_empty());

        let x_refs = find_refs(&hir, "x");
        assert_eq!(x_refs.len(), 2);
        assert_eq!(x_refs[0].resolved, Some(BindingId(x_bindings[1].0 as u32)));
        assert_eq!(x_refs[1].resolved, Some(BindingId(x_bindings[0].0 as u32)));
    }

    #[test]
    fn destructuring_defaults_and_rest() {
        let db = RootDatabase::default();
        let file = make_file(
            &db,
            "/destructure.js",
            FileKind::Js,
            "const d = 1;\nconst obj = {};\nconst { a, b: [c = d], ...rest } = obj;\n",
        );
        let hir = unit_hir(&db, JsUnit::Standalone(file));
        for name in ["a", "c", "rest"] {
            let b = find_binding(&hir, name);
            assert!(b.is_written, "expected `{name}` to be marked written");
        }
        let d_refs = find_refs(&hir, "d");
        assert_eq!(d_refs.len(), 1);
        assert!(d_refs[0].resolved.is_some());
        assert!(!d_refs[0].is_tdz);
    }

    #[test]
    fn closure_does_not_trigger_false_tdz() {
        let db = RootDatabase::default();
        let file = make_file(
            &db,
            "/closure.js",
            FileKind::Js,
            "const f = () => x;\nconst x = 1;\nf();\n",
        );
        let hir = unit_hir(&db, JsUnit::Standalone(file));
        let x_refs = find_refs(&hir, "x");
        assert_eq!(x_refs.len(), 1);
        assert!(x_refs[0].resolved.is_some());
        assert!(!x_refs[0].is_tdz);
    }

    #[test]
    fn synchronous_tdz_detected() {
        let db = RootDatabase::default();
        let file = make_file(
            &db,
            "/tdz.js",
            FileKind::Js,
            "console.log(x);\nlet x = 1;\nlet y = y + 1;\nz = 1;\nlet z;\n",
        );
        let hir = unit_hir(&db, JsUnit::Standalone(file));
        for name in ["x", "y", "z"] {
            let refs = find_refs(&hir, name);
            assert_eq!(refs.len(), 1, "expected 1 ref to `{name}`");
            assert!(refs[0].is_tdz, "expected `{name}` ref to be TDZ");
            assert!(refs[0].resolved.is_some());
        }
    }

    #[test]
    fn typeof_undeclared_is_marked() {
        let db = RootDatabase::default();
        let file = make_file(&db, "/typeof.js", FileKind::Js, "typeof missingGlobal;\n");
        let hir = unit_hir(&db, JsUnit::Standalone(file));
        let refs = find_refs(&hir, "missingGlobal");
        assert_eq!(refs.len(), 1);
        assert!(refs[0].in_typeof);
        assert!(refs[0].resolved.is_none());
        assert!(!refs[0].is_tdz);
    }

    #[test]
    fn jsx_component_vs_intrinsic() {
        let db = RootDatabase::default();
        let file = make_file(
            &db,
            "/app.jsx",
            FileKind::Jsx,
            "import App from './app.js';\nexport function Page() { return <div><App /></div>; }\n",
        );
        let hir = unit_hir(&db, JsUnit::Standalone(file));
        assert!(hir.is_module);
        assert!(find_refs(&hir, "div").is_empty());
        let app_refs = find_refs(&hir, "App");
        assert_eq!(app_refs.len(), 1);
        assert!(app_refs[0].resolved.is_some());
    }

    #[test]
    fn redeclarations_lexical_vs_var() {
        let db = RootDatabase::default();
        let lex = make_file(
            &db,
            "/redecl_let.js",
            FileKind::Js,
            "let x = 1;\nlet x = 2;\n",
        );
        let lex_hir = unit_hir(&db, JsUnit::Standalone(lex));
        assert_eq!(lex_hir.redeclarations.len(), 1);
        assert_eq!(&*lex_hir.redeclarations[0].name, "x");
        let lex_sm = unit_source_map(&db, JsUnit::Standalone(lex));
        assert_eq!(lex_sm.redeclaration_spans.len(), 1);

        let vars = make_file(
            &db,
            "/redecl_var.js",
            FileKind::Js,
            "var v = 1;\nvar v = 2;\n",
        );
        let var_hir = unit_hir(&db, JsUnit::Standalone(vars));
        assert!(var_hir.redeclarations.is_empty());
    }

    #[test]
    fn unreachable_code_skips_hoisted_function() {
        let db = RootDatabase::default();
        let dead = make_file(
            &db,
            "/dead.js",
            FileKind::Js,
            "function f() { return 1; const a = 2; const b = 3; }\n",
        );
        let dead_hir = unit_hir(&db, JsUnit::Standalone(dead));
        let dead_sm = unit_source_map(&db, JsUnit::Standalone(dead));
        assert_eq!(dead_hir.unreachable_count, 1);
        assert_eq!(dead_sm.unreachable_spans.len(), 1);

        let hoisted = make_file(
            &db,
            "/hoisted_after_return.js",
            FileKind::Js,
            "function f() { return helper(); function helper() { return 42; } var x; ; }\n",
        );
        let hoisted_hir = unit_hir(&db, JsUnit::Standalone(hoisted));
        assert_eq!(hoisted_hir.unreachable_count, 0);
    }

    #[test]
    fn exports_and_top_level_decls() {
        let db = RootDatabase::default();
        let file = make_file(
            &db,
            "/mod.js",
            FileKind::Js,
            "export const a = 1;\nconst b = 2;\nexport { b };\n",
        );
        let hir = unit_hir(&db, JsUnit::Standalone(file));
        assert!(hir.is_module);
        assert!(find_binding(&hir, "a").exported);
        assert!(find_binding(&hir, "b").exported);
        assert_eq!(hir.top_level_decls.len(), 2);
    }

    #[test]
    fn embedded_script_lowering() {
        let db = RootDatabase::default();
        let html = make_file(
            &db,
            "/index.html",
            FileKind::Html,
            "<html><body><script>const msg = 'hi'; msg;</script></body></html>",
        );
        let unit = JsUnit::Embedded {
            host: html,
            script: ScriptId(0),
        };
        let hir = unit_hir(&db, unit);
        assert!(!hir.is_module);
        assert!(!hir.has_syntax_errors);
        assert!(find_binding(&hir, "msg").is_read);
        assert!(unit_syntax_diagnostics(&db, unit).is_empty());
    }

    #[test]
    fn salsa_early_cutoff_on_whitespace_and_comment_edit() {
        let mut db = RootDatabase::default();
        DOWNSTREAM_CALLS.store(0, Ordering::SeqCst);

        let file = make_file(&db, "/cutoff.js", FileKind::Js, "const a = 1;\na;\n");
        let count_before = *downstream_binding_count(&db, file);
        let hir_before = unit_hir(&db, JsUnit::Standalone(file));
        assert_eq!(count_before, 1);
        assert_eq!(DOWNSTREAM_CALLS.load(Ordering::SeqCst), 1);

        file.set_text(&mut db).to(Arc::from(
            "  /* comment */\nconst a = 1;\n\n  a; // trailing\n",
        ));
        let count_after = *downstream_binding_count(&db, file);
        let hir_after = unit_hir(&db, JsUnit::Standalone(file));
        assert_eq!(hir_before, hir_after);
        assert_eq!(count_after, 1);
        assert_eq!(DOWNSTREAM_CALLS.load(Ordering::SeqCst), 1);
    }
}
