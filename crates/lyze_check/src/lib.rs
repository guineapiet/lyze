use lyze_db::{Db, FileKind, JsUnit, ScriptId, SourceFile};
use lyze_hir::{
    DiagnosticLabel, ScriptKind, SyntaxDiagnostic, TextSpan, html_source_map, html_structure,
    html_syntax_diagnostics, unit_syntax_diagnostics,
};

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Severity {
    Error,
    Warning,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Diagnostic {
    pub code: &'static str,
    pub severity: Severity,
    pub message: String,
    pub span: TextSpan,
    pub help: Option<String>,
    pub labels: Vec<DiagnosticLabel>,
}

impl Diagnostic {
    fn from_syntax(code: &'static str, diag: SyntaxDiagnostic) -> Self {
        Self {
            code,
            severity: Severity::Error,
            message: diag.message,
            span: diag.span,
            help: diag.help,
            labels: diag.labels,
        }
    }
}

pub fn check_file(db: &dyn Db, file: SourceFile) -> Vec<Diagnostic> {
    let mut diagnostics = Vec::new();

    match file.kind(db) {
        FileKind::Html => {
            for diag in html_syntax_diagnostics(db, file).iter() {
                diagnostics.push(Diagnostic::from_syntax("html-syntax", diag.clone()));
            }

            let structure = html_structure(db, file);
            let source_map = html_source_map(db, file);

            for script in &structure.scripts {
                if !script.is_inline
                    || script.in_template
                    || !matches!(script.kind, ScriptKind::Classic | ScriptKind::Module)
                {
                    continue;
                }

                let unit = JsUnit::Embedded {
                    host: file,
                    script: ScriptId(script.index),
                };
                let base_offset = source_map
                    .scripts
                    .get(script.index as usize)
                    .and_then(|spans| spans.body_span)
                    .map_or(0, |span| span.start);

                for diag in unit_syntax_diagnostics(db, unit).iter() {
                    diagnostics.push(Diagnostic::from_syntax(
                        "js-syntax",
                        diag.offset_by(base_offset),
                    ));
                }
            }
        }
        FileKind::Js | FileKind::Jsx | FileKind::Dts => {
            for diag in unit_syntax_diagnostics(db, JsUnit::Standalone(file)).iter() {
                diagnostics.push(Diagnostic::from_syntax("js-syntax", diag.clone()));
            }
        }
    }

    diagnostics.sort_by(|a, b| {
        (a.span.start, a.span.end, a.code, a.message.as_str()).cmp(&(
            b.span.start,
            b.span.end,
            b.code,
            b.message.as_str(),
        ))
    });

    diagnostics
}

#[cfg(test)]
mod tests {
    use std::sync::{Arc, Mutex};

    use lyze_db::{Durability, RootDatabase, Setter};

    use super::*;

    fn slice(text: &str, span: TextSpan) -> &str {
        &text[span.start as usize..span.end as usize]
    }

    #[test]
    fn valid_and_invalid_js_jsx_dts_files() {
        let mut db = RootDatabase::new();

        let valid_js = db
            .set_file_from_path(
                "valid.js",
                "import { foo } from './foo.js'; export const x = foo(1);",
                Durability::LOW,
            )
            .unwrap();
        assert!(check_file(&db, valid_js).is_empty());

        let valid_cjs = db
            .set_file_from_path(
                "valid.js",
                "var x = 1; module.exports = x;",
                Durability::LOW,
            )
            .unwrap();
        assert!(check_file(&db, valid_cjs).is_empty());

        let invalid_js = db
            .set_file_from_path("invalid.js", "const x = ;", Durability::LOW)
            .unwrap();
        let diags = check_file(&db, invalid_js);
        assert_eq!(diags.len(), 1);
        assert_eq!(diags[0].code, "js-syntax");
        assert_eq!(diags[0].severity, Severity::Error);
        assert_eq!(slice("const x = ;", diags[0].span), ";");

        let valid_jsx = db
            .set_file_from_path(
                "App.jsx",
                "export const App = () => <div>Hello</div>;",
                Durability::LOW,
            )
            .unwrap();
        assert!(check_file(&db, valid_jsx).is_empty());

        let invalid_jsx = db
            .set_file_from_path(
                "Broken.jsx",
                "export const App = () => <div>;",
                Durability::LOW,
            )
            .unwrap();
        assert!(!check_file(&db, invalid_jsx).is_empty());

        let valid_dts = db
            .set_file_from_path(
                "types.d.ts",
                "export declare function greet(name: string): string;",
                Durability::HIGH,
            )
            .unwrap();
        assert!(check_file(&db, valid_dts).is_empty());

        let invalid_dts = db
            .set_file_from_path(
                "bad.d.ts",
                "export declare function greet(name: ): string;",
                Durability::HIGH,
            )
            .unwrap();
        assert!(!check_file(&db, invalid_dts).is_empty());
    }

    #[test]
    fn html_classic_vs_module_top_level_await_and_span_remapping() {
        let mut db = RootDatabase::new();

        let classic = "<script>const x = await fetch('/api');</script>";
        let classic_file = db
            .set_file_from_path("classic.html", classic, Durability::LOW)
            .unwrap();
        let classic_diags = check_file(&db, classic_file);
        assert!(
            !classic_diags.is_empty(),
            "top-level await must be rejected in classic <script>"
        );
        assert_eq!(classic_diags[0].code, "js-syntax");
        assert_eq!(classic_diags[0].severity, Severity::Error);
        assert!(
            classic_diags[0].span.start >= "<script>".len() as u32,
            "expected remapped host offset, got {:?}",
            classic_diags[0].span
        );

        let module = r#"<script type="module">const x = await fetch('/api');</script>"#;
        let module_file = db
            .set_file_from_path("module.html", module, Durability::LOW)
            .unwrap();
        assert!(
            check_file(&db, module_file).is_empty(),
            "top-level await must be allowed in <script type=\"module\">"
        );

        let err_html = "<div>ok</div>\n<script>\nconst y = ;\n</script>";
        let err_file = db
            .set_file_from_path("err.html", err_html, Durability::LOW)
            .unwrap();
        let err_diags = check_file(&db, err_file);
        assert_eq!(err_diags.len(), 1);
        assert_eq!(slice(err_html, err_diags[0].span), ";");
    }

    #[test]
    fn html_ignores_importmap_and_template_and_reports_unclosed_script() {
        let mut db = RootDatabase::new();

        let html = concat!(
            r#"<script type="importmap">{ "imports": { "a": "./a.js" } }</script>"#,
            r#"<template><script>const broken = ;</script></template>"#,
            r#"<script type="application/json">{ not js }</script>"#,
            r#"<script src="./ext.js">const ignored = ;</script>"#,
        );
        let file = db
            .set_file_from_path("ignored.html", html, Durability::LOW)
            .unwrap();
        assert!(check_file(&db, file).is_empty());

        let unclosed = "<div>hi</div><script>const x = 1;";
        let unclosed_file = db
            .set_file_from_path("unclosed.html", unclosed, Durability::LOW)
            .unwrap();
        let diags = check_file(&db, unclosed_file);
        assert_eq!(diags.len(), 1);
        assert_eq!(diags[0].code, "html-syntax");
        assert_eq!(diags[0].severity, Severity::Error);
    }

    #[salsa::db]
    #[derive(Clone)]
    struct EventDb {
        storage: salsa::Storage<Self>,
        executed: Arc<Mutex<Vec<String>>>,
    }

    impl EventDb {
        fn new() -> Self {
            let executed = Arc::new(Mutex::new(Vec::new()));
            let log = Arc::clone(&executed);
            let storage = salsa::Storage::new(Some(Box::new(move |event: salsa::Event| {
                if let salsa::EventKind::WillExecute { database_key } = event.kind {
                    log.lock().unwrap().push(format!("{database_key:?}"));
                }
            })));
            Self { storage, executed }
        }

        fn take_executed(&self) -> Vec<String> {
            std::mem::take(&mut *self.executed.lock().unwrap())
        }
    }

    #[salsa::db]
    impl salsa::Database for EventDb {}

    #[salsa::db]
    impl Db for EventDb {}

    #[test]
    fn early_cutoff_skips_js_reparse_on_markup_edit() {
        let mut db = EventDb::new();
        let html_v1 = "<div>a</div><script>const x = 1;</script>";
        let file = SourceFile::new(&db, "page.html".into(), FileKind::Html, Arc::from(html_v1));

        assert!(check_file(&db, file).is_empty());
        let initial = db.take_executed();
        assert!(
            initial
                .iter()
                .any(|e| e.contains("embedded_syntax_diagnostics")),
            "expected initial embedded_syntax_diagnostics execution, got {initial:?}"
        );

        let html_v2 =
            "<section class=\"big\">\n  <p>hello</p>\n</section><script>const x = 1;</script>";
        file.set_text(&mut db).to(Arc::from(html_v2));

        assert!(check_file(&db, file).is_empty());
        let after = db.take_executed();
        assert!(
            !after
                .iter()
                .any(|e| e.contains("embedded_syntax_diagnostics")),
            "markup edit outside <script> must NOT re-execute embedded_syntax_diagnostics, got {after:?}"
        );
    }

    #[test]
    fn early_cutoff_skips_other_script_when_editing_one_script() {
        let mut db = EventDb::new();
        let html_v1 = "<script>const a = 1;</script><script>const b = 2;</script>";
        let file = SourceFile::new(&db, "two.html".into(), FileKind::Html, Arc::from(html_v1));

        assert!(check_file(&db, file).is_empty());
        let initial = db.take_executed();
        let initial_js_runs = initial
            .iter()
            .filter(|e| e.contains("embedded_syntax_diagnostics"))
            .count();
        assert_eq!(
            initial_js_runs, 2,
            "expected 2 initial runs, got {initial:?}"
        );

        let html_v2 = "<script>const a = 999;</script><script>const b = 2;</script>";
        file.set_text(&mut db).to(Arc::from(html_v2));

        assert!(check_file(&db, file).is_empty());
        let after = db.take_executed();
        let after_js_runs: Vec<&String> = after
            .iter()
            .filter(|e| e.contains("embedded_syntax_diagnostics"))
            .collect();
        assert_eq!(
            after_js_runs.len(),
            1,
            "editing <script #0> must only re-execute <script #0>, NOT <script #1>; got {after:?}"
        );
    }
}
