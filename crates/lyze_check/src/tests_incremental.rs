use std::sync::{Arc, Mutex};

use lyze_db::{Durability, RootDatabase, Setter};

use super::*;

#[salsa::db]
#[derive(Clone)]
struct EventDb {
    storage: salsa::Storage<Self>,
    executed: Arc<Mutex<Vec<String>>>,
    files: Arc<std::sync::RwLock<std::collections::HashMap<std::path::PathBuf, SourceFile>>>,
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
        Self {
            storage,
            executed,
            files: Arc::new(std::sync::RwLock::new(std::collections::HashMap::new())),
        }
    }

    fn register(&self, file: SourceFile) {
        let norm = lyze_db::normalize_path(file.path(self));
        self.files.write().unwrap().insert(norm, file);
    }

    fn take_executed(&self) -> Vec<String> {
        std::mem::take(&mut *self.executed.lock().unwrap())
    }
}

#[salsa::db]
impl salsa::Database for EventDb {}

#[salsa::db]
impl Db for EventDb {
    fn file_for_path(&self, path: &std::path::Path) -> Option<SourceFile> {
        let norm = lyze_db::normalize_path(path);
        self.files.read().unwrap().get(&norm).copied()
    }

    fn all_files(&self) -> Vec<SourceFile> {
        self.files.read().unwrap().values().copied().collect()
    }
}

#[test]
fn early_cutoff_skips_js_reparse_on_markup_edit() {
    let mut db = EventDb::new();
    let html_v1 = "<div>a</div><script>const x = 1;</script>";
    let file = SourceFile::new(&db, "page.html".into(), FileKind::Html, Arc::from(html_v1));

    assert!(check_file(&db, file).is_empty());
    let initial = db.take_executed();
    assert!(
        initial.iter().any(|e| e.contains("lower_embedded_raw")),
        "expected initial lower_embedded_raw execution, got {initial:?}"
    );

    let html_v2 =
        "<section class=\"big\">\n  <p>hello</p>\n</section><script>const x = 1;</script>";
    file.set_text(&mut db).to(Arc::from(html_v2));

    assert!(check_file(&db, file).is_empty());
    let after = db.take_executed();
    assert!(
        !after.iter().any(|e| e.contains("lower_embedded_raw")),
        "markup edit outside <script> must NOT re-execute lower_embedded_raw, got {after:?}"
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
        .filter(|e| e.contains("lower_embedded_raw"))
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
        .filter(|e| e.contains("lower_embedded_raw"))
        .collect();
    assert_eq!(
        after_js_runs.len(),
        1,
        "editing <script #0> must only re-execute <script #0>, NOT <script #1>; got {after:?}"
    );
}

#[test]
fn early_cutoff_skips_importmap_reparse_on_markup_edit() {
    let mut db = EventDb::new();
    let html_v1 =
        r#"<div>a</div><script type="importmap">{ "imports": { "a": "./a.js" } }</script>"#;
    let file = SourceFile::new(&db, "map.html".into(), FileKind::Html, Arc::from(html_v1));

    assert!(check_file(&db, file).is_empty());
    let initial = db.take_executed();
    assert!(
        initial.iter().any(|e| e.contains("parse_importmap_raw")),
        "expected initial parse_importmap_raw execution, got {initial:?}"
    );

    let html_v2 = r#"<main><p>changed</p></main><script type="importmap">{ "imports": { "a": "./a.js" } }</script>"#;
    file.set_text(&mut db).to(Arc::from(html_v2));

    assert!(check_file(&db, file).is_empty());
    let after = db.take_executed();
    assert!(
        !after.iter().any(|e| e.contains("parse_importmap_raw")),
        "markup edit outside <script type=\"importmap\"> must NOT re-execute parse_importmap_raw, got {after:?}"
    );
}

#[test]
fn early_cutoff_skips_importer_recheck_on_body_only_edit() {
    let mut db = EventDb::new();
    let util = SourceFile::new(
        &db,
        "/util.js".into(),
        FileKind::Js,
        Arc::from("export function add(a = 0, b = 0) { const x = 1; return a + b; }"),
    );
    let main = SourceFile::new(
        &db,
        "/main.js".into(),
        FileKind::Js,
        Arc::from("import { add } from './util.js'; export const sum = add(1, 2);"),
    );
    db.register(util);
    db.register(main);

    let host_ctx = host_context_for_file(&db, main);
    assert!(check_file(&db, main).is_empty());
    let s1 = (*module_summary(&db, util, host_ctx)).clone();
    let _ = module_summary(&db, main, host_ctx);
    let initial = db.take_executed();
    assert!(
        initial.iter().any(|e| e.contains("module_summary")),
        "expected initial module_summary execution, got {initial:?}"
    );

    util.set_text(&mut db).to(Arc::from(
        "export function add(a = 0, b = 0) { const x = 999; return a + b; }",
    ));

    assert!(check_file(&db, main).is_empty());
    let host_ctx = host_context_for_file(&db, main);
    let s2 = (*module_summary(&db, util, host_ctx)).clone();
    let _ = module_summary(&db, main, host_ctx);
    assert_eq!(s1, s2);
    let after = db.take_executed();
    let summary_runs: Vec<&String> = after
        .iter()
        .filter(|e| e.contains("module_summary"))
        .collect();
    assert_eq!(
        summary_runs.len(),
        1,
        "body-only edit in util.js must only re-run module_summary(util.js), NOT module_summary(main.js); got {after:?}"
    );
}

#[test]
fn circular_esm_imports_converge_without_panic() {
    let mut db = RootDatabase::new();
    let a = db
        .set_file_from_path(
            "/a.js",
            "import { b } from './b.js'; export const a = 1; export function getB() { return b; }",
            Durability::LOW,
        )
        .unwrap();
    let b = db
        .set_file_from_path(
            "/b.js",
            "import { a } from './a.js'; export const b = 'hi'; export function getA() { return a; }",
            Durability::LOW,
        )
        .unwrap();

    let diags_a = check_file(&db, a);
    let diags_b = check_file(&db, b);
    assert!(diags_a.is_empty(), "{diags_a:?}");
    assert!(diags_b.is_empty(), "{diags_b:?}");
}

#[test]
fn slice3_early_cutoff_on_console_and_throw_message_edit() {
    let mut db = EventDb::new();
    let math = SourceFile::new(
        &db,
        "/math.js".into(),
        FileKind::Js,
        Arc::from(
            "export function divide(a, b) { console.debug('div', a, b); if (typeof a !== 'number' || typeof b !== 'number') throw new TypeError('nums'); if (b === 0) throw new RangeError('div by zero'); return a / b; }",
        ),
    );
    let app = SourceFile::new(
        &db,
        "/app.js".into(),
        FileKind::Js,
        Arc::from("import { divide } from './math.js'; export const x = divide(10, 2);"),
    );
    db.register(math);
    db.register(app);

    let host_ctx = host_context_for_file(&db, app);
    assert!(check_file(&db, app).is_empty());
    let s1 = (*module_summary(&db, math, host_ctx)).clone();
    let _ = module_summary(&db, app, host_ctx);
    let _ = db.take_executed();

    math.set_text(&mut db).to(Arc::from(
        "export function divide(a, b) { console.log('updated debug'); if (typeof a !== 'number' || typeof b !== 'number') throw new TypeError('must be numbers'); if (b === 0) throw new RangeError('cannot divide by 0'); return a / b; }",
    ));

    assert!(check_file(&db, app).is_empty());
    let host_ctx = host_context_for_file(&db, app);
    let s2 = (*module_summary(&db, math, host_ctx)).clone();
    let _ = module_summary(&db, app, host_ctx);
    assert_eq!(s1, s2);
    let after = db.take_executed();
    let summary_runs: Vec<&String> = after
        .iter()
        .filter(|e| e.contains("module_summary"))
        .collect();
    assert_eq!(
        summary_runs.len(),
        1,
        "editing console/throw message must preserve early cutoff; got {after:?}"
    );
}
