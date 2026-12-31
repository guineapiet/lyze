use std::collections::{BTreeMap, HashSet};
use std::path::{Component, Path, PathBuf};
use std::sync::Arc;
use std::sync::mpsc;
use std::time::Duration;

use lyze_db::{Durability, FileKind, RootDatabase, SourceFile, canonicalize_or_normalize};
use notify::RecursiveMode;
use notify_debouncer_mini::DebouncedEventBatch;

use crate::args::CheckArgs;
use crate::{EXIT_CLEAN, EXIT_FATAL, check_and_render, discover_files};

fn is_watch_candidate(path: &Path) -> Option<FileKind> {
    if path.components().any(|component| {
        matches!(
            component,
            Component::Normal(name) if name == "node_modules" || name == ".git"
        )
    }) {
        return None;
    }
    let kind = FileKind::from_path(path)?;
    if kind.is_js_like() || kind.is_html() {
        Some(kind)
    } else {
        None
    }
}

fn apply_watch_updates(db: &mut RootDatabase, changed_paths: &[PathBuf]) -> bool {
    let mut seen: HashSet<PathBuf> = HashSet::new();
    let mut updated = false;

    for raw_path in changed_paths {
        let Some(kind) = is_watch_candidate(raw_path) else {
            continue;
        };
        let path = canonicalize_or_normalize(raw_path);
        if !seen.insert(path.clone()) {
            continue;
        }
        match std::fs::read_to_string(&path) {
            Ok(text) => {
                db.set_file(path, kind, Arc::<str>::from(text), Durability::LOW);
                updated = true;
            }
            Err(err) if err.kind() == std::io::ErrorKind::NotFound => {
                if db.file_for_path(&path).is_some() {
                    db.set_file(path, kind, Arc::<str>::from(""), Durability::LOW);
                    updated = true;
                }
            }
            Err(_) => {}
        }
    }

    updated
}

fn sync_loaded_from_paths(
    db: &RootDatabase,
    loaded: &mut BTreeMap<PathBuf, (SourceFile, Arc<str>)>,
    changed_paths: &[PathBuf],
) {
    for raw_path in changed_paths {
        if is_watch_candidate(raw_path).is_none() {
            continue;
        }
        let path = canonicalize_or_normalize(raw_path);
        if !path.is_file() {
            loaded.remove(&path);
            continue;
        }
        if let Some(file) = db.file_for_path(&path) {
            let text = file.text(db).clone();
            loaded.insert(path, (file, text));
        }
    }
}

pub(crate) fn run_watch(
    args: &CheckArgs,
    db: &mut RootDatabase,
    loaded: &mut BTreeMap<PathBuf, (SourceFile, Arc<str>)>,
) -> u8 {
    let (tx, rx) = mpsc::channel();
    let mut debouncer = match notify_debouncer_mini::new_debouncer(Duration::from_millis(150), tx) {
        Ok(debouncer) => debouncer,
        Err(err) => {
            eprintln!("error: failed to start file watcher: {err}");
            return EXIT_FATAL;
        }
    };

    for path in &args.paths {
        if let Err(err) = debouncer.watcher().watch(path, RecursiveMode::Recursive) {
            eprintln!("error: failed to watch '{}': {err}", path.display());
            return EXIT_FATAL;
        }
    }

    if !args.quiet {
        eprintln!("Watching for changes...");
    }

    while let Ok(result) = rx.recv() {
        let batch = match result {
            Ok(batch) => batch,
            Err(err) => {
                eprintln!("error: watch error: {err}");
                continue;
            }
        };
        let changed_paths: Vec<PathBuf> = match batch {
            DebouncedEventBatch::Events(events) => {
                events.into_iter().map(|event| event.path).collect()
            }
            DebouncedEventBatch::Rescan => match discover_files(&args.paths) {
                Ok(discovered) => {
                    let mut paths: Vec<PathBuf> = discovered.into_iter().map(|e| e.path).collect();
                    paths.extend(loaded.keys().cloned());
                    paths
                }
                Err(err) => {
                    eprintln!("error: failed to rescan watched paths: {err}");
                    continue;
                }
            },
            _ => continue,
        };
        if !apply_watch_updates(db, &changed_paths) {
            continue;
        }
        sync_loaded_from_paths(db, loaded, &changed_paths);
        if let Err(err) = check_and_render(db, loaded, args) {
            if err.kind() == std::io::ErrorKind::BrokenPipe {
                return EXIT_CLEAN;
            }
            eprintln!("error: failed to write output: {err}");
            return EXIT_FATAL;
        }
    }

    EXIT_CLEAN
}

#[cfg(test)]
mod tests {
    use super::*;
    use lyze_check::{CheckOptions, check_file_with_options};
    use std::time::{SystemTime, UNIX_EPOCH};

    #[test]
    fn apply_watch_updates_reloads_js_and_html_and_ignores_filtered_paths() {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let dir =
            std::env::temp_dir().join(format!("lyze_watch_unit_{}_{nanos}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();

        let js_path = dir.join("app.js");
        let html_path = dir.join("index.html");
        let nm_path = dir.join("node_modules/pkg/ignored.js");
        let css_path = dir.join("styles.css");

        std::fs::write(&js_path, "const x = ;\n").unwrap();
        std::fs::write(&html_path, "<script>const y = ;</script>\n").unwrap();
        std::fs::create_dir_all(nm_path.parent().unwrap()).unwrap();
        std::fs::write(&nm_path, "const bad = ;\n").unwrap();
        std::fs::write(&css_path, "body { color: red; }\n").unwrap();

        let mut db = RootDatabase::new();
        let js_file = db.set_file(
            js_path.clone(),
            FileKind::Js,
            Arc::<str>::from("const x = ;\n"),
            Durability::LOW,
        );
        let html_file = db.set_file(
            html_path.clone(),
            FileKind::Html,
            Arc::<str>::from("<script>const y = ;</script>\n"),
            Durability::LOW,
        );

        let options = CheckOptions::default();
        assert!(!check_file_with_options(&db.snapshot(), js_file, options).is_empty());
        assert!(!check_file_with_options(&db.snapshot(), html_file, options).is_empty());

        assert!(!apply_watch_updates(
            &mut db,
            &[nm_path.clone(), css_path.clone()],
        ));
        assert!(db.file_for_path(&nm_path).is_none());
        assert!(db.file_for_path(&css_path).is_none());

        std::fs::write(&js_path, "export const x = 1;\n").unwrap();
        std::fs::write(
            &html_path,
            "<script type=\"module\">export const y = 2;</script>\n",
        )
        .unwrap();

        assert!(apply_watch_updates(
            &mut db,
            &[js_path.clone(), html_path.clone(), nm_path, css_path],
        ));

        let snap = db.snapshot();
        assert!(check_file_with_options(&snap, js_file, options).is_empty());
        assert!(check_file_with_options(&snap, html_file, options).is_empty());
        drop(snap);

        std::fs::remove_file(&js_path).unwrap();
        assert!(apply_watch_updates(&mut db, std::slice::from_ref(&js_path)));
        assert_eq!(js_file.text(&db).as_ref(), "");

        let _ = std::fs::remove_dir_all(&dir);
    }
}
