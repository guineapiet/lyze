use std::path::Path;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::thread;

use lyze_db::{
    Db, Durability, FileKind, JsUnit, LineCol, PositionEncoding, RootDatabase, ScriptId,
    SourceFile, SourceLineIndex, line_index,
};

#[test]
fn file_kind_from_path_variants() {
    let cases = [
        ("app.js", Some(FileKind::Js)),
        ("app.mjs", Some(FileKind::Js)),
        ("app.cjs", Some(FileKind::Js)),
        ("component.jsx", Some(FileKind::Jsx)),
        ("types.d.ts", Some(FileKind::Dts)),
        ("types.d.mts", Some(FileKind::Dts)),
        ("types.d.cts", Some(FileKind::Dts)),
        ("index.html", Some(FileKind::Html)),
        ("index.htm", Some(FileKind::Html)),
        ("INDEX.HTML", Some(FileKind::Html)),
        ("TYPES.D.TS", Some(FileKind::Dts)),
        ("APP.MJS", Some(FileKind::Js)),
        ("style.css", None),
        ("data.json", None),
        ("README", None),
    ];

    for (path, expected) in cases {
        assert_eq!(
            FileKind::from_path(Path::new(path)),
            expected,
            "unexpected FileKind for {path}"
        );
    }

    assert!(FileKind::Html.is_html());
    assert!(!FileKind::Js.is_html());
    assert!(FileKind::Js.is_js_like());
    assert!(FileKind::Jsx.is_js_like());
    assert!(!FileKind::Html.is_js_like());
    assert!(!FileKind::Dts.is_js_like());
}

#[test]
fn line_index_empty_and_eof() {
    let text = "";
    let idx = SourceLineIndex::new(text);
    for enc in [PositionEncoding::Utf8, PositionEncoding::Utf16] {
        assert_eq!(idx.line_col(0, enc, text), LineCol { line: 0, col: 0 });
        assert_eq!(idx.line_col(99, enc, text), LineCol { line: 0, col: 0 });
        assert_eq!(idx.offset(LineCol { line: 0, col: 0 }, enc, text), 0);
        assert_eq!(idx.offset(LineCol { line: 5, col: 10 }, enc, text), 0);
    }
}

#[test]
fn line_index_round_trip_ascii_cjk_emoji_crlf() {
    let text = "a😀中b\r\nx🚀y";
    let idx = SourceLineIndex::new(text);

    for (byte_offset, ch) in text.char_indices() {
        if ch == '\n' && byte_offset > 0 && text.as_bytes()[byte_offset - 1] == b'\r' {
            continue;
        }
        let off = byte_offset as u32;
        for enc in [PositionEncoding::Utf8, PositionEncoding::Utf16] {
            let lc = idx.line_col(off, enc, text);
            assert_eq!(
                idx.offset(lc, enc, text),
                off,
                "round-trip failed for offset {off} ({enc:?}) -> {lc:?}"
            );
        }
    }

    let cjk_offset = text.find('中').unwrap() as u32;
    assert_eq!(
        idx.line_col(cjk_offset, PositionEncoding::Utf8, text),
        LineCol { line: 0, col: 5 }
    );
    assert_eq!(
        idx.line_col(cjk_offset, PositionEncoding::Utf16, text),
        LineCol { line: 0, col: 3 }
    );

    let y_offset = text.find('y').unwrap() as u32;
    assert_eq!(
        idx.line_col(y_offset, PositionEncoding::Utf8, text),
        LineCol { line: 1, col: 5 }
    );
    assert_eq!(
        idx.line_col(y_offset, PositionEncoding::Utf16, text),
        LineCol { line: 1, col: 3 }
    );

    let eof = text.len() as u32;
    assert_eq!(
        idx.line_col(eof, PositionEncoding::Utf8, text),
        LineCol { line: 1, col: 6 }
    );
    assert_eq!(
        idx.line_col(eof, PositionEncoding::Utf16, text),
        LineCol { line: 1, col: 4 }
    );
}

#[test]
fn line_index_clamping_never_panics() {
    let text = "hi 😀!\r\nsecond";
    let idx = SourceLineIndex::new(text);

    let emoji_start = text.find('😀').unwrap() as u32;
    for mid in (emoji_start + 1)..(emoji_start + 4) {
        let lc_utf8 = idx.line_col(mid, PositionEncoding::Utf8, text);
        assert_eq!(
            lc_utf8,
            LineCol {
                line: 0,
                col: emoji_start
            }
        );
        let lc_utf16 = idx.line_col(mid, PositionEncoding::Utf16, text);
        assert_eq!(lc_utf16, LineCol { line: 0, col: 3 });
    }

    assert_eq!(
        idx.offset(LineCol { line: 0, col: 4 }, PositionEncoding::Utf16, text),
        emoji_start
    );

    let eof = text.len() as u32;
    assert_eq!(
        idx.line_col(u32::MAX, PositionEncoding::Utf8, text),
        idx.line_col(eof, PositionEncoding::Utf8, text)
    );

    assert_eq!(
        idx.offset(LineCol { line: 999, col: 0 }, PositionEncoding::Utf16, text),
        eof
    );

    let crlf = "abc\r\ndef";
    let crlf_idx = SourceLineIndex::new(crlf);
    for enc in [PositionEncoding::Utf8, PositionEncoding::Utf16] {
        assert_eq!(crlf_idx.offset(LineCol { line: 0, col: 999 }, enc, crlf), 3);
    }
}

#[test]
fn apply_incremental_edit_utf8_and_utf16_emoji_crlf() {
    let text = "const a = \"😀\";\r\nconst b = 1;";

    let edited_u16 = SourceLineIndex::apply_incremental_edit(
        text,
        LineCol { line: 0, col: 11 },
        LineCol { line: 0, col: 13 },
        PositionEncoding::Utf16,
        "🎉",
    );
    assert_eq!(edited_u16, "const a = \"🎉\";\r\nconst b = 1;");

    let edited_u8 = SourceLineIndex::apply_incremental_edit(
        text,
        LineCol { line: 1, col: 10 },
        LineCol { line: 1, col: 11 },
        PositionEncoding::Utf8,
        "42",
    );
    assert_eq!(edited_u8, "const a = \"😀\";\r\nconst b = 42;");

    let edited_rev = SourceLineIndex::apply_incremental_edit(
        "abc",
        LineCol { line: 0, col: 3 },
        LineCol { line: 0, col: 1 },
        PositionEncoding::Utf8,
        "X",
    );
    assert_eq!(edited_rev, "abcX");
}

#[test]
fn root_database_crud_durability_and_js_unit() {
    let mut db = RootDatabase::new();

    let js = db
        .set_file_from_path("/app/main.js", "const x = 1;", Durability::LOW)
        .expect("js file should be recognized");
    let html = db
        .set_file_from_path(
            "/app/index.html",
            "<script>let a = 1;</script>",
            Durability::LOW,
        )
        .expect("html file should be recognized");
    let _dts = db.set_file(
        "/app/lib.d.ts",
        FileKind::Dts,
        "declare const x: number;",
        Durability::HIGH,
    );
    assert!(
        db.set_file_from_path("/app/style.css", "body {}", Durability::LOW)
            .is_none()
    );

    assert_eq!(db.file_for_path(Path::new("/app/main.js")), Some(js));
    assert_eq!(db.all_files().len(), 3);

    let js_updated = db.set_file(
        "/app/main.js",
        FileKind::Js,
        "const x = 2;",
        Durability::MEDIUM,
    );
    assert_eq!(js, js_updated);
    assert_eq!(js.text(&db).as_ref(), "const x = 2;");

    let li = line_index(&db, js);
    assert_eq!(
        li.line_col(10, PositionEncoding::Utf8, js.text(&db)),
        LineCol { line: 0, col: 10 }
    );

    assert_eq!(
        JsUnit::Embedded {
            host: html,
            script: ScriptId(0)
        },
        JsUnit::Embedded {
            host: html,
            script: ScriptId(0)
        }
    );
}

#[test]
fn root_database_parallel_snapshots() {
    let mut db = RootDatabase::new();
    let f1 = db.set_file("/a.js", FileKind::Js, "line0\nline1", Durability::LOW);
    let f2 = db.set_file(
        "/b.html",
        FileKind::Html,
        "<script>1</script>",
        Durability::LOW,
    );

    let handles: Vec<_> = (0..4)
        .map(|_| {
            let snap = db.snapshot();
            thread::spawn(move || {
                let li1 = line_index(&snap, f1);
                let li2 = line_index(&snap, f2);
                assert_eq!(
                    li1.line_col(6, PositionEncoding::Utf8, f1.text(&snap)),
                    LineCol { line: 1, col: 0 }
                );
                assert_eq!(
                    li2.line_col(8, PositionEncoding::Utf8, f2.text(&snap)),
                    LineCol { line: 0, col: 8 }
                );
            })
        })
        .collect();

    for h in handles {
        h.join().expect("snapshot worker thread panicked");
    }
}

static SUMMARY_RUNS: AtomicUsize = AtomicUsize::new(0);
static DOWNSTREAM_RUNS: AtomicUsize = AtomicUsize::new(0);

#[salsa::tracked(returns(copy))]
fn trimmed_len(db: &dyn Db, file: SourceFile) -> usize {
    SUMMARY_RUNS.fetch_add(1, Ordering::Relaxed);
    file.text(db).trim().len()
}

#[salsa::tracked(returns(copy))]
fn downstream_double(db: &dyn Db, file: SourceFile) -> usize {
    DOWNSTREAM_RUNS.fetch_add(1, Ordering::Relaxed);
    trimmed_len(db, file) * 2
}

#[test]
fn salsa_early_cutoff_skips_downstream_on_equal_intermediate() {
    SUMMARY_RUNS.store(0, Ordering::Relaxed);
    DOWNSTREAM_RUNS.store(0, Ordering::Relaxed);

    let mut db = RootDatabase::new();
    let file = db.set_file("/cutoff.js", FileKind::Js, "const a = 1;", Durability::LOW);

    assert_eq!(downstream_double(&db, file), 24);
    assert_eq!(SUMMARY_RUNS.load(Ordering::Relaxed), 1);
    assert_eq!(DOWNSTREAM_RUNS.load(Ordering::Relaxed), 1);

    db.set_file(
        "/cutoff.js",
        FileKind::Js,
        "   const a = 1;  \n",
        Durability::LOW,
    );
    assert_eq!(downstream_double(&db, file), 24);
    assert_eq!(SUMMARY_RUNS.load(Ordering::Relaxed), 2);
    assert_eq!(DOWNSTREAM_RUNS.load(Ordering::Relaxed), 1);

    db.set_file(
        "/cutoff.js",
        FileKind::Js,
        "const a = 123;",
        Durability::LOW,
    );
    assert_eq!(downstream_double(&db, file), 28);
    assert_eq!(SUMMARY_RUNS.load(Ordering::Relaxed), 3);
    assert_eq!(DOWNSTREAM_RUNS.load(Ordering::Relaxed), 2);
}
