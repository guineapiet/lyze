use lyze_db::{Durability, FileKind, LineCol, PositionEncoding, RootDatabase, SourceLineIndex};

#[test]
fn utf8_and_utf16_roundtrip_on_char_boundaries() {
    let samples = [
        "",
        "const x = 1;\nconst y = 2;\n",
        "line1\r\nline2\r\nline3",
        "const msg = \"héllo wörld — café\";\r\nconst emoji = \"🦀𝄞🚀\";\n",
        "a\u{00e9}\u{4e2d}\u{1f980}b\r\nc\u{1d11e}d\ne",
    ];

    for text in samples {
        let idx = SourceLineIndex::new(text);
        for (byte_idx, ch) in text.char_indices() {
            if ch == '\n' && byte_idx > 0 && text.as_bytes()[byte_idx - 1] == b'\r' {
                continue;
            }
            let off = byte_idx as u32;
            let lc8 = idx.line_col(off, PositionEncoding::Utf8, text);
            let rt8 = idx.offset(lc8, PositionEncoding::Utf8, text);
            assert_eq!(rt8, off, "UTF-8 roundtrip mismatch for {text:?} at {off}");

            let lc16 = idx.line_col(off, PositionEncoding::Utf16, text);
            let rt16 = idx.offset(lc16, PositionEncoding::Utf16, text);
            assert_eq!(rt16, off, "UTF-16 roundtrip mismatch for {text:?} at {off}");
        }
    }
}

#[test]
fn mid_surrogate_and_inverted_edit_ranges_stay_safe() {
    let text = "const e = \"🦀\";\nnext();";
    let idx = SourceLineIndex::new(text);
    let crab_byte = text.find('🦀').unwrap();
    let crab_lc = idx.line_col(crab_byte as u32, PositionEncoding::Utf16, text);
    let mid_surrogate = LineCol {
        line: crab_lc.line,
        col: crab_lc.col + 1,
    };
    let clamped = idx.offset(mid_surrogate, PositionEncoding::Utf16, text);
    assert!(text.is_char_boundary(clamped as usize));
    assert_eq!(clamped as usize, crab_byte);

    let after_inverted = SourceLineIndex::apply_incremental_edit(
        "abcdef",
        LineCol { line: 0, col: 4 },
        LineCol { line: 0, col: 1 },
        PositionEncoding::Utf16,
        "X",
    );
    assert_eq!(after_inverted, "abcdXef");
}

#[test]
fn html_script_offset_translation_roundtrip() {
    let html = "<!doctype html>\n<html><body>\n<script type=\"module\">\nconst s = \"🦀\";\ns.toUpperCase();\n</script>\n</body></html>";
    let start_tag = "<script type=\"module\">\n";
    let base = html.find(start_tag).unwrap() + start_tag.len();
    let end = html.find("</script>").unwrap();
    let script = &html[base..end];
    let html_idx = SourceLineIndex::new(html);
    let script_idx = SourceLineIndex::new(script);

    for (local_byte, _) in script.char_indices() {
        let host_byte = base + local_byte;
        assert!(host_byte <= end && end <= html.len());
        assert_eq!(host_byte - base, local_byte);
        let lc_host = html_idx.line_col(host_byte as u32, PositionEncoding::Utf16, html);
        let rt_host = html_idx.offset(lc_host, PositionEncoding::Utf16, html);
        assert_eq!(rt_host as usize, host_byte);
        let lc_local = script_idx.line_col(local_byte as u32, PositionEncoding::Utf16, script);
        let rt_local = script_idx.offset(lc_local, PositionEncoding::Utf16, script);
        assert_eq!(rt_local as usize, local_byte);
    }
}

#[test]
fn multi_edit_sequence_preserves_valid_utf8() {
    let mut text = String::from("const a = \"🦀\";\r\nconst b = 1;\n");
    let edits = [
        (
            LineCol { line: 0, col: 11 },
            LineCol { line: 0, col: 13 },
            "𝄞",
        ),
        (
            LineCol { line: 1, col: 10 },
            LineCol { line: 1, col: 11 },
            "42",
        ),
        (
            LineCol { line: 0, col: 0 },
            LineCol { line: 0, col: 5 },
            "let",
        ),
    ];
    for (s, e, rep) in edits {
        text = SourceLineIndex::apply_incremental_edit(&text, s, e, PositionEncoding::Utf16, rep);
        let idx = SourceLineIndex::new(&text);
        let end_lc = idx.line_col(text.len() as u32, PositionEncoding::Utf16, &text);
        let _ = idx.offset(end_lc, PositionEncoding::Utf16, &text);
    }
    assert_eq!(text, "let a = \"𝄞\";\r\nconst b = 42;\n");

    let mut db = RootDatabase::default();
    let f = db.set_file("/test.js", FileKind::Js, text.clone(), Durability::LOW);
    assert_eq!(f.text(&db).as_ref(), text.as_str());
}
