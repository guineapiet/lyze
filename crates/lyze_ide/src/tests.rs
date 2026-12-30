use std::path::PathBuf;

use lyze_db::{FileKind, RootDatabase, SourceFile};

use crate::{completions, find_references, goto_definition, hover, signature_help};

#[test]
fn utf8_multibyte_offsets_never_panic() {
    let text = "const café = \"🚀\";\nconsole.log(café.toUpperCase());\nconst arr = [1, 2];\narr.map((x) => x + 1);\n";
    let db = RootDatabase::new();
    let file = SourceFile::new(&db, PathBuf::from("/utf8.js"), FileKind::Js, text.into());
    for offset in 0..=(text.len() as u32) {
        let _ = completions(&db, file, offset);
        let _ = hover(&db, file, offset);
        let _ = goto_definition(&db, file, offset);
        let _ = find_references(&db, file, offset);
        let _ = signature_help(&db, file, offset);
    }
}
