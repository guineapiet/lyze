#![deny(unsafe_code)]

use std::fs;
use std::path::{Path, PathBuf};

use lyze_stdlib::codec::{encode_index_compressed, encode_sources_compressed};
use lyze_stdlib::gen_parse::Builder;
use lyze_stdlib::model::{StdlibPack, StdlibSourceFile};

fn main() {
    let dts_dir = std::env::args()
        .nth(1)
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from("/tmp/ts_lib_src/dts"));

    let manifest_dir = Path::new(env!("CARGO_MANIFEST_DIR"));
    let assets_dir = manifest_dir.join("assets");
    let overlay_path = assets_dir.join("lyze.es.docs.d.ts");

    let mut entries: Vec<(String, PathBuf)> = fs::read_dir(&dts_dir)
        .unwrap_or_else(|e| panic!("failed to read {}: {e}", dts_dir.display()))
        .filter_map(|e| e.ok())
        .filter_map(|e| {
            let name = e.file_name().to_string_lossy().into_owned();
            if name.ends_with(".d.ts") {
                Some((name, e.path()))
            } else {
                None
            }
        })
        .collect();
    entries.sort_by(|a, b| a.0.cmp(&b.0));

    let mut builder = Builder::new();
    let mut source_files = Vec::with_capacity(entries.len() + 1);

    for (name, path) in entries {
        let bytes =
            fs::read(&path).unwrap_or_else(|e| panic!("failed to read {}: {e}", path.display()));
        let text = String::from_utf8_lossy(&bytes).into_owned();
        let pack = if name.starts_with("lib.dom") {
            StdlibPack::Dom
        } else {
            StdlibPack::Es
        };
        builder.parse_file(&name, &text, pack, false);
        source_files.push(StdlibSourceFile {
            name: name.into(),
            bytes,
        });
    }

    if overlay_path.is_file() {
        let overlay_bytes = fs::read(&overlay_path)
            .unwrap_or_else(|e| panic!("failed to read {}: {e}", overlay_path.display()));
        let overlay_text = String::from_utf8_lossy(&overlay_bytes).into_owned();
        let overlay_name = "lyze.es.docs.d.ts";
        builder.parse_file(overlay_name, &overlay_text, StdlibPack::Es, true);
        source_files.push(StdlibSourceFile {
            name: overlay_name.into(),
            bytes: overlay_bytes,
        });
    }

    let (index, bundle) = builder.finish(source_files);

    let index_bytes = encode_index_compressed(&index);
    let sources_bytes = encode_sources_compressed(&bundle);

    let index_out = assets_dir.join("stdlib_index.bin.z");
    let sources_out = assets_dir.join("stdlib_sources.bin.z");
    fs::write(&index_out, &index_bytes).expect("failed to write stdlib_index.bin.z");
    fs::write(&sources_out, &sources_bytes).expect("failed to write stdlib_sources.bin.z");

    println!(
        "generated {} interfaces, {} globals, {} aliases, {} strings, {} files",
        index.interfaces.len(),
        index.globals.len(),
        index.aliases.len(),
        index.strings.len(),
        bundle.files.len()
    );
    println!(
        "stdlib_index.bin.z: {} bytes, stdlib_sources.bin.z: {} bytes",
        index_bytes.len(),
        sources_bytes.len()
    );
}
