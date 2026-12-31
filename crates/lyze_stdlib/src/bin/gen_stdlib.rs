#![deny(unsafe_code)]

use std::fs;
use std::path::{Path, PathBuf};

use lyze_stdlib::codec::{
    decode_sources_compressed, encode_index_compressed, encode_sources_compressed,
};
use lyze_stdlib::gen_parse::Builder;
use lyze_stdlib::model::{StdlibPack, StdlibSourceFile};

fn is_overlay_name(name: &str) -> bool {
    matches!(
        name,
        "lyze.es.docs.d.ts" | "lyze.es.modern.d.ts" | "lyze.node.overlay.d.ts"
    )
}

fn collect_node_dts(dir: &Path, root: &Path, out: &mut Vec<(String, PathBuf)>) {
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    for entry in entries.flatten() {
        let path = entry.path();
        if path.is_dir() {
            let dname = entry.file_name().to_string_lossy().into_owned();
            if dname.starts_with("ts5.") || dname == "compatibility" {
                continue;
            }
            collect_node_dts(&path, root, out);
        } else if let Ok(rel) = path.strip_prefix(root) {
            let rel_str = rel.to_string_lossy().replace('\\', "/");
            if rel_str.ends_with(".d.ts") {
                if rel_str == "index.d.ts" || rel_str == "inspector.generated.d.ts" {
                    continue;
                }
                out.push((format!("node/{rel_str}"), path));
            }
        }
    }
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let force_bundle = args.iter().any(|a| a == "--from-bundle");
    let mut node_dir: Option<PathBuf> = None;
    let mut positional = Vec::new();
    let mut iter = args.iter();
    while let Some(a) = iter.next() {
        if a == "--node-dts" {
            node_dir = iter.next().map(PathBuf::from);
        } else if !a.starts_with('-') {
            positional.push(PathBuf::from(a));
        }
    }
    let dts_dir = positional
        .into_iter()
        .next()
        .unwrap_or_else(|| PathBuf::from("/tmp/ts_lib_src/dts"));

    let manifest_dir = Path::new(env!("CARGO_MANIFEST_DIR"));
    let assets_dir = manifest_dir.join("assets");
    let overlay_path = assets_dir.join("lyze.es.docs.d.ts");
    let modern_path = assets_dir.join("lyze.es.modern.d.ts");
    let node_overlay_path = assets_dir.join("lyze.node.overlay.d.ts");
    let sources_path = assets_dir.join("stdlib_sources.bin.z");

    let mut builder = Builder::new();
    let mut source_files = Vec::new();

    if force_bundle || !dts_dir.is_dir() {
        let compressed = fs::read(&sources_path)
            .unwrap_or_else(|e| panic!("failed to read {}: {e}", sources_path.display()));
        let bundle =
            decode_sources_compressed(&compressed).expect("failed to decode stdlib_sources.bin.z");
        for f in bundle.files {
            if is_overlay_name(&f.name) {
                continue;
            }
            if f.name.starts_with("node/") && node_dir.is_some() {
                continue;
            }
            let text = String::from_utf8_lossy(&f.bytes).into_owned();
            let pack = if f.name.starts_with("lib.dom") {
                StdlibPack::Dom
            } else if f.name.starts_with("node/") {
                StdlibPack::Node
            } else {
                StdlibPack::Es
            };
            builder.parse_file(&f.name, &text, pack, false);
            source_files.push(f);
        }
    } else {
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

        source_files.reserve(entries.len() + 4);
        for (name, path) in entries {
            let bytes = fs::read(&path)
                .unwrap_or_else(|e| panic!("failed to read {}: {e}", path.display()));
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
    }

    if let Some(ref nd) = node_dir
        && nd.is_dir()
    {
        let mut node_entries = Vec::new();
        collect_node_dts(nd, nd, &mut node_entries);
        node_entries.sort_by(|a, b| a.0.cmp(&b.0));
        for (name, path) in node_entries {
            let bytes = fs::read(&path)
                .unwrap_or_else(|e| panic!("failed to read {}: {e}", path.display()));
            let text = String::from_utf8_lossy(&bytes).into_owned();
            builder.parse_file(&name, &text, StdlibPack::Node, false);
            source_files.push(StdlibSourceFile {
                name: name.into(),
                bytes,
            });
        }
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

    if modern_path.is_file() {
        let modern_bytes = fs::read(&modern_path)
            .unwrap_or_else(|e| panic!("failed to read {}: {e}", modern_path.display()));
        let modern_text = String::from_utf8_lossy(&modern_bytes).into_owned();
        let modern_name = "lyze.es.modern.d.ts";
        builder.parse_file(modern_name, &modern_text, StdlibPack::Es, false);
        source_files.push(StdlibSourceFile {
            name: modern_name.into(),
            bytes: modern_bytes,
        });
    }

    if node_overlay_path.is_file() {
        let node_overlay_bytes = fs::read(&node_overlay_path)
            .unwrap_or_else(|e| panic!("failed to read {}: {e}", node_overlay_path.display()));
        let node_overlay_text = String::from_utf8_lossy(&node_overlay_bytes).into_owned();
        let node_overlay_name = "lyze.node.overlay.d.ts";
        builder.parse_file(
            node_overlay_name,
            &node_overlay_text,
            StdlibPack::Node,
            true,
        );
        source_files.push(StdlibSourceFile {
            name: node_overlay_name.into(),
            bytes: node_overlay_bytes,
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
        "generated {} interfaces, {} globals, {} aliases, {} modules, {} strings, {} files",
        index.interfaces.len(),
        index.globals.len(),
        index.aliases.len(),
        index.modules.len(),
        index.strings.len(),
        bundle.files.len()
    );
    println!(
        "stdlib_index.bin.z: {} bytes, stdlib_sources.bin.z: {} bytes",
        index_bytes.len(),
        sources_bytes.len()
    );
}
