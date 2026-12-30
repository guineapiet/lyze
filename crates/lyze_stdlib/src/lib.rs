#![deny(unsafe_code)]

pub mod codec;
#[cfg(feature = "gen")]
pub mod gen_parse;
#[cfg(feature = "gen")]
mod gen_types;
pub mod model;

use std::collections::HashSet;
use std::fs;
use std::path::PathBuf;
use std::sync::OnceLock;

use crate::codec::{decode_index_compressed, decode_sources_compressed};
use crate::model::{
    DefLoc, StdlibAlias, StdlibGlobal, StdlibIndex, StdlibInterface, StdlibMember, StdlibPack,
    StdlibSourceBundle, StdlibType,
};

const INDEX_BYTES: &[u8] = include_bytes!("../assets/stdlib_index.bin.z");
const SOURCES_BYTES: &[u8] = include_bytes!("../assets/stdlib_sources.bin.z");

pub struct StdlibRegistry {
    index: StdlibIndex,
    sources: OnceLock<Option<StdlibSourceBundle>>,
}

impl StdlibRegistry {
    pub fn global() -> &'static StdlibRegistry {
        static INSTANCE: OnceLock<StdlibRegistry> = OnceLock::new();
        INSTANCE.get_or_init(|| {
            let index = decode_index_compressed(INDEX_BYTES).unwrap_or_default();
            StdlibRegistry {
                index,
                sources: OnceLock::new(),
            }
        })
    }

    pub fn has_global(&self, name: &str, include_dom: bool) -> bool {
        self.lookup_global(name, include_dom).is_some()
    }

    pub fn global_names(&self, include_dom: bool) -> impl Iterator<Item = &str> {
        self.index
            .globals
            .iter()
            .filter(move |g| include_dom || g.pack == StdlibPack::Es)
            .map(|g| self.str_at(g.name))
    }

    pub fn lookup_global(&self, name: &str, include_dom: bool) -> Option<&StdlibGlobal> {
        let idx = self
            .index
            .globals
            .binary_search_by(|g| self.str_at(g.name).cmp(name))
            .ok()?;
        let g = &self.index.globals[idx];
        if include_dom || g.pack == StdlibPack::Es {
            Some(g)
        } else {
            None
        }
    }

    pub fn lookup_interface(&self, name: &str) -> Option<&StdlibInterface> {
        let idx = self
            .index
            .interfaces
            .binary_search_by(|i| self.str_at(i.name).cmp(name))
            .ok()?;
        Some(&self.index.interfaces[idx])
    }

    pub fn lookup_alias(&self, name: &str) -> Option<&StdlibAlias> {
        let idx = self
            .index
            .aliases
            .binary_search_by(|a| self.str_at(a.name).cmp(name))
            .ok()?;
        Some(&self.index.aliases[idx])
    }

    pub fn lookup_member(&self, interface_name: &str, member_name: &str) -> Option<&StdlibMember> {
        let mut queue = vec![interface_name];
        let mut visited = HashSet::new();
        while let Some(cur) = queue.pop() {
            if !visited.insert(cur) {
                continue;
            }
            let Some(iface) = self.lookup_interface(cur) else {
                continue;
            };
            if let Ok(idx) = iface
                .members
                .binary_search_by(|m| self.str_at(m.name).cmp(member_name))
            {
                return Some(&iface.members[idx]);
            }
            for &parent in &iface.extends {
                queue.push(self.str_at(parent));
            }
        }
        None
    }

    pub fn collect_interface_members(&self, interface_name: &str) -> Vec<&StdlibMember> {
        let mut queue = vec![interface_name];
        let mut visited_ifaces = HashSet::new();
        let mut seen_members = HashSet::new();
        let mut out = Vec::new();
        while let Some(cur) = queue.pop() {
            if !visited_ifaces.insert(cur) {
                continue;
            }
            let Some(iface) = self.lookup_interface(cur) else {
                continue;
            };
            for m in &iface.members {
                if seen_members.insert(m.name) {
                    out.push(m);
                }
            }
            for &parent in &iface.extends {
                queue.push(self.str_at(parent));
            }
        }
        out
    }

    pub fn lookup_global_static_member(
        &self,
        global_name: &str,
        member_name: &str,
        include_dom: bool,
    ) -> Option<(&StdlibType, Option<u32>, Option<DefLoc>)> {
        let g = self.lookup_global(global_name, include_dom)?;
        match &g.ty {
            StdlibType::Object(props) | StdlibType::CtorObject { props, .. } => props
                .iter()
                .find(|p| self.str_at(p.name) == member_name)
                .map(|p| (&p.ty, p.doc, p.def)),
            StdlibType::Named(iface_id) => {
                let m = self.lookup_member(self.str_at(*iface_id), member_name)?;
                Some((&m.ty, m.doc, m.def))
            }
            _ => None,
        }
    }

    pub fn collect_global_static_members(
        &self,
        global_name: &str,
        include_dom: bool,
    ) -> Vec<(u32, &StdlibType, Option<u32>)> {
        let Some(g) = self.lookup_global(global_name, include_dom) else {
            return Vec::new();
        };
        match &g.ty {
            StdlibType::Object(props) | StdlibType::CtorObject { props, .. } => {
                props.iter().map(|p| (p.name, &p.ty, p.doc)).collect()
            }
            StdlibType::Named(iface_id) => self
                .collect_interface_members(self.str_at(*iface_id))
                .into_iter()
                .map(|m| (m.name, &m.ty, m.doc))
                .collect(),
            _ => Vec::new(),
        }
    }

    pub fn str_at(&self, id: u32) -> &str {
        self.index.strings[id as usize].as_ref()
    }

    pub fn def_text(&self, def: DefLoc) -> Option<&str> {
        let filename = self.index.files.get(def.file_idx as usize)?.as_ref();
        let bundle = self
            .sources
            .get_or_init(|| decode_sources_compressed(SOURCES_BYTES))
            .as_ref()?;
        let file = bundle.files.iter().find(|f| f.name.as_ref() == filename)?;
        let slice = file.bytes.get(def.start as usize..def.end as usize)?;
        std::str::from_utf8(slice).ok()
    }

    pub fn materialize_def(&self, def: DefLoc) -> Option<(PathBuf, u32, u32)> {
        let filename = self.index.files.get(def.file_idx as usize)?.as_ref();
        let dir = cache_dir(self.index.version_hash);
        let path = dir.join(filename);
        if !path.is_file() {
            let bundle = self
                .sources
                .get_or_init(|| decode_sources_compressed(SOURCES_BYTES))
                .as_ref()?;
            let file = bundle.files.iter().find(|f| f.name.as_ref() == filename)?;
            fs::create_dir_all(&dir).ok()?;
            fs::write(&path, &file.bytes).ok()?;
        }
        Some((path, def.start, def.end))
    }
}

fn cache_dir(version_hash: u64) -> PathBuf {
    let base = std::env::var_os("XDG_CACHE_HOME")
        .filter(|v| !v.is_empty())
        .map(PathBuf::from)
        .map(|p| p.join("lyze").join("stdlib"))
        .unwrap_or_else(|| std::env::temp_dir().join("lyze-stdlib"));
    base.join(format!("{version_hash:016x}"))
}

#[cfg(test)]
mod tests {
    use std::time::Instant;

    use super::*;

    #[test]
    fn loads_fast() {
        let start = Instant::now();
        let reg = StdlibRegistry::global();
        let elapsed = start.elapsed();
        let ms = elapsed.as_secs_f64() * 1000.0;
        println!(
            "StdlibRegistry::global() loaded in {ms:.2} ms ({} globals, {} interfaces, {} aliases)",
            reg.index.globals.len(),
            reg.index.interfaces.len(),
            reg.index.aliases.len()
        );
        let max_ms = if cfg!(debug_assertions) { 500.0 } else { 50.0 };
        assert!(ms < max_ms, "expected load < {max_ms}ms, got {ms:.2}ms");
    }

    #[test]
    fn range_error_has_ctor_doc_and_def() {
        let reg = StdlibRegistry::global();
        let g = reg
            .lookup_global("RangeError", false)
            .expect("RangeError global missing");
        let ctor_inst = g.ctor_instance.expect("RangeError ctor_instance missing");
        assert_eq!(reg.str_at(ctor_inst), "RangeError");
        let doc = reg.str_at(g.doc.expect("RangeError doc missing"));
        assert!(
            doc.contains("developer.mozilla.org"),
            "expected MDN link in RangeError doc, got: {doc}"
        );
        let def = g.def.expect("RangeError def missing");
        let (path, start, end) = reg
            .materialize_def(def)
            .expect("materialize_def failed for RangeError");
        let content = fs::read_to_string(&path).expect("failed to read materialized file");
        let slice = &content[start as usize..end as usize];
        assert!(
            slice.contains("RangeError"),
            "expected RangeError in def slice: {slice}"
        );
    }

    #[test]
    fn core_es_and_dom_symbols_present() {
        let reg = StdlibRegistry::global();
        for name in [
            "HTMLCanvasElement",
            "CanvasRenderingContext2D",
            "Document",
            "Window",
            "WebSocket",
            "AudioContext",
            "IntersectionObserver",
            "AbortController",
            "Intl",
            "Array",
            "Map",
            "Promise",
            "Math",
        ] {
            let has_iface = reg.lookup_interface(name).is_some();
            let has_global = reg.lookup_global(name, true).is_some();
            assert!(has_iface || has_global, "missing stdlib symbol {name}");
        }
    }

    #[test]
    fn canvas_inherits_add_event_listener_with_doc() {
        let reg = StdlibRegistry::global();
        let member = reg
            .lookup_member("HTMLCanvasElement", "addEventListener")
            .expect("HTMLCanvasElement.addEventListener missing");
        let doc = reg.str_at(member.doc.expect("addEventListener doc missing"));
        assert!(
            doc.contains("developer.mozilla.org"),
            "expected MDN link in addEventListener doc, got: {doc}"
        );
    }

    #[test]
    fn html_element_tag_name_map_populated() {
        let reg = StdlibRegistry::global();
        for (tag, expected_iface) in [
            ("canvas", "HTMLCanvasElement"),
            ("input", "HTMLInputElement"),
            ("video", "HTMLVideoElement"),
        ] {
            let m = reg
                .lookup_member("HTMLElementTagNameMap", tag)
                .unwrap_or_else(|| panic!("missing HTMLElementTagNameMap.{tag}"));
            match m.ty {
                crate::model::StdlibType::Named(id) => {
                    assert_eq!(reg.str_at(id), expected_iface);
                }
                ref other => panic!("unexpected type for tag {tag}: {other:?}"),
            }
        }
    }

    #[test]
    fn abort_signal_timeout_has_doc_and_def() {
        let reg = StdlibRegistry::global();
        let (ty, doc_id, def) = reg
            .lookup_global_static_member("AbortSignal", "timeout", true)
            .expect("AbortSignal.timeout missing");
        assert!(matches!(ty, StdlibType::Fn(_)), "unexpected type: {ty:?}");
        let doc = reg.str_at(doc_id.expect("AbortSignal.timeout doc missing"));
        assert!(
            doc.contains("AbortSignal/timeout_static"),
            "expected AbortSignal/timeout_static MDN link, got: {doc}"
        );
        let def = def.expect("AbortSignal.timeout def missing");
        let (path, start, end) = reg
            .materialize_def(def)
            .expect("materialize_def failed for AbortSignal.timeout");
        assert!(
            path.ends_with("lib.dom.d.ts"),
            "expected lib.dom.d.ts, got: {}",
            path.display()
        );
        let content = fs::read_to_string(&path).expect("failed to read lib.dom.d.ts");
        let slice = &content[start as usize..end as usize];
        assert!(
            slice.contains("timeout"),
            "expected timeout in def slice: {slice}"
        );
    }
}
