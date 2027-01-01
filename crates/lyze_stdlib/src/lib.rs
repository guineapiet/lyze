#![deny(unsafe_code)]

pub mod codec;
mod codec_lazy;
#[cfg(feature = "gen")]
mod gen_mdn;
#[cfg(feature = "gen")]
mod gen_node;
#[cfg(feature = "gen")]
mod gen_node_finalize;
#[cfg(feature = "gen")]
pub mod gen_parse;
#[cfg(feature = "gen")]
mod gen_parse_iface;
#[cfg(feature = "gen")]
mod gen_types;
#[cfg(feature = "gen")]
mod gen_types_tp;
pub mod model;

use std::collections::HashSet;
use std::fs;
use std::path::PathBuf;
use std::sync::OnceLock;

use crate::codec::decode_sources_compressed;
use crate::codec_lazy::{LazyIndex, decode_lazy_index};
use crate::model::{
    DefLoc, StdlibAlias, StdlibGlobal, StdlibInterface, StdlibMember, StdlibModule, StdlibPack,
    StdlibSourceBundle, StdlibType,
};

const INDEX_BYTES: &[u8] = include_bytes!("../assets/stdlib_index.bin.z");
const SOURCES_BYTES: &[u8] = include_bytes!("../assets/stdlib_sources.bin.z");

pub struct StdlibRegistry {
    index: LazyIndex,
    sources: OnceLock<Option<StdlibSourceBundle>>,
}

impl StdlibRegistry {
    pub fn global() -> &'static StdlibRegistry {
        static INSTANCE: OnceLock<StdlibRegistry> = OnceLock::new();
        INSTANCE.get_or_init(|| {
            let index = decode_lazy_index(INDEX_BYTES).unwrap_or_default();
            StdlibRegistry {
                index,
                sources: OnceLock::new(),
            }
        })
    }

    pub fn counts(&self) -> (usize, usize, usize, usize) {
        (
            self.index.global_dir.len(),
            self.index.iface_dir.len(),
            self.index.alias_dir.len(),
            self.index.module_dir.len(),
        )
    }

    pub fn has_global(&self, name: &str, include_dom: bool) -> bool {
        let Ok(idx) = self
            .index
            .global_dir
            .binary_search_by(|g| self.str_at(g.name).cmp(name))
        else {
            return false;
        };
        let pack = self.index.global_dir[idx].pack;
        include_dom || pack != StdlibPack::Dom
    }

    pub fn has_global_for_packs(
        &self,
        name: &str,
        include_dom: bool,
        include_node: bool,
        include_node_cjs: bool,
    ) -> bool {
        let Ok(idx) = self
            .index
            .global_dir
            .binary_search_by(|g| self.str_at(g.name).cmp(name))
        else {
            return false;
        };
        pack_allowed(
            self.index.global_dir[idx].pack,
            include_dom,
            include_node,
            include_node_cjs,
        )
    }

    pub fn global_names(&self, include_dom: bool) -> impl Iterator<Item = &str> {
        self.index
            .global_dir
            .iter()
            .filter(move |g| include_dom || g.pack == StdlibPack::Es)
            .map(|g| self.str_at(g.name))
    }

    pub fn global_names_for_packs(
        &self,
        include_dom: bool,
        include_node: bool,
        include_node_cjs: bool,
    ) -> impl Iterator<Item = &str> {
        self.index
            .global_dir
            .iter()
            .filter(move |g| pack_allowed(g.pack, include_dom, include_node, include_node_cjs))
            .map(|g| self.str_at(g.name))
    }

    pub fn lookup_global(&self, name: &str, include_dom: bool) -> Option<&StdlibGlobal> {
        let idx = self
            .index
            .global_dir
            .binary_search_by(|g| self.str_at(g.name).cmp(name))
            .ok()?;
        let pack = self.index.global_dir[idx].pack;
        if include_dom || pack == StdlibPack::Es {
            self.index.global_at(idx)
        } else {
            None
        }
    }

    pub fn lookup_global_for_packs(
        &self,
        name: &str,
        include_dom: bool,
        include_node: bool,
        include_node_cjs: bool,
    ) -> Option<&StdlibGlobal> {
        let idx = self
            .index
            .global_dir
            .binary_search_by(|g| self.str_at(g.name).cmp(name))
            .ok()?;
        let pack = self.index.global_dir[idx].pack;
        if pack_allowed(pack, include_dom, include_node, include_node_cjs) {
            self.index.global_at(idx)
        } else {
            None
        }
    }

    pub fn lookup_interface(&self, name: &str) -> Option<&StdlibInterface> {
        let idx = self
            .index
            .iface_dir
            .binary_search_by(|i| self.str_at(i.name).cmp(name))
            .ok()?;
        self.index.interface_at(idx)
    }

    pub fn lookup_alias(&self, name: &str) -> Option<&StdlibAlias> {
        let idx = self
            .index
            .alias_dir
            .binary_search_by(|a| self.str_at(a.name).cmp(name))
            .ok()?;
        self.index.alias_at(idx)
    }

    pub fn lookup_module(&self, canonical_name: &str) -> Option<&StdlibModule> {
        let idx = self
            .index
            .module_dir
            .binary_search_by(|m| self.str_at(m.name).cmp(canonical_name))
            .ok()?;
        self.index.module_at(idx)
    }

    pub fn lookup_module_by_spec(&self, spec: &str) -> Option<&StdlibModule> {
        if let Some(stripped) = spec.strip_prefix("node:") {
            self.lookup_module(stripped)
        } else {
            let idx = self
                .index
                .module_dir
                .binary_search_by(|m| self.str_at(m.name).cmp(spec))
                .ok()?;
            if self.index.module_dir[idx].bare_allowed {
                self.index.module_at(idx)
            } else {
                None
            }
        }
    }

    pub fn lookup_bare_node_module(&self, spec: &str) -> Option<&str> {
        if spec.starts_with("node:") {
            return None;
        }
        let idx = self
            .index
            .module_dir
            .binary_search_by(|m| self.str_at(m.name).cmp(spec))
            .ok()?;
        let entry = &self.index.module_dir[idx];
        entry.bare_allowed.then(|| self.str_at(entry.name))
    }

    pub fn has_node_module_spec(&self, spec: &str) -> Option<&str> {
        let (name, is_prefixed) = match spec.strip_prefix("node:") {
            Some(s) => (s, true),
            None => (spec, false),
        };
        let idx = self
            .index
            .module_dir
            .binary_search_by(|m| self.str_at(m.name).cmp(name))
            .ok()?;
        let entry = &self.index.module_dir[idx];
        (is_prefixed || entry.bare_allowed).then(|| self.str_at(entry.name))
    }

    pub fn module_names(&self) -> impl Iterator<Item = (&str, bool)> {
        self.index
            .module_dir
            .iter()
            .map(|m| (self.str_at(m.name), m.bare_allowed))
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
            StdlibType::Named(iface_id) | StdlibType::NamedArgs(iface_id, _) => {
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
            StdlibType::Named(iface_id) | StdlibType::NamedArgs(iface_id, _) => self
                .collect_interface_members(self.str_at(*iface_id))
                .into_iter()
                .map(|m| (m.name, &m.ty, m.doc))
                .collect(),
            _ => Vec::new(),
        }
    }

    pub fn str_at(&self, id: u32) -> &str {
        self.index.str_at(id)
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
            if let Some(parent) = path.parent() {
                fs::create_dir_all(parent).ok()?;
            }
            fs::write(&path, &file.bytes).ok()?;
        }
        Some((path, def.start, def.end))
    }
}

fn pack_allowed(
    pack: StdlibPack,
    include_dom: bool,
    include_node: bool,
    include_node_cjs: bool,
) -> bool {
    match pack {
        StdlibPack::Es => true,
        StdlibPack::Dom => include_dom,
        StdlibPack::Node => include_node,
        StdlibPack::NodeCjs => include_node_cjs,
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
