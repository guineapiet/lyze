use std::sync::OnceLock;

use miniz_oxide::inflate::decompress_to_vec_zlib;

use crate::codec::{INDEX_MAGIC, Reader};
use crate::model::{StdlibAlias, StdlibGlobal, StdlibInterface, StdlibModule, StdlibPack};

#[derive(Copy, Clone, Debug)]
pub(crate) struct DirEntry {
    pub(crate) name: u32,
    pub(crate) pack: StdlibPack,
    pub(crate) offset: u32,
}

#[derive(Copy, Clone, Debug)]
pub(crate) struct ModuleDirEntry {
    pub(crate) name: u32,
    pub(crate) bare_allowed: bool,
    pub(crate) offset: u32,
}

pub(crate) struct LazyIndex {
    bytes: Box<[u8]>,
    pub(crate) version_hash: u64,
    str_data_start: usize,
    str_offsets: Box<[u32]>,
    pub(crate) files: Box<[Box<str>]>,
    pub(crate) iface_dir: Box<[DirEntry]>,
    iface_cache: Box<[OnceLock<StdlibInterface>]>,
    pub(crate) global_dir: Box<[DirEntry]>,
    global_cache: Box<[OnceLock<StdlibGlobal>]>,
    pub(crate) alias_dir: Box<[DirEntry]>,
    alias_cache: Box<[OnceLock<StdlibAlias>]>,
    pub(crate) module_dir: Box<[ModuleDirEntry]>,
    module_cache: Box<[OnceLock<StdlibModule>]>,
}

impl Default for LazyIndex {
    fn default() -> Self {
        Self {
            bytes: Box::new([]),
            version_hash: 0,
            str_data_start: 0,
            str_offsets: Box::new([0]),
            files: Box::new([]),
            iface_dir: Box::new([]),
            iface_cache: Box::new([]),
            global_dir: Box::new([]),
            global_cache: Box::new([]),
            alias_dir: Box::new([]),
            alias_cache: Box::new([]),
            module_dir: Box::new([]),
            module_cache: Box::new([]),
        }
    }
}

fn read_pack_u8(b: u8) -> Option<StdlibPack> {
    match b {
        0 => Some(StdlibPack::Es),
        1 => Some(StdlibPack::Dom),
        2 => Some(StdlibPack::Node),
        3 => Some(StdlibPack::NodeCjs),
        _ => None,
    }
}

fn read_dir(bytes: &[u8], offset: usize) -> Option<Box<[DirEntry]>> {
    let mut r = Reader::new(bytes, offset);
    let count = r.read_u32_le()? as usize;
    let mut out = Vec::with_capacity(count);
    for _ in 0..count {
        let name = r.read_u32_le()?;
        let pack_b = r.read_fixed::<1>()?[0];
        let pack = read_pack_u8(pack_b)?;
        let entry_off = r.read_u32_le()?;
        out.push(DirEntry {
            name,
            pack,
            offset: entry_off,
        });
    }
    Some(out.into_boxed_slice())
}

fn read_module_dir(bytes: &[u8], offset: usize) -> Option<Box<[ModuleDirEntry]>> {
    let mut r = Reader::new(bytes, offset);
    let count = r.read_u32_le()? as usize;
    let mut out = Vec::with_capacity(count);
    for _ in 0..count {
        let name = r.read_u32_le()?;
        let bare_b = r.read_fixed::<1>()?[0];
        let bare_allowed = bare_b != 0;
        let entry_off = r.read_u32_le()?;
        out.push(ModuleDirEntry {
            name,
            bare_allowed,
            offset: entry_off,
        });
    }
    Some(out.into_boxed_slice())
}

fn empty_locks<T>(len: usize) -> Box<[OnceLock<T>]> {
    let mut v = Vec::with_capacity(len);
    for _ in 0..len {
        v.push(OnceLock::new());
    }
    v.into_boxed_slice()
}

pub(crate) fn decode_lazy_index(compressed: &[u8]) -> Option<LazyIndex> {
    let raw = decompress_to_vec_zlib(compressed).ok()?;
    let bytes = raw.into_boxed_slice();
    let mut r = Reader::new(&bytes, 0);
    let magic = r.read_fixed::<4>()?;
    if &magic != INDEX_MAGIC {
        return None;
    }
    let version_hash = r.read_u64()?;
    let str_table_off = r.read_u32_le()? as usize;
    let files_off = r.read_u32_le()? as usize;
    let iface_dir_off = r.read_u32_le()? as usize;
    let global_dir_off = r.read_u32_le()? as usize;
    let alias_dir_off = r.read_u32_le()? as usize;
    let module_dir_off = r.read_u32_le()? as usize;

    let mut sr = Reader::new(&bytes, str_table_off);
    let str_count = sr.read_u32_le()? as usize;
    let str_data_len = sr.read_u32_le()? as usize;
    let mut str_offsets = Vec::with_capacity(str_count + 1);
    for _ in 0..=str_count {
        str_offsets.push(sr.read_u32_le()?);
    }
    let str_data_start = str_table_off + 8 + (str_count + 1) * 4;
    let str_data_end = str_data_start.checked_add(str_data_len)?;
    if str_data_end > bytes.len() {
        return None;
    }
    let _ = std::str::from_utf8(&bytes[str_data_start..str_data_end]).ok()?;

    let mut fr = Reader::new(&bytes, files_off);
    let file_count = {
        let mut c = 0u32;
        let mut shift = 0u32;
        loop {
            let b = fr.read_fixed::<1>()?[0];
            c |= u32::from(b & 0x7f).checked_shl(shift)?;
            if b & 0x80 == 0 {
                break c as usize;
            }
            shift += 7;
            if shift >= 35 {
                return None;
            }
        }
    };
    let mut files = Vec::with_capacity(file_count);
    for _ in 0..file_count {
        files.push(fr.read_str()?);
    }

    let iface_dir = read_dir(&bytes, iface_dir_off)?;
    let global_dir = read_dir(&bytes, global_dir_off)?;
    let alias_dir = read_dir(&bytes, alias_dir_off)?;
    let module_dir = read_module_dir(&bytes, module_dir_off)?;

    let iface_cache = empty_locks(iface_dir.len());
    let global_cache = empty_locks(global_dir.len());
    let alias_cache = empty_locks(alias_dir.len());
    let module_cache = empty_locks(module_dir.len());

    Some(LazyIndex {
        bytes,
        version_hash,
        str_data_start,
        str_offsets: str_offsets.into_boxed_slice(),
        files: files.into_boxed_slice(),
        iface_dir,
        iface_cache,
        global_dir,
        global_cache,
        alias_dir,
        alias_cache,
        module_dir,
        module_cache,
    })
}

impl LazyIndex {
    pub(crate) fn str_at(&self, id: u32) -> &str {
        let i = id as usize;
        let Some(&start_rel) = self.str_offsets.get(i) else {
            return "";
        };
        let Some(&end_rel) = self.str_offsets.get(i + 1) else {
            return "";
        };
        let start = self.str_data_start + start_rel as usize;
        let end = self.str_data_start + end_rel as usize;
        self.bytes
            .get(start..end)
            .and_then(|s| std::str::from_utf8(s).ok())
            .unwrap_or("")
    }

    pub(crate) fn interface_at(&self, idx: usize) -> Option<&StdlibInterface> {
        let entry = self.iface_dir.get(idx)?;
        let slot = self.iface_cache.get(idx)?;
        if let Some(val) = slot.get() {
            return Some(val);
        }
        let decoded = Reader::new(&self.bytes, entry.offset as usize).read_interface()?;
        Some(slot.get_or_init(|| decoded))
    }

    pub(crate) fn global_at(&self, idx: usize) -> Option<&StdlibGlobal> {
        let entry = self.global_dir.get(idx)?;
        let slot = self.global_cache.get(idx)?;
        if let Some(val) = slot.get() {
            return Some(val);
        }
        let decoded = Reader::new(&self.bytes, entry.offset as usize).read_global()?;
        Some(slot.get_or_init(|| decoded))
    }

    pub(crate) fn alias_at(&self, idx: usize) -> Option<&StdlibAlias> {
        let entry = self.alias_dir.get(idx)?;
        let slot = self.alias_cache.get(idx)?;
        if let Some(val) = slot.get() {
            return Some(val);
        }
        let decoded = Reader::new(&self.bytes, entry.offset as usize).read_alias()?;
        Some(slot.get_or_init(|| decoded))
    }

    pub(crate) fn module_at(&self, idx: usize) -> Option<&StdlibModule> {
        let entry = self.module_dir.get(idx)?;
        let slot = self.module_cache.get(idx)?;
        if let Some(val) = slot.get() {
            return Some(val);
        }
        let decoded = Reader::new(&self.bytes, entry.offset as usize).read_module()?;
        Some(slot.get_or_init(|| decoded))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn decode_lazy_index_handles_malformed_and_truncated_bytes() {
        assert!(decode_lazy_index(&[]).is_none());
        assert!(decode_lazy_index(b"not zlib").is_none());
        assert!(decode_lazy_index(&[0x78, 0x9c, 0x03, 0x00, 0x00, 0x00, 0x00, 0x01]).is_none());

        let embedded = crate::INDEX_BYTES;
        for cut in [1usize, 4, 16, 64, 256, embedded.len().saturating_sub(1)] {
            if cut < embedded.len() {
                assert!(decode_lazy_index(&embedded[..cut]).is_none());
            }
        }

        let mut bad_magic = miniz_oxide::deflate::compress_to_vec_zlib(b"XXXX0123456789", 1);
        assert!(decode_lazy_index(&bad_magic).is_none());
        bad_magic[0] ^= 0xff;
        assert!(decode_lazy_index(&bad_magic).is_none());

        let idx = LazyIndex::default();
        assert_eq!(idx.str_at(0), "");
        assert_eq!(idx.str_at(u32::MAX), "");
        assert!(idx.interface_at(0).is_none());
        assert!(idx.global_at(0).is_none());
        assert!(idx.alias_at(0).is_none());
        assert!(idx.module_at(0).is_none());
    }
}
