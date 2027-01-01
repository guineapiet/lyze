use miniz_oxide::deflate::compress_to_vec_zlib;
use miniz_oxide::inflate::decompress_to_vec_zlib;

use crate::model::{
    DefLoc, StdlibAlias, StdlibFnSig, StdlibGlobal, StdlibIndex, StdlibInterface, StdlibMember,
    StdlibModule, StdlibPack, StdlibParam, StdlibProp, StdlibSourceBundle, StdlibSourceFile,
    StdlibType,
};

pub(crate) const INDEX_MAGIC: &[u8; 4] = b"LZS2";
const SOURCES_MAGIC: &[u8; 4] = b"LZF1";

pub(crate) struct Writer {
    pub(crate) buf: Vec<u8>,
}

impl Writer {
    pub(crate) fn new() -> Self {
        Self { buf: Vec::new() }
    }

    fn write_bytes_raw(&mut self, bytes: &[u8]) {
        self.buf.extend_from_slice(bytes);
    }

    fn write_u8(&mut self, v: u8) {
        self.buf.push(v);
    }

    fn write_bool(&mut self, v: bool) {
        self.buf.push(u8::from(v));
    }

    fn write_u16(&mut self, v: u16) {
        self.buf.extend_from_slice(&v.to_le_bytes());
    }

    fn write_u32_le(&mut self, v: u32) {
        self.buf.extend_from_slice(&v.to_le_bytes());
    }

    fn write_u32_varint(&mut self, mut v: u32) {
        while v >= 0x80 {
            self.buf.push((v as u8) | 0x80);
            v >>= 7;
        }
        self.buf.push(v as u8);
    }

    fn write_u64(&mut self, v: u64) {
        self.buf.extend_from_slice(&v.to_le_bytes());
    }

    fn write_str(&mut self, s: &str) {
        self.write_u32_varint(s.len() as u32);
        self.buf.extend_from_slice(s.as_bytes());
    }

    fn write_blob(&mut self, bytes: &[u8]) {
        self.write_u32_varint(bytes.len() as u32);
        self.buf.extend_from_slice(bytes);
    }

    fn write_opt_u32(&mut self, v: Option<u32>) {
        match v {
            None => self.write_u8(0),
            Some(x) => {
                self.write_u8(1);
                self.write_u32_varint(x);
            }
        }
    }

    fn write_opt_def(&mut self, v: Option<DefLoc>) {
        match v {
            None => self.write_u8(0),
            Some(d) => {
                self.write_u8(1);
                self.write_u16(d.file_idx);
                self.write_u32_varint(d.start);
                self.write_u32_varint(d.end);
            }
        }
    }

    fn write_pack(&mut self, pack: StdlibPack) {
        self.write_u8(pack as u8);
    }

    fn write_vec<T>(&mut self, items: &[T], mut f: impl FnMut(&mut Self, &T)) {
        self.write_u32_varint(items.len() as u32);
        for item in items {
            f(self, item);
        }
    }

    fn write_prop(&mut self, p: &StdlibProp) {
        self.write_u32_varint(p.name);
        self.write_type(&p.ty);
        let flags = u8::from(p.optional) | (u8::from(p.readonly) << 1);
        self.write_u8(flags);
        self.write_opt_u32(p.doc);
        self.write_opt_def(p.def);
    }

    fn write_type(&mut self, ty: &StdlibType) {
        match ty {
            StdlibType::String => self.write_u8(0),
            StdlibType::Number => self.write_u8(1),
            StdlibType::Boolean => self.write_u8(2),
            StdlibType::BigInt => self.write_u8(3),
            StdlibType::Symbol => self.write_u8(4),
            StdlibType::Any => self.write_u8(5),
            StdlibType::Unknown => self.write_u8(6),
            StdlibType::Void => self.write_u8(7),
            StdlibType::Never => self.write_u8(8),
            StdlibType::Null => self.write_u8(9),
            StdlibType::Undefined => self.write_u8(10),
            StdlibType::This => self.write_u8(11),
            StdlibType::StringLit(s) => {
                self.write_u8(12);
                self.write_u32_varint(*s);
            }
            StdlibType::NumberLit(n) => {
                self.write_u8(13);
                self.write_u64(*n);
            }
            StdlibType::BoolLit(b) => {
                self.write_u8(14);
                self.write_bool(*b);
            }
            StdlibType::Named(n) => {
                self.write_u8(15);
                self.write_u32_varint(*n);
            }
            StdlibType::Array(inner) => {
                self.write_u8(16);
                self.write_type(inner);
            }
            StdlibType::Tuple(elems) => {
                self.write_u8(17);
                self.write_vec(elems, Self::write_type);
            }
            StdlibType::Promise(inner) => {
                self.write_u8(18);
                self.write_type(inner);
            }
            StdlibType::Map(k, v) => {
                self.write_u8(19);
                self.write_type(k);
                self.write_type(v);
            }
            StdlibType::Set(inner) => {
                self.write_u8(20);
                self.write_type(inner);
            }
            StdlibType::Union(elems) => {
                self.write_u8(21);
                self.write_vec(elems, Self::write_type);
            }
            StdlibType::Fn(sig) => {
                self.write_u8(22);
                self.write_fn_sig(sig);
            }
            StdlibType::Overloaded(sigs) => {
                self.write_u8(23);
                self.write_vec(sigs, Self::write_fn_sig);
            }
            StdlibType::Object(props) => {
                self.write_u8(24);
                self.write_vec(props, Self::write_prop);
            }
            StdlibType::IndexRecord(inner) => {
                self.write_u8(25);
                self.write_type(inner);
            }
            StdlibType::TypeParam(idx) => {
                self.write_u8(26);
                self.write_u8(*idx);
            }
            StdlibType::CtorObject {
                props,
                call_sigs,
                ctor_sigs,
            } => {
                self.write_u8(27);
                self.write_vec(props, Self::write_prop);
                self.write_vec(call_sigs, Self::write_fn_sig);
                self.write_vec(ctor_sigs, Self::write_fn_sig);
            }
            StdlibType::NamedArgs(n, args) => {
                self.write_u8(28);
                self.write_u32_varint(*n);
                self.write_vec(args, Self::write_type);
            }
            StdlibType::KeyOf(inner) => {
                self.write_u8(29);
                self.write_type(inner);
            }
        }
    }

    fn write_fn_sig(&mut self, sig: &StdlibFnSig) {
        self.write_vec(&sig.params, |w, p| {
            w.write_u32_varint(p.name);
            w.write_type(&p.ty);
            let flags = u8::from(p.optional) | (u8::from(p.is_rest) << 1);
            w.write_u8(flags);
        });
        self.write_type(&sig.ret);
        match &sig.type_predicate {
            None => self.write_u8(0),
            Some((param_idx, ty, is_asserts)) => {
                let tag = if ty.is_some() { 2 } else { 1 } | (u8::from(*is_asserts) << 2);
                self.write_u8(tag);
                self.write_u8(*param_idx);
                if let Some(t) = ty {
                    self.write_type(t);
                }
            }
        }
        let effects_tag = u8::from(!sig.throws.is_empty())
            | (u8::from(!sig.ambient_throws.is_empty()) << 1)
            | (u8::from(!sig.rejects.is_empty()) << 2);
        self.write_u8(effects_tag);
        if (effects_tag & 1) != 0 {
            self.write_vec(&sig.throws, |w, &id| w.write_u32_varint(id));
        }
        if (effects_tag & 2) != 0 {
            self.write_vec(&sig.ambient_throws, |w, &id| w.write_u32_varint(id));
        }
        if (effects_tag & 4) != 0 {
            self.write_vec(&sig.rejects, |w, &id| w.write_u32_varint(id));
        }
    }

    fn write_member(&mut self, m: &StdlibMember) {
        self.write_u32_varint(m.name);
        self.write_type(&m.ty);
        let flags = u8::from(m.optional) | (u8::from(m.readonly) << 1);
        self.write_u8(flags);
        self.write_opt_u32(m.doc);
        self.write_opt_def(m.def);
    }

    fn patch_u32_le(&mut self, pos: usize, value: u32) {
        let bytes = value.to_le_bytes();
        self.buf[pos..pos + 4].copy_from_slice(&bytes);
    }
}

const MAX_RECURSION_DEPTH: u32 = 256;

pub(crate) struct Reader<'a> {
    bytes: &'a [u8],
    pos: usize,
    depth: u32,
}

impl<'a> Reader<'a> {
    pub(crate) fn new(bytes: &'a [u8], pos: usize) -> Self {
        Self {
            bytes,
            pos,
            depth: 0,
        }
    }

    pub(crate) fn read_fixed<const N: usize>(&mut self) -> Option<[u8; N]> {
        let end = self.pos.checked_add(N)?;
        let slice = self.bytes.get(self.pos..end)?;
        self.pos = end;
        slice.try_into().ok()
    }

    fn read_u8(&mut self) -> Option<u8> {
        let b = *self.bytes.get(self.pos)?;
        self.pos += 1;
        Some(b)
    }

    fn read_bool(&mut self) -> Option<bool> {
        match self.read_u8()? {
            0 => Some(false),
            1 => Some(true),
            _ => None,
        }
    }

    fn read_u16(&mut self) -> Option<u16> {
        Some(u16::from_le_bytes(self.read_fixed()?))
    }

    pub(crate) fn read_u32_le(&mut self) -> Option<u32> {
        Some(u32::from_le_bytes(self.read_fixed()?))
    }

    fn read_u32_varint(&mut self) -> Option<u32> {
        let mut result = 0u32;
        let mut shift = 0u32;
        loop {
            let b = self.read_u8()?;
            result |= u32::from(b & 0x7f).checked_shl(shift)?;
            if b & 0x80 == 0 {
                return Some(result);
            }
            shift += 7;
            if shift >= 35 {
                return None;
            }
        }
    }

    pub(crate) fn read_u64(&mut self) -> Option<u64> {
        Some(u64::from_le_bytes(self.read_fixed()?))
    }

    pub(crate) fn read_str(&mut self) -> Option<Box<str>> {
        let len = self.read_u32_varint()? as usize;
        let end = self.pos.checked_add(len)?;
        let slice = self.bytes.get(self.pos..end)?;
        self.pos = end;
        let s = std::str::from_utf8(slice).ok()?;
        Some(s.into())
    }

    fn read_blob(&mut self) -> Option<Vec<u8>> {
        let len = self.read_u32_varint()? as usize;
        let end = self.pos.checked_add(len)?;
        let slice = self.bytes.get(self.pos..end)?;
        self.pos = end;
        Some(slice.to_vec())
    }

    fn read_opt_u32(&mut self) -> Option<Option<u32>> {
        match self.read_u8()? {
            0 => Some(None),
            1 => Some(Some(self.read_u32_varint()?)),
            _ => None,
        }
    }

    fn read_opt_def(&mut self) -> Option<Option<DefLoc>> {
        match self.read_u8()? {
            0 => Some(None),
            1 => Some(Some(DefLoc {
                file_idx: self.read_u16()?,
                start: self.read_u32_varint()?,
                end: self.read_u32_varint()?,
            })),
            _ => None,
        }
    }

    fn read_pack(&mut self) -> Option<StdlibPack> {
        match self.read_u8()? {
            0 => Some(StdlibPack::Es),
            1 => Some(StdlibPack::Dom),
            2 => Some(StdlibPack::Node),
            3 => Some(StdlibPack::NodeCjs),
            _ => None,
        }
    }

    fn read_vec<T>(&mut self, mut f: impl FnMut(&mut Self) -> Option<T>) -> Option<Vec<T>> {
        let len = self.read_u32_varint()? as usize;
        let mut out = Vec::with_capacity(len.min(65536));
        for _ in 0..len {
            out.push(f(self)?);
        }
        Some(out)
    }

    fn read_prop(&mut self) -> Option<StdlibProp> {
        let name = self.read_u32_varint()?;
        let ty = self.read_type()?;
        let flags = self.read_u8()?;
        let doc = self.read_opt_u32()?;
        let def = self.read_opt_def()?;
        Some(StdlibProp {
            name,
            ty,
            optional: (flags & 1) != 0,
            readonly: (flags & 2) != 0,
            doc,
            def,
        })
    }

    fn read_type(&mut self) -> Option<StdlibType> {
        if self.depth >= MAX_RECURSION_DEPTH {
            return None;
        }
        self.depth += 1;
        let result = self.read_type_inner();
        self.depth -= 1;
        result
    }

    fn read_type_inner(&mut self) -> Option<StdlibType> {
        let tag = self.read_u8()?;
        let ty = match tag {
            0 => StdlibType::String,
            1 => StdlibType::Number,
            2 => StdlibType::Boolean,
            3 => StdlibType::BigInt,
            4 => StdlibType::Symbol,
            5 => StdlibType::Any,
            6 => StdlibType::Unknown,
            7 => StdlibType::Void,
            8 => StdlibType::Never,
            9 => StdlibType::Null,
            10 => StdlibType::Undefined,
            11 => StdlibType::This,
            12 => StdlibType::StringLit(self.read_u32_varint()?),
            13 => {
                let bits = self.read_u64()?;
                let canon = if f64::from_bits(bits).is_nan() {
                    0x7ff8_0000_0000_0000
                } else {
                    bits
                };
                StdlibType::NumberLit(canon)
            }
            14 => StdlibType::BoolLit(self.read_bool()?),
            15 => StdlibType::Named(self.read_u32_varint()?),
            16 => StdlibType::Array(Box::new(self.read_type()?)),
            17 => StdlibType::Tuple(self.read_vec(Self::read_type)?),
            18 => StdlibType::Promise(Box::new(self.read_type()?)),
            19 => StdlibType::Map(Box::new(self.read_type()?), Box::new(self.read_type()?)),
            20 => StdlibType::Set(Box::new(self.read_type()?)),
            21 => StdlibType::Union(self.read_vec(Self::read_type)?),
            22 => StdlibType::Fn(self.read_fn_sig()?),
            23 => StdlibType::Overloaded(self.read_vec(Self::read_fn_sig)?),
            24 => StdlibType::Object(self.read_vec(Self::read_prop)?),
            25 => StdlibType::IndexRecord(Box::new(self.read_type()?)),
            26 => StdlibType::TypeParam(self.read_u8()?),
            27 => {
                let props = self.read_vec(Self::read_prop)?;
                let call_sigs = self.read_vec(Self::read_fn_sig)?;
                let ctor_sigs = self.read_vec(Self::read_fn_sig)?;
                StdlibType::CtorObject {
                    props,
                    call_sigs,
                    ctor_sigs,
                }
            }
            28 => {
                let name = self.read_u32_varint()?;
                let args = self.read_vec(Self::read_type)?;
                StdlibType::NamedArgs(name, args)
            }
            29 => StdlibType::KeyOf(Box::new(self.read_type()?)),
            _ => return None,
        };
        Some(ty)
    }

    fn read_fn_sig(&mut self) -> Option<StdlibFnSig> {
        let params = self.read_vec(|r| {
            let name = r.read_u32_varint()?;
            let ty = r.read_type()?;
            let flags = r.read_u8()?;
            Some(StdlibParam {
                name,
                ty,
                optional: (flags & 1) != 0,
                is_rest: (flags & 2) != 0,
            })
        })?;
        let ret = Box::new(self.read_type()?);
        let pred_tag = self.read_u8()?;
        let type_predicate = if pred_tag == 0 {
            None
        } else {
            let is_asserts = (pred_tag & 4) != 0;
            let has_ty = (pred_tag & 3) == 2;
            let param_idx = self.read_u8()?;
            let pred_ty = if has_ty {
                Some(Box::new(self.read_type()?))
            } else {
                None
            };
            Some((param_idx, pred_ty, is_asserts))
        };
        let effects_tag = self.read_u8()?;
        let throws = if (effects_tag & 1) != 0 {
            self.read_vec(|r| r.read_u32_varint())?
        } else {
            Vec::new()
        };
        let ambient_throws = if (effects_tag & 2) != 0 {
            self.read_vec(|r| r.read_u32_varint())?
        } else {
            Vec::new()
        };
        let rejects = if (effects_tag & 4) != 0 {
            self.read_vec(|r| r.read_u32_varint())?
        } else {
            Vec::new()
        };
        Some(StdlibFnSig {
            params,
            ret,
            type_predicate,
            throws,
            ambient_throws,
            rejects,
        })
    }

    fn read_member(&mut self) -> Option<StdlibMember> {
        let name = self.read_u32_varint()?;
        let ty = self.read_type()?;
        let flags = self.read_u8()?;
        let doc = self.read_opt_u32()?;
        let def = self.read_opt_def()?;
        Some(StdlibMember {
            name,
            ty,
            optional: (flags & 1) != 0,
            readonly: (flags & 2) != 0,
            doc,
            def,
        })
    }

    pub(crate) fn read_interface(&mut self) -> Option<StdlibInterface> {
        let name = self.read_u32_varint()?;
        let pack = self.read_pack()?;
        let type_param_count = self.read_u8()?;
        let type_param_defaults = self.read_vec(Self::read_type)?;
        let extends = self.read_vec(Self::read_u32_varint)?;
        let members = self.read_vec(Self::read_member)?;
        let call_sigs = self.read_vec(Self::read_fn_sig)?;
        let ctor_sigs = self.read_vec(Self::read_fn_sig)?;
        let string_index_sig = match self.read_u8()? {
            0 => None,
            1 => Some(self.read_type()?),
            _ => return None,
        };
        let number_index_sig = match self.read_u8()? {
            0 => None,
            1 => Some(self.read_type()?),
            _ => return None,
        };
        let doc = self.read_opt_u32()?;
        let def = self.read_opt_def()?;
        Some(StdlibInterface {
            name,
            pack,
            type_param_count,
            type_param_defaults,
            extends,
            members,
            call_sigs,
            ctor_sigs,
            string_index_sig,
            number_index_sig,
            doc,
            def,
        })
    }

    pub(crate) fn read_global(&mut self) -> Option<StdlibGlobal> {
        Some(StdlibGlobal {
            name: self.read_u32_varint()?,
            pack: self.read_pack()?,
            ty: self.read_type()?,
            ctor_instance: self.read_opt_u32()?,
            doc: self.read_opt_u32()?,
            def: self.read_opt_def()?,
        })
    }

    pub(crate) fn read_alias(&mut self) -> Option<StdlibAlias> {
        Some(StdlibAlias {
            name: self.read_u32_varint()?,
            pack: self.read_pack()?,
            type_param_count: self.read_u8()?,
            ty: self.read_type()?,
            doc: self.read_opt_u32()?,
            def: self.read_opt_def()?,
        })
    }

    pub(crate) fn read_module(&mut self) -> Option<StdlibModule> {
        let name = self.read_u32_varint()?;
        let bare_allowed = self.read_bool()?;
        let exports = self.read_vec(Self::read_prop)?;
        let default_ty = match self.read_u8()? {
            0 => None,
            1 => Some(self.read_type()?),
            _ => return None,
        };
        let doc = self.read_opt_u32()?;
        let def = self.read_opt_def()?;
        Some(StdlibModule {
            name,
            bare_allowed,
            exports,
            default_ty,
            doc,
            def,
        })
    }
}

pub fn encode_index_compressed(index: &StdlibIndex) -> Vec<u8> {
    let mut w = Writer::new();
    w.write_bytes_raw(INDEX_MAGIC);
    w.write_u64(index.version_hash);
    let hdr_pos = w.buf.len();
    for _ in 0..6 {
        w.write_u32_le(0);
    }

    let str_table_off = w.buf.len() as u32;
    w.patch_u32_le(hdr_pos, str_table_off);
    w.write_u32_le(index.strings.len() as u32);
    let mut str_bytes = Vec::new();
    w.write_u32_le(0);
    for s in &index.strings {
        w.write_u32_le(str_bytes.len() as u32);
        str_bytes.extend_from_slice(s.as_bytes());
    }
    w.write_u32_le(str_bytes.len() as u32);
    let str_len_pos = str_table_off as usize + 4;
    w.patch_u32_le(str_len_pos, str_bytes.len() as u32);
    w.write_bytes_raw(&str_bytes);

    let files_off = w.buf.len() as u32;
    w.patch_u32_le(hdr_pos + 4, files_off);
    w.write_vec(&index.files, |w, s| w.write_str(s));

    let iface_dir_off = w.buf.len() as u32;
    w.patch_u32_le(hdr_pos + 8, iface_dir_off);
    w.write_u32_le(index.interfaces.len() as u32);
    let iface_dir_entries_pos = w.buf.len();
    for iface in &index.interfaces {
        w.write_u32_le(iface.name);
        w.write_u8(iface.pack as u8);
        w.write_u32_le(0);
    }

    let global_dir_off = w.buf.len() as u32;
    w.patch_u32_le(hdr_pos + 12, global_dir_off);
    w.write_u32_le(index.globals.len() as u32);
    let global_dir_entries_pos = w.buf.len();
    for g in &index.globals {
        w.write_u32_le(g.name);
        w.write_u8(g.pack as u8);
        w.write_u32_le(0);
    }

    let alias_dir_off = w.buf.len() as u32;
    w.patch_u32_le(hdr_pos + 16, alias_dir_off);
    w.write_u32_le(index.aliases.len() as u32);
    let alias_dir_entries_pos = w.buf.len();
    for a in &index.aliases {
        w.write_u32_le(a.name);
        w.write_u8(a.pack as u8);
        w.write_u32_le(0);
    }

    let module_dir_off = w.buf.len() as u32;
    w.patch_u32_le(hdr_pos + 20, module_dir_off);
    w.write_u32_le(index.modules.len() as u32);
    let module_dir_entries_pos = w.buf.len();
    for m in &index.modules {
        w.write_u32_le(m.name);
        w.write_u8(u8::from(m.bare_allowed));
        w.write_u32_le(0);
    }

    for (i, iface) in index.interfaces.iter().enumerate() {
        let off = w.buf.len() as u32;
        w.patch_u32_le(iface_dir_entries_pos + i * 9 + 5, off);
        w.write_u32_varint(iface.name);
        w.write_pack(iface.pack);
        w.write_u8(iface.type_param_count);
        w.write_vec(&iface.type_param_defaults, Writer::write_type);
        w.write_vec(&iface.extends, |w, id| w.write_u32_varint(*id));
        w.write_vec(&iface.members, Writer::write_member);
        w.write_vec(&iface.call_sigs, Writer::write_fn_sig);
        w.write_vec(&iface.ctor_sigs, Writer::write_fn_sig);
        match &iface.string_index_sig {
            None => w.write_u8(0),
            Some(t) => {
                w.write_u8(1);
                w.write_type(t);
            }
        }
        match &iface.number_index_sig {
            None => w.write_u8(0),
            Some(t) => {
                w.write_u8(1);
                w.write_type(t);
            }
        }
        w.write_opt_u32(iface.doc);
        w.write_opt_def(iface.def);
    }

    for (i, g) in index.globals.iter().enumerate() {
        let off = w.buf.len() as u32;
        w.patch_u32_le(global_dir_entries_pos + i * 9 + 5, off);
        w.write_u32_varint(g.name);
        w.write_pack(g.pack);
        w.write_type(&g.ty);
        w.write_opt_u32(g.ctor_instance);
        w.write_opt_u32(g.doc);
        w.write_opt_def(g.def);
    }

    for (i, a) in index.aliases.iter().enumerate() {
        let off = w.buf.len() as u32;
        w.patch_u32_le(alias_dir_entries_pos + i * 9 + 5, off);
        w.write_u32_varint(a.name);
        w.write_pack(a.pack);
        w.write_u8(a.type_param_count);
        w.write_type(&a.ty);
        w.write_opt_u32(a.doc);
        w.write_opt_def(a.def);
    }

    for (i, m) in index.modules.iter().enumerate() {
        let off = w.buf.len() as u32;
        w.patch_u32_le(module_dir_entries_pos + i * 9 + 5, off);
        w.write_u32_varint(m.name);
        w.write_bool(m.bare_allowed);
        w.write_vec(&m.exports, Writer::write_prop);
        match &m.default_ty {
            None => w.write_u8(0),
            Some(t) => {
                w.write_u8(1);
                w.write_type(t);
            }
        }
        w.write_opt_u32(m.doc);
        w.write_opt_def(m.def);
    }

    compress_to_vec_zlib(&w.buf, 9)
}

pub fn encode_sources_compressed(bundle: &StdlibSourceBundle) -> Vec<u8> {
    let mut w = Writer::new();
    w.write_bytes_raw(SOURCES_MAGIC);
    w.write_u64(bundle.version_hash);
    w.write_vec(&bundle.files, |w, f| {
        w.write_str(&f.name);
        w.write_blob(&f.bytes);
    });
    compress_to_vec_zlib(&w.buf, 9)
}

pub fn decode_sources_compressed(compressed: &[u8]) -> Option<StdlibSourceBundle> {
    let raw = decompress_to_vec_zlib(compressed).ok()?;
    let mut r = Reader::new(&raw, 0);
    let magic = r.read_fixed::<4>()?;
    if &magic != SOURCES_MAGIC {
        return None;
    }
    let version_hash = r.read_u64()?;
    let files = r.read_vec(|r| {
        Some(StdlibSourceFile {
            name: r.read_str()?,
            bytes: r.read_blob()?,
        })
    })?;
    Some(StdlibSourceBundle {
        version_hash,
        files,
    })
}
