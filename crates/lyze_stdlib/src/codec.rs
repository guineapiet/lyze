use miniz_oxide::deflate::compress_to_vec_zlib;
use miniz_oxide::inflate::decompress_to_vec_zlib;

use crate::model::{
    DefLoc, StdlibAlias, StdlibFnSig, StdlibGlobal, StdlibIndex, StdlibInterface, StdlibMember,
    StdlibPack, StdlibParam, StdlibProp, StdlibSourceBundle, StdlibSourceFile, StdlibType,
};

const INDEX_MAGIC: &[u8; 4] = b"LZS1";
const SOURCES_MAGIC: &[u8; 4] = b"LZF1";

struct Writer {
    buf: Vec<u8>,
}

impl Writer {
    fn new() -> Self {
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
                self.write_vec(props, |w, p| {
                    w.write_u32_varint(p.name);
                    w.write_type(&p.ty);
                    let flags = u8::from(p.optional) | (u8::from(p.readonly) << 1);
                    w.write_u8(flags);
                    w.write_opt_u32(p.doc);
                    w.write_opt_def(p.def);
                });
            }
            StdlibType::IndexRecord(inner) => {
                self.write_u8(25);
                self.write_type(inner);
            }
            StdlibType::TypeParam(idx) => {
                self.write_u8(26);
                self.write_u8(*idx);
            }
            StdlibType::CtorObject { props, ctor_sigs } => {
                self.write_u8(27);
                self.write_vec(props, |w, p| {
                    w.write_u32_varint(p.name);
                    w.write_type(&p.ty);
                    let flags = u8::from(p.optional) | (u8::from(p.readonly) << 1);
                    w.write_u8(flags);
                    w.write_opt_u32(p.doc);
                    w.write_opt_def(p.def);
                });
                self.write_vec(ctor_sigs, Self::write_fn_sig);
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
    }

    fn write_member(&mut self, m: &StdlibMember) {
        self.write_u32_varint(m.name);
        self.write_type(&m.ty);
        let flags = u8::from(m.optional) | (u8::from(m.readonly) << 1);
        self.write_u8(flags);
        self.write_opt_u32(m.doc);
        self.write_opt_def(m.def);
    }
}

struct Reader<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> Reader<'a> {
    fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, pos: 0 }
    }

    fn read_fixed<const N: usize>(&mut self) -> Option<[u8; N]> {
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

    fn read_u64(&mut self) -> Option<u64> {
        Some(u64::from_le_bytes(self.read_fixed()?))
    }

    fn read_str(&mut self) -> Option<Box<str>> {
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

    fn read_type(&mut self) -> Option<StdlibType> {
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
            13 => StdlibType::NumberLit(self.read_u64()?),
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
            24 => StdlibType::Object(self.read_vec(|r| {
                let name = r.read_u32_varint()?;
                let ty = r.read_type()?;
                let flags = r.read_u8()?;
                let doc = r.read_opt_u32()?;
                let def = r.read_opt_def()?;
                Some(StdlibProp {
                    name,
                    ty,
                    optional: (flags & 1) != 0,
                    readonly: (flags & 2) != 0,
                    doc,
                    def,
                })
            })?),
            25 => StdlibType::IndexRecord(Box::new(self.read_type()?)),
            26 => StdlibType::TypeParam(self.read_u8()?),
            27 => {
                let props = self.read_vec(|r| {
                    let name = r.read_u32_varint()?;
                    let ty = r.read_type()?;
                    let flags = r.read_u8()?;
                    let doc = r.read_opt_u32()?;
                    let def = r.read_opt_def()?;
                    Some(StdlibProp {
                        name,
                        ty,
                        optional: (flags & 1) != 0,
                        readonly: (flags & 2) != 0,
                        doc,
                        def,
                    })
                })?;
                let ctor_sigs = self.read_vec(Self::read_fn_sig)?;
                StdlibType::CtorObject { props, ctor_sigs }
            }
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
        Some(StdlibFnSig { params, ret })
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
}

pub fn encode_index_compressed(index: &StdlibIndex) -> Vec<u8> {
    let mut w = Writer::new();
    w.write_bytes_raw(INDEX_MAGIC);
    w.write_u64(index.version_hash);
    w.write_vec(&index.strings, |w, s| w.write_str(s));
    w.write_vec(&index.files, |w, s| w.write_str(s));
    w.write_vec(&index.interfaces, |w, iface| {
        w.write_u32_varint(iface.name);
        w.write_pack(iface.pack);
        w.write_vec(&iface.extends, |w, id| w.write_u32_varint(*id));
        w.write_vec(&iface.members, Writer::write_member);
        w.write_vec(&iface.call_sigs, Writer::write_fn_sig);
        w.write_vec(&iface.ctor_sigs, Writer::write_fn_sig);
        match &iface.index_sig {
            None => w.write_u8(0),
            Some(t) => {
                w.write_u8(1);
                w.write_type(t);
            }
        }
        w.write_opt_u32(iface.doc);
        w.write_opt_def(iface.def);
    });
    w.write_vec(&index.globals, |w, g| {
        w.write_u32_varint(g.name);
        w.write_pack(g.pack);
        w.write_type(&g.ty);
        w.write_opt_u32(g.ctor_instance);
        w.write_opt_u32(g.doc);
        w.write_opt_def(g.def);
    });
    w.write_vec(&index.aliases, |w, a| {
        w.write_u32_varint(a.name);
        w.write_pack(a.pack);
        w.write_type(&a.ty);
        w.write_opt_u32(a.doc);
        w.write_opt_def(a.def);
    });
    compress_to_vec_zlib(&w.buf, 9)
}

pub fn decode_index_compressed(compressed: &[u8]) -> Option<StdlibIndex> {
    let raw = decompress_to_vec_zlib(compressed).ok()?;
    let mut r = Reader::new(&raw);
    let magic = r.read_fixed::<4>()?;
    if &magic != INDEX_MAGIC {
        return None;
    }
    let version_hash = r.read_u64()?;
    let strings = r.read_vec(Reader::read_str)?;
    let files = r.read_vec(Reader::read_str)?;
    let interfaces = r.read_vec(|r| {
        let name = r.read_u32_varint()?;
        let pack = r.read_pack()?;
        let extends = r.read_vec(Reader::read_u32_varint)?;
        let members = r.read_vec(Reader::read_member)?;
        let call_sigs = r.read_vec(Reader::read_fn_sig)?;
        let ctor_sigs = r.read_vec(Reader::read_fn_sig)?;
        let index_sig = match r.read_u8()? {
            0 => None,
            1 => Some(r.read_type()?),
            _ => return None,
        };
        let doc = r.read_opt_u32()?;
        let def = r.read_opt_def()?;
        Some(StdlibInterface {
            name,
            pack,
            extends,
            members,
            call_sigs,
            ctor_sigs,
            index_sig,
            doc,
            def,
        })
    })?;
    let globals = r.read_vec(|r| {
        Some(StdlibGlobal {
            name: r.read_u32_varint()?,
            pack: r.read_pack()?,
            ty: r.read_type()?,
            ctor_instance: r.read_opt_u32()?,
            doc: r.read_opt_u32()?,
            def: r.read_opt_def()?,
        })
    })?;
    let aliases = r.read_vec(|r| {
        Some(StdlibAlias {
            name: r.read_u32_varint()?,
            pack: r.read_pack()?,
            ty: r.read_type()?,
            doc: r.read_opt_u32()?,
            def: r.read_opt_def()?,
        })
    })?;
    Some(StdlibIndex {
        version_hash,
        strings,
        files,
        interfaces,
        globals,
        aliases,
    })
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
    let mut r = Reader::new(&raw);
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
