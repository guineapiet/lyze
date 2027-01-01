use crate::gen_parse::Builder;
use crate::model::{StdlibFnSig, StdlibType};

const MDN_EXCEPTIONS_TSV: &str = include_str!("../assets/lyze.mdn.exceptions.tsv");

enum EffectKind {
    Throws,
    AmbientThrows,
    Rejects,
}

fn attach_to_sig(sig: &mut StdlibFnSig, kind: &EffectKind, ids: &[u32]) {
    let target = match kind {
        EffectKind::Throws => &mut sig.throws,
        EffectKind::AmbientThrows => &mut sig.ambient_throws,
        EffectKind::Rejects => &mut sig.rejects,
    };
    for &id in ids {
        if !target.contains(&id) {
            target.push(id);
        }
    }
}

fn attach_to_type(ty: &mut StdlibType, kind: &EffectKind, ids: &[u32]) {
    match ty {
        StdlibType::Fn(sig) => attach_to_sig(sig, kind, ids),
        StdlibType::Overloaded(sigs) => {
            for sig in sigs {
                attach_to_sig(sig, kind, ids);
            }
        }
        StdlibType::CtorObject {
            call_sigs,
            ctor_sigs,
            ..
        } => {
            for sig in call_sigs {
                attach_to_sig(sig, kind, ids);
            }
            for sig in ctor_sigs {
                attach_to_sig(sig, kind, ids);
            }
        }
        _ => {}
    }
}

impl Builder {
    pub(crate) fn apply_mdn_exceptions(&mut self) {
        for line in MDN_EXCEPTIONS_TSV.lines() {
            let line = line.trim();
            if line.is_empty() {
                continue;
            }
            let mut parts = line.split('\t');
            let (Some(target), Some(member), Some(kind_str), Some(errs_csv)) =
                (parts.next(), parts.next(), parts.next(), parts.next())
            else {
                continue;
            };
            let kind = match kind_str {
                "throws" => EffectKind::Throws,
                "ambient_throws" => EffectKind::AmbientThrows,
                "rejects" => EffectKind::Rejects,
                _ => continue,
            };
            let err_ids: Vec<u32> = errs_csv
                .split(',')
                .map(str::trim)
                .filter(|s| !s.is_empty())
                .map(|s| self.pool.intern(s))
                .collect();
            if err_ids.is_empty() {
                continue;
            }
            if target == "#global" {
                let g_id = self.pool.intern(member);
                if let Some(g) = self.globals.get_mut(&g_id) {
                    attach_to_type(&mut g.ty, &kind, &err_ids);
                    if let StdlibType::Named(iface_id) = g.ty
                        && let Some(iface) = self.interfaces.get_mut(&iface_id)
                    {
                        for sig in &mut iface.ctor_sigs {
                            attach_to_sig(sig, &kind, &err_ids);
                        }
                        for sig in &mut iface.call_sigs {
                            attach_to_sig(sig, &kind, &err_ids);
                        }
                    }
                }
                continue;
            }
            let t_id = self.pool.intern(target);
            if member == "#ctor" {
                if let Some(iface) = self.interfaces.get_mut(&t_id) {
                    for sig in &mut iface.ctor_sigs {
                        attach_to_sig(sig, &kind, &err_ids);
                    }
                }
            } else {
                let m_id = self.pool.intern(member);
                if let Some(iface) = self.interfaces.get_mut(&t_id) {
                    for m in &mut iface.members {
                        if m.name == m_id {
                            attach_to_type(&mut m.ty, &kind, &err_ids);
                        }
                    }
                }
            }
        }
    }
}
