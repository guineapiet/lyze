use std::collections::{HashMap, HashSet};

use crate::gen_node::NODE_CJS_GLOBALS;
use crate::gen_parse::Builder;
use crate::gen_types::merge_fn_type;
use crate::model::{StdlibFnSig, StdlibInterface, StdlibPack, StdlibProp, StdlibType};

impl Builder {
    pub(crate) fn finalize_modules(&mut self) {
        let ifaces: &HashMap<u32, StdlibInterface> = &self.interfaces;
        for m in self.modules.values_mut() {
            if let Some(StdlibType::Named(sym)) = m.default_ty {
                if let Some(found) = m.exports.iter().find(|e| e.name == sym).cloned() {
                    match &found.ty {
                        StdlibType::CtorObject { props, .. } => {
                            m.default_ty = Some(found.ty.clone());
                            for p in props {
                                merge_prop(&mut m.exports, p.clone());
                            }
                        }
                        StdlibType::Object(ns_props) => {
                            m.default_ty = Some(found.ty.clone());
                            for p in ns_props {
                                merge_prop(&mut m.exports, p.clone());
                            }
                        }
                        StdlibType::Named(iface_id) => {
                            m.default_ty = None;
                            let mut queue = vec![*iface_id];
                            let mut visited = HashSet::new();
                            while let Some(cur) = queue.pop() {
                                if !visited.insert(cur) {
                                    continue;
                                }
                                let Some(iface) = ifaces.get(&cur) else {
                                    continue;
                                };
                                for mem in &iface.members {
                                    merge_prop(
                                        &mut m.exports,
                                        StdlibProp {
                                            name: mem.name,
                                            ty: mem.ty.clone(),
                                            optional: mem.optional,
                                            readonly: mem.readonly,
                                            doc: mem.doc,
                                            def: mem.def,
                                        },
                                    );
                                }
                                for &ext in &iface.extends {
                                    queue.push(ext);
                                }
                            }
                        }
                        _ => {
                            m.default_ty = None;
                        }
                    }
                } else if let Some(g) = self.globals.get(&sym) {
                    match &g.ty {
                        StdlibType::Named(iface_id) => {
                            m.default_ty = Some(g.ty.clone());
                            let mut queue = vec![*iface_id];
                            let mut visited = HashSet::new();
                            while let Some(cur) = queue.pop() {
                                if !visited.insert(cur) {
                                    continue;
                                }
                                let Some(iface) = ifaces.get(&cur) else {
                                    continue;
                                };
                                for mem in &iface.members {
                                    merge_prop(
                                        &mut m.exports,
                                        StdlibProp {
                                            name: mem.name,
                                            ty: mem.ty.clone(),
                                            optional: mem.optional,
                                            readonly: mem.readonly,
                                            doc: mem.doc,
                                            def: mem.def,
                                        },
                                    );
                                }
                                for &ext in &iface.extends {
                                    queue.push(ext);
                                }
                            }
                        }
                        other => {
                            m.default_ty = Some(other.clone());
                        }
                    }
                }
            }
            if m.default_ty.is_none() && !m.exports.is_empty() {
                m.default_ty = Some(StdlibType::Object(m.exports.clone()));
            }
        }

        let reexports: HashMap<u32, Vec<u32>> = self.module_reexports.drain().collect();
        for _ in 0..3 {
            for (&mod_id, targets) in &reexports {
                let mut copied: Vec<StdlibProp> = Vec::new();
                for &target_id in targets {
                    if let Some(target_mod) = self.modules.get(&target_id) {
                        for p in &target_mod.exports {
                            copied.push(p.clone());
                        }
                    }
                }
                if let Some(m) = self.modules.get_mut(&mod_id) {
                    for p in copied {
                        merge_prop(&mut m.exports, p);
                    }
                }
            }
        }

        let default_reexports: HashMap<u32, u32> = self.module_default_reexports.drain().collect();
        for (&mod_id, &target_id) in &default_reexports {
            let td = self
                .modules
                .get(&target_id)
                .and_then(|t| t.default_ty.clone());
            if let Some(ty) = td
                && let Some(m) = self.modules.get_mut(&mod_id)
            {
                m.default_ty = Some(ty);
            }
        }

        let assert_strict_id = self.pool.intern("assert/strict");
        let assert_id = self.pool.intern("assert");
        let assert_default = self
            .modules
            .get(&assert_id)
            .and_then(|m| m.default_ty.clone());

        let member_reexports: HashMap<u32, (u32, u32)> =
            self.module_member_reexports.drain().collect();
        for (&mod_id, &(target_id, prop_id)) in &member_reexports {
            if mod_id == assert_strict_id {
                continue;
            }
            let found = self
                .modules
                .get(&target_id)
                .and_then(|t| t.exports.iter().find(|e| e.name == prop_id))
                .map(|p| p.ty.clone());
            if let Some(ty) = found
                && let Some(m) = self.modules.get_mut(&mod_id)
            {
                m.default_ty = Some(ty.clone());
                if let StdlibType::Object(ref sub_props) = ty {
                    for p in sub_props {
                        merge_prop(&mut m.exports, p.clone());
                    }
                }
            }
        }

        if let Some(strict_mod) = self.modules.get_mut(&assert_strict_id)
            && let Some(def) = assert_default
        {
            strict_mod.default_ty = Some(def);
        }

        for (parent_name, prop_name, child_name) in [
            ("fs", "promises", "fs/promises"),
            ("stream", "promises", "stream/promises"),
            ("util", "types", "util/types"),
            ("dns", "promises", "dns/promises"),
            ("readline", "promises", "readline/promises"),
            ("timers", "promises", "timers/promises"),
            ("assert", "strict", "assert/strict"),
            ("path/posix", "posix", "path/posix"),
            ("path/posix", "win32", "path/win32"),
            ("path/win32", "win32", "path/win32"),
        ] {
            let parent_id = self.pool.intern(parent_name);
            let prop_id = self.pool.intern(prop_name);
            let child_id = self.pool.intern(child_name);
            let child_ty = self.modules.get(&child_id).and_then(|c| {
                c.default_ty
                    .clone()
                    .or_else(|| Some(StdlibType::Object(c.exports.clone())))
            });
            if let Some(ty) = child_ty
                && let Some(parent_mod) = self.modules.get_mut(&parent_id)
            {
                merge_prop(
                    &mut parent_mod.exports,
                    StdlibProp {
                        name: prop_id,
                        ty,
                        optional: false,
                        readonly: true,
                        doc: None,
                        def: None,
                    },
                );
            }
        }

        for m in self.modules.values_mut() {
            if let Some(def) = &mut m.default_ty {
                dedup_type_sigs(def);
            }
            for p in &mut m.exports {
                dedup_type_sigs(&mut p.ty);
            }
            m.exports
                .sort_by(|a, b| self.pool.get(a.name).cmp(self.pool.get(b.name)));
        }

        for g in self.globals.values_mut() {
            dedup_type_sigs(&mut g.ty);
        }

        for &name_str in NODE_CJS_GLOBALS {
            let id = self.pool.intern(name_str);
            if let Some(g) = self.globals.get_mut(&id) {
                g.pack = StdlibPack::NodeCjs;
            }
        }
    }
}

fn fn_sigs_of(ty: StdlibType) -> Vec<StdlibFnSig> {
    match ty {
        StdlibType::Fn(sig) => vec![sig],
        StdlibType::Overloaded(sigs) => sigs,
        _ => Vec::new(),
    }
}

fn merge_props_vec(dst: &mut Vec<StdlibProp>, src: Vec<StdlibProp>) {
    for p in src {
        merge_prop(dst, p);
    }
}

fn dedup_sig_vec(sigs: &mut Vec<StdlibFnSig>) {
    let mut unique = Vec::with_capacity(sigs.len());
    for sig in sigs.drain(..) {
        if !unique.contains(&sig) {
            unique.push(sig);
        }
    }
    *sigs = unique;
}

fn dedup_type_sigs(ty: &mut StdlibType) {
    match ty {
        StdlibType::Overloaded(sigs) => dedup_sig_vec(sigs),
        StdlibType::Object(props) => {
            for p in props {
                dedup_type_sigs(&mut p.ty);
            }
        }
        StdlibType::CtorObject {
            props,
            call_sigs,
            ctor_sigs,
        } => {
            dedup_sig_vec(call_sigs);
            dedup_sig_vec(ctor_sigs);
            for p in props {
                dedup_type_sigs(&mut p.ty);
            }
        }
        StdlibType::Union(members) => {
            for m in members {
                dedup_type_sigs(m);
            }
        }
        _ => {}
    }
}

fn dedup_fn_sigs(mut sigs: Vec<StdlibFnSig>) -> StdlibType {
    dedup_sig_vec(&mut sigs);
    if sigs.len() == 1 {
        StdlibType::Fn(sigs.remove(0))
    } else {
        StdlibType::Overloaded(sigs)
    }
}

pub(crate) fn merge_prop(props: &mut Vec<StdlibProp>, incoming: StdlibProp) {
    if let Some(existing) = props.iter_mut().find(|p| p.name == incoming.name) {
        if existing.doc.is_none() {
            existing.doc = incoming.doc;
        }
        let prev = std::mem::replace(&mut existing.ty, StdlibType::Any);
        existing.ty = match (prev, incoming.ty) {
            (StdlibType::Fn(a), StdlibType::Fn(b)) => dedup_fn_sigs(vec![a, b]),
            (StdlibType::Overloaded(mut sigs), StdlibType::Fn(b)) => {
                sigs.push(b);
                dedup_fn_sigs(sigs)
            }
            (StdlibType::Fn(a), StdlibType::Overloaded(mut sigs)) => {
                sigs.insert(0, a);
                dedup_fn_sigs(sigs)
            }
            (StdlibType::Overloaded(mut a), StdlibType::Overloaded(b)) => {
                a.extend(b);
                dedup_fn_sigs(a)
            }
            (StdlibType::Object(mut ep), StdlibType::Object(ip)) => {
                merge_props_vec(&mut ep, ip);
                StdlibType::Object(ep)
            }
            (f @ (StdlibType::Fn(_) | StdlibType::Overloaded(_)), StdlibType::Object(ip)) => {
                StdlibType::CtorObject {
                    props: ip,
                    call_sigs: fn_sigs_of(f),
                    ctor_sigs: Vec::new(),
                }
            }
            (StdlibType::Object(ep), f @ (StdlibType::Fn(_) | StdlibType::Overloaded(_))) => {
                StdlibType::CtorObject {
                    props: ep,
                    call_sigs: fn_sigs_of(f),
                    ctor_sigs: Vec::new(),
                }
            }
            (
                StdlibType::CtorObject {
                    mut props,
                    mut call_sigs,
                    ctor_sigs,
                },
                StdlibType::Object(ip),
            ) => {
                merge_props_vec(&mut props, ip);
                call_sigs.shrink_to_fit();
                StdlibType::CtorObject {
                    props,
                    call_sigs,
                    ctor_sigs,
                }
            }
            (
                StdlibType::Object(mut ep),
                StdlibType::CtorObject {
                    props,
                    call_sigs,
                    ctor_sigs,
                },
            ) => {
                merge_props_vec(&mut ep, props);
                StdlibType::CtorObject {
                    props: ep,
                    call_sigs,
                    ctor_sigs,
                }
            }
            (
                StdlibType::CtorObject {
                    props,
                    mut call_sigs,
                    ctor_sigs,
                },
                f @ (StdlibType::Fn(_) | StdlibType::Overloaded(_)),
            ) => {
                call_sigs.extend(fn_sigs_of(f));
                dedup_sig_vec(&mut call_sigs);
                StdlibType::CtorObject {
                    props,
                    call_sigs,
                    ctor_sigs,
                }
            }
            (
                f @ (StdlibType::Fn(_) | StdlibType::Overloaded(_)),
                StdlibType::CtorObject {
                    props,
                    mut call_sigs,
                    ctor_sigs,
                },
            ) => {
                let mut combined = fn_sigs_of(f);
                combined.append(&mut call_sigs);
                dedup_sig_vec(&mut combined);
                StdlibType::CtorObject {
                    props,
                    call_sigs: combined,
                    ctor_sigs,
                }
            }
            (
                StdlibType::CtorObject {
                    mut props,
                    mut call_sigs,
                    mut ctor_sigs,
                },
                StdlibType::CtorObject {
                    props: ip,
                    call_sigs: ic,
                    ctor_sigs: ict,
                },
            ) => {
                merge_props_vec(&mut props, ip);
                call_sigs.extend(ic);
                dedup_sig_vec(&mut call_sigs);
                ctor_sigs.extend(ict);
                dedup_sig_vec(&mut ctor_sigs);
                StdlibType::CtorObject {
                    props,
                    call_sigs,
                    ctor_sigs,
                }
            }
            (StdlibType::Any, other) => other,
            (other, _) => {
                let _ = merge_fn_type;
                other
            }
        };
    } else {
        props.push(incoming);
    }
}

pub(crate) fn merge_prop_front(props: &mut Vec<StdlibProp>, incoming: StdlibProp) {
    if let Some(existing) = props.iter_mut().find(|p| p.name == incoming.name) {
        if incoming.doc.is_some() {
            existing.doc = incoming.doc;
        }
        existing.ty = incoming.ty;
        if incoming.def.is_some() {
            existing.def = incoming.def;
        }
    } else {
        props.push(incoming);
    }
}
