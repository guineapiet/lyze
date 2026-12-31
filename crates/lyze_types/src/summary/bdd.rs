use std::collections::HashMap;

use super::ir::{BddArena, BddNode, GuardAtom, GuardId, MAX_BDD_NODES, SymId};

impl Default for BddArena {
    fn default() -> Self {
        Self::new()
    }
}

impl BddArena {
    pub fn new() -> Self {
        Self {
            atoms: Vec::new(),
            nodes: Vec::new(),
        }
    }

    pub fn is_false(&self, g: GuardId) -> bool {
        g == GuardId::FALSE
    }

    pub fn is_true(&self, g: GuardId) -> bool {
        g == GuardId::TRUE
    }

    pub fn is_unknown(&self, g: GuardId) -> bool {
        g == GuardId::UNKNOWN
    }

    pub fn intern_atom(&mut self, atom: GuardAtom) -> u16 {
        if let Some(idx) = self.atoms.iter().position(|a| a == &atom) {
            return idx as u16;
        }
        let idx = self.atoms.len() as u16;
        self.atoms.push(atom);
        idx
    }

    pub fn mk_node(&mut self, atom_idx: u16, low: GuardId, high: GuardId) -> GuardId {
        if low == high {
            return low;
        }
        if let Some(idx) = self
            .nodes
            .iter()
            .position(|n| n.atom_idx == atom_idx && n.low == low && n.high == high)
        {
            return GuardId((idx + 3) as u16);
        }
        if self.nodes.len() >= MAX_BDD_NODES {
            return GuardId::UNKNOWN;
        }
        let id = GuardId((self.nodes.len() + 3) as u16);
        self.nodes.push(BddNode {
            atom_idx,
            low,
            high,
        });
        id
    }

    pub fn node(&self, g: GuardId) -> Option<&BddNode> {
        if g.0 < 3 {
            None
        } else {
            self.nodes.get((g.0 - 3) as usize)
        }
    }

    pub fn atom(&mut self, atom: GuardAtom) -> GuardId {
        let idx = self.intern_atom(atom);
        self.mk_node(idx, GuardId::FALSE, GuardId::TRUE)
    }

    pub fn not(&mut self, g: GuardId) -> GuardId {
        if g == GuardId::FALSE {
            return GuardId::TRUE;
        }
        if g == GuardId::TRUE {
            return GuardId::FALSE;
        }
        if g == GuardId::UNKNOWN {
            return GuardId::UNKNOWN;
        }
        let Some(node) = self.node(g).cloned() else {
            return GuardId::UNKNOWN;
        };
        let low = self.not(node.low);
        let high = self.not(node.high);
        self.mk_node(node.atom_idx, low, high)
    }

    fn atom_key(&self, idx: u16) -> (u16, u8, String, u16) {
        let a = &self.atoms[idx as usize];
        (a.primary_sym().0, a.kind_rank(), a.detail_key(), idx)
    }

    pub fn and(&mut self, a: GuardId, b: GuardId) -> GuardId {
        self.apply_bin(a, b, false)
    }

    pub fn or(&mut self, a: GuardId, b: GuardId) -> GuardId {
        self.apply_bin(a, b, true)
    }

    pub fn implies(&mut self, a: GuardId, b: GuardId) -> GuardId {
        let na = self.not(a);
        self.or(na, b)
    }

    fn apply_bin(&mut self, a: GuardId, b: GuardId, is_or: bool) -> GuardId {
        let mut memo = HashMap::new();
        self.apply_bin_memo(a, b, is_or, &mut memo)
    }

    fn apply_bin_memo(
        &mut self,
        a: GuardId,
        b: GuardId,
        is_or: bool,
        memo: &mut HashMap<(bool, GuardId, GuardId), GuardId>,
    ) -> GuardId {
        if !is_or {
            if a == GuardId::FALSE || b == GuardId::FALSE {
                return GuardId::FALSE;
            }
            if a == GuardId::TRUE {
                return b;
            }
            if b == GuardId::TRUE {
                return a;
            }
            if a == GuardId::UNKNOWN || b == GuardId::UNKNOWN {
                return GuardId::UNKNOWN;
            }
            if a == b {
                return a;
            }
        } else {
            if a == GuardId::TRUE || b == GuardId::TRUE {
                return GuardId::TRUE;
            }
            if a == GuardId::FALSE {
                return b;
            }
            if b == GuardId::FALSE {
                return a;
            }
            if a == GuardId::UNKNOWN || b == GuardId::UNKNOWN {
                return GuardId::UNKNOWN;
            }
            if a == b {
                return a;
            }
        }

        let key = if a <= b { (is_or, a, b) } else { (is_or, b, a) };
        if let Some(&cached) = memo.get(&key) {
            return cached;
        }

        let Some(na) = self.node(a).cloned() else {
            return b;
        };
        let Some(nb) = self.node(b).cloned() else {
            return a;
        };

        let ka = self.atom_key(na.atom_idx);
        let kb = self.atom_key(nb.atom_idx);

        let res = if na.atom_idx == nb.atom_idx {
            let low = self.apply_bin_memo(na.low, nb.low, is_or, memo);
            let high = self.apply_bin_memo(na.high, nb.high, is_or, memo);
            self.mk_node(na.atom_idx, low, high)
        } else if ka < kb {
            let low = self.apply_bin_memo(na.low, b, is_or, memo);
            let high = self.apply_bin_memo(na.high, b, is_or, memo);
            self.mk_node(na.atom_idx, low, high)
        } else {
            let low = self.apply_bin_memo(a, nb.low, is_or, memo);
            let high = self.apply_bin_memo(a, nb.high, is_or, memo);
            self.mk_node(nb.atom_idx, low, high)
        };
        memo.insert(key, res);
        res
    }

    pub fn collect_atoms(&self, g: GuardId, out: &mut Vec<u16>) {
        if g.0 < 3 {
            return;
        }
        let Some(node) = self.node(g) else {
            return;
        };
        if !out.contains(&node.atom_idx) {
            out.push(node.atom_idx);
        }
        self.collect_atoms(node.low, out);
        self.collect_atoms(node.high, out);
    }

    pub fn collect_syms(&self, g: GuardId, f: &mut impl FnMut(SymId)) {
        let mut atom_ids = Vec::new();
        self.collect_atoms(g, &mut atom_ids);
        for id in atom_ids {
            if let Some(a) = self.atoms.get(id as usize) {
                a.for_each_sym(f);
            }
        }
    }

    pub fn rebuild_canonical(
        &self,
        roots: &[GuardId],
        sym_remap: impl Fn(SymId) -> SymId,
    ) -> (BddArena, HashMap<GuardId, GuardId>) {
        let mut new_bdd = BddArena::new();
        let mut needed_atoms = Vec::new();
        for &r in roots {
            self.collect_atoms(r, &mut needed_atoms);
        }

        let mut remapped_atoms: Vec<(u16, GuardAtom)> = needed_atoms
            .into_iter()
            .filter_map(|old_idx| {
                self.atoms
                    .get(old_idx as usize)
                    .map(|a| (old_idx, a.remap_syms(&sym_remap)))
            })
            .collect();
        remapped_atoms.sort_by(|(_, a), (_, b)| {
            (a.primary_sym().0, a.kind_rank(), a.detail_key()).cmp(&(
                b.primary_sym().0,
                b.kind_rank(),
                b.detail_key(),
            ))
        });

        let mut atom_map: HashMap<u16, u16> = HashMap::new();
        for (old_idx, atom) in remapped_atoms {
            let new_idx = new_bdd.intern_atom(atom);
            atom_map.insert(old_idx, new_idx);
        }

        let mut guard_map: HashMap<GuardId, GuardId> = HashMap::new();
        guard_map.insert(GuardId::FALSE, GuardId::FALSE);
        guard_map.insert(GuardId::TRUE, GuardId::TRUE);
        guard_map.insert(GuardId::UNKNOWN, GuardId::UNKNOWN);

        fn rebuild_node(
            old_bdd: &BddArena,
            new_bdd: &mut BddArena,
            atom_map: &HashMap<u16, u16>,
            guard_map: &mut HashMap<GuardId, GuardId>,
            g: GuardId,
        ) -> GuardId {
            if let Some(&mapped) = guard_map.get(&g) {
                return mapped;
            }
            let Some(node) = old_bdd.node(g) else {
                return GuardId::UNKNOWN;
            };
            let Some(&new_atom) = atom_map.get(&node.atom_idx) else {
                return GuardId::UNKNOWN;
            };
            let low = rebuild_node(old_bdd, new_bdd, atom_map, guard_map, node.low);
            let high = rebuild_node(old_bdd, new_bdd, atom_map, guard_map, node.high);
            let a_g = new_bdd.mk_node(new_atom, GuardId::FALSE, GuardId::TRUE);
            let na_g = new_bdd.not(a_g);
            let t = new_bdd.and(a_g, high);
            let f = new_bdd.and(na_g, low);
            let res = new_bdd.or(t, f);
            guard_map.insert(g, res);
            res
        }

        for &r in roots {
            rebuild_node(self, &mut new_bdd, &atom_map, &mut guard_map, r);
        }

        (new_bdd, guard_map)
    }

    pub fn extract_conjuncts(&self, g: GuardId) -> Vec<GuardAtom> {
        let mut out = Vec::new();
        if g.0 < 3 {
            return out;
        }
        let mut cur = g;
        let mut seen = Vec::new();
        while let Some(node) = self.node(cur) {
            if seen.contains(&cur) {
                break;
            }
            seen.push(cur);
            if node.low == GuardId::FALSE && node.high != GuardId::FALSE {
                if let Some(atom) = self.atoms.get(node.atom_idx as usize) {
                    out.push(atom.clone());
                }
                cur = node.high;
            } else {
                break;
            }
        }
        out
    }

    pub fn extract_signed_conjuncts(&self, g: GuardId) -> Vec<(GuardAtom, bool)> {
        let mut out = Vec::new();
        if g.0 < 3 {
            return out;
        }
        let mut cur = g;
        let mut seen = Vec::new();
        while let Some(node) = self.node(cur) {
            if seen.contains(&cur) {
                break;
            }
            seen.push(cur);
            if node.low == GuardId::FALSE && node.high != GuardId::FALSE {
                if let Some(atom) = self.atoms.get(node.atom_idx as usize) {
                    out.push((atom.clone(), false));
                }
                cur = node.high;
            } else if node.high == GuardId::FALSE && node.low != GuardId::FALSE {
                if let Some(atom) = self.atoms.get(node.atom_idx as usize) {
                    out.push((atom.clone(), true));
                }
                cur = node.low;
            } else {
                break;
            }
        }
        out
    }
}
