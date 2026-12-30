use lyze_hir::{Expr, ExprId};

use crate::builtins::lookup_member_on_type;
use crate::ty::{TypeId, TypeStore};

use crate::infer::{FlowEnv, InferCtx};

impl<'a> InferCtx<'a> {
    pub(super) fn try_infer_regex_exec(
        &mut self,
        callee: ExprId,
        receiver: ExprId,
        recv_ty: TypeId,
        prop: &str,
        args: &[ExprId],
        env: &mut FlowEnv,
    ) -> Option<TypeId> {
        let regex_info = match &self.hir.exprs[receiver.0 as usize] {
            Expr::RegExp { pattern, flags } => Some((None, pattern.clone(), flags.clone())),
            Expr::Ident { ref_id } => {
                let b = self.hir.references[ref_id.0 as usize].resolved;
                b.and_then(|id| {
                    self.binding_regex
                        .get(&id)
                        .map(|(p, f)| (Some(id), p.clone(), f.clone()))
                })
            }
            _ => None,
        }?;
        let (re_binding, pattern, flags) = regex_info;
        let is_stateful = flags.contains('g') || flags.contains('y');
        let has_last_index = re_binding.is_some_and(|id| env.regex_last_index_set.contains(&id));
        if let Some(id) = re_binding {
            env.regex_last_index_set.remove(&id);
        }
        let always_empty = regex_always_matches_empty(&pattern);
        if !(always_empty && (!is_stateful || (!self.options.strict && has_last_index))) {
            return None;
        }
        for &arg in args {
            let _ = self.infer_expr(arg, env, None);
        }
        if let Some(mty) = lookup_member_on_type(&mut self.store, recv_ty, prop) {
            self.record_expr(callee, mty);
        }
        if let Some(nom) = self.store.stdlib_nominal_by_name("RegExpExecArray")
            && let Some(inst) = self.store.nominal_instance_ty(nom)
        {
            return Some(inst);
        }
        Some(self.store.array(TypeStore::STRING))
    }
}

pub(super) fn regex_always_matches_empty(pattern: &str) -> bool {
    let bytes = pattern.as_bytes();
    let mut pos = 0usize;
    let res = parse_alternation(bytes, &mut pos, false);
    res && pos == bytes.len()
}

fn parse_alternation(bytes: &[u8], pos: &mut usize, in_group: bool) -> bool {
    let mut any_branch_nullable = false;
    loop {
        let branch_ok = parse_sequence(bytes, pos, in_group);
        if branch_ok {
            any_branch_nullable = true;
        }
        if *pos < bytes.len() && bytes[*pos] == b'|' {
            *pos += 1;
            continue;
        }
        break;
    }
    any_branch_nullable
}

fn parse_sequence(bytes: &[u8], pos: &mut usize, in_group: bool) -> bool {
    let mut all_nullable = true;
    while *pos < bytes.len() {
        let b = bytes[*pos];
        if b == b'|' {
            break;
        }
        if b == b')' {
            if in_group {
                break;
            }
            return false;
        }
        let atom_nullable = match b {
            b'^' | b'$' => {
                *pos += 1;
                false
            }
            b'(' => {
                *pos += 1;
                if *pos < bytes.len() && bytes[*pos] == b'?' {
                    *pos += 1;
                    if *pos >= bytes.len() {
                        return false;
                    }
                    if bytes[*pos] == b':' {
                        *pos += 1;
                    } else {
                        skip_to_group_end(bytes, pos);
                        if *pos < bytes.len() && bytes[*pos] == b')' {
                            *pos += 1;
                        }
                        let _ = parse_quantifier(bytes, pos);
                        all_nullable = false;
                        continue;
                    }
                }
                let inner = parse_alternation(bytes, pos, true);
                if *pos < bytes.len() && bytes[*pos] == b')' {
                    *pos += 1;
                } else {
                    return false;
                }
                inner
            }
            b'[' => {
                *pos += 1;
                if !skip_char_class(bytes, pos) {
                    return false;
                }
                false
            }
            b'\\' => {
                *pos += 1;
                if *pos >= bytes.len() {
                    return false;
                }
                *pos += 1;
                false
            }
            b'*' | b'+' | b'?' => {
                return false;
            }
            _ => {
                *pos += 1;
                false
            }
        };
        let quant_nullable = parse_quantifier(bytes, pos);
        if !(atom_nullable || quant_nullable) {
            all_nullable = false;
        }
    }
    all_nullable
}

fn skip_char_class(bytes: &[u8], pos: &mut usize) -> bool {
    while *pos < bytes.len() {
        let b = bytes[*pos];
        if b == b'\\' {
            *pos += 2;
            continue;
        }
        *pos += 1;
        if b == b']' {
            return true;
        }
    }
    false
}

fn skip_to_group_end(bytes: &[u8], pos: &mut usize) {
    let mut depth = 1usize;
    while *pos < bytes.len() && depth > 0 {
        let b = bytes[*pos];
        if b == b'\\' {
            *pos += 2;
            continue;
        }
        if b == b'[' {
            *pos += 1;
            let _ = skip_char_class(bytes, pos);
            continue;
        }
        if b == b'(' {
            depth += 1;
        } else if b == b')' {
            depth -= 1;
            if depth == 0 {
                return;
            }
        }
        *pos += 1;
    }
}

fn parse_quantifier(bytes: &[u8], pos: &mut usize) -> bool {
    if *pos >= bytes.len() {
        return false;
    }
    let nullable = match bytes[*pos] {
        b'*' | b'?' => {
            *pos += 1;
            true
        }
        b'+' => {
            *pos += 1;
            false
        }
        b'{' => {
            let start = *pos;
            *pos += 1;
            let num_start = *pos;
            while *pos < bytes.len() && bytes[*pos].is_ascii_digit() {
                *pos += 1;
            }
            if *pos == num_start {
                *pos = start;
                return false;
            }
            let min_val = std::str::from_utf8(&bytes[num_start..*pos])
                .ok()
                .and_then(|s| s.parse::<u32>().ok());
            if *pos < bytes.len() && bytes[*pos] == b',' {
                *pos += 1;
                while *pos < bytes.len() && bytes[*pos].is_ascii_digit() {
                    *pos += 1;
                }
            }
            if *pos < bytes.len() && bytes[*pos] == b'}' {
                *pos += 1;
                min_val == Some(0)
            } else {
                *pos = start;
                return false;
            }
        }
        _ => return false,
    };
    if *pos < bytes.len() && bytes[*pos] == b'?' {
        *pos += 1;
    }
    nullable
}
