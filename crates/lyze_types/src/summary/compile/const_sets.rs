use lyze_hir::{ArrayItem, BindingId, BindingKind, Expr, ExprId, HirUnit, Pattern, Stmt};
use rustc_hash::FxHashMap;

use crate::domain::{CmpMask, NumDomain};
use crate::ty::ExportedTy;

use super::super::ir::{GuardAtom, GuardId, SymId, SymNode};
use super::SummaryCompiler;

pub(super) fn collect_const_string_sets(hir: &HirUnit) -> FxHashMap<BindingId, Vec<Box<str>>> {
    let mut out = FxHashMap::default();
    for stmt in &hir.stmts {
        if let Stmt::VarDecl {
            kind: BindingKind::Const,
            declarators,
        } = stmt
        {
            for decl in declarators {
                if let (Pattern::Ident(b), Some(init)) = (&decl.pattern, decl.init)
                    && let Some(strings) = extract_new_set_strings(hir, init)
                {
                    out.insert(*b, strings);
                }
            }
        }
    }
    out
}

fn extract_new_set_strings(hir: &HirUnit, expr_id: ExprId) -> Option<Vec<Box<str>>> {
    let Expr::New { callee, args } = &hir.exprs[expr_id.0 as usize] else {
        return None;
    };
    let Expr::Ident { ref_id } = &hir.exprs[callee.0 as usize] else {
        return None;
    };
    let r = &hir.references[ref_id.0 as usize];
    if r.resolved.is_some() || r.name.as_ref() != "Set" {
        return None;
    }
    let arg0 = args.first()?.expr_id();
    let Expr::Array(elems) = &hir.exprs[arg0.0 as usize] else {
        return None;
    };
    if elems.is_empty() {
        return None;
    }
    let mut strings = Vec::with_capacity(elems.len());
    for elem in elems {
        let ArrayItem::Expr(eid) = elem else {
            return None;
        };
        if let Expr::Str(s) = &hir.exprs[eid.0 as usize] {
            strings.push(s.clone());
        } else {
            return None;
        }
    }
    Some(strings)
}

impl<'a> SummaryCompiler<'a> {
    pub(super) fn try_compile_math_minmax(
        &mut self,
        prop: &str,
        args: &[lyze_hir::CallArg],
        path_guard: GuardId,
    ) -> Option<(SymId, GuardId)> {
        if !matches!(prop, "min" | "max") || args.len() != 2 {
            return None;
        }
        let (a, g1) = self.compile_expr(args[0].expr_id(), path_guard);
        let (b, g2) = self.compile_expr(args[1].expr_id(), g1);
        let mask = if prop == "min" {
            CmpMask::lte()
        } else {
            CmpMask::gte()
        };
        let cond = self.bdd.atom(GuardAtom::RelCmp {
            mask,
            lhs: a,
            rhs: b,
        });
        let ncond = self.bdd.not(cond);
        let a_nan = self.bdd.atom(GuardAtom::InNumDomain {
            sym: a,
            domain: NumDomain::explicit_nan(),
        });
        let b_nan = self.bdd.atom(GuardAtom::InNumDomain {
            sym: b,
            domain: NumDomain::explicit_nan(),
        });
        let any_nan = self.bdd.or(a_nan, b_nan);
        let no_nan = self.bdd.not(any_nan);
        let nan_g = self.bdd.and(g2, any_nan);
        let nan_sym = self.intern_const(ExportedTy::NumberLiteral(f64::NAN.to_bits()));
        let safe_path = self.bdd.and(g2, no_nan);
        let then_g = self.bdd.and(safe_path, cond);
        let else_g = self.bdd.and(safe_path, ncond);
        Some((
            self.intern_node(SymNode::Phi(vec![
                (nan_g, nan_sym),
                (then_g, a),
                (else_g, b),
            ])),
            g2,
        ))
    }

    pub(super) fn try_compile_string_set_has_guard(
        &mut self,
        object: ExprId,
        arg0: ExprId,
    ) -> Option<GuardId> {
        let Expr::Ident { ref_id } = &self.hir.exprs[object.0 as usize] else {
            return None;
        };
        let b = self.hir.references[ref_id.0 as usize].resolved?;
        let allowed = self.string_sets.get(&b)?.clone();
        let (sym, _) = self.compile_expr(arg0, GuardId::FALSE);
        Some(self.bdd.atom(GuardAtom::InStringSet { sym, allowed }))
    }
}
