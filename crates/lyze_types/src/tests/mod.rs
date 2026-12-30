mod core;
mod domains;
mod heap;
mod stdlib;

use std::path::PathBuf;
use std::sync::Arc;

use lyze_db::{Durability, FileKind, JsUnit, RootDatabase, SourceFile};
use lyze_hir::{Expr, HirUnit, unit_hir};

use super::*;

fn infer_js(src: &str, options: InferOptions) -> (Arc<HirUnit>, UnitInferenceResult) {
    let db = RootDatabase::default();
    let file = SourceFile::builder(PathBuf::from("/test.js"), FileKind::Js, Arc::from(src))
        .durability(Durability::LOW)
        .new(&db);
    let hir = unit_hir(&db, JsUnit::Standalone(file));
    let res = infer_unit(&hir, &options);
    (hir, res)
}

fn binding_display(hir: &HirUnit, res: &UnitInferenceResult, name: &str) -> String {
    let idx = hir
        .bindings
        .iter()
        .position(|b| &*b.name == name)
        .unwrap_or_else(|| panic!("binding `{name}` not found"));
    res.store.display(res.binding_types[idx])
}

fn last_ref_display(hir: &HirUnit, res: &UnitInferenceResult, name: &str) -> String {
    let (expr_idx, _) = hir
            .exprs
            .iter()
            .enumerate()
            .rev()
            .find(|(_, e)| {
                matches!(e, Expr::Ident { ref_id } if &*hir.references[ref_id.0 as usize].name == name)
            })
            .unwrap_or_else(|| panic!("ref `{name}` not found"));
    res.store.display(res.expr_types[expr_idx])
}

fn diag_codes(res: &UnitInferenceResult) -> Vec<TypeDiagCode> {
    res.diagnostics.iter().map(|d| d.code).collect()
}
