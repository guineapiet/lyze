use lyze_db::{Db, SourceFile};
use lyze_hir::{BindingKind, Stmt, TextSpan};

use crate::util::{collect_pattern_bindings, is_concrete_type};
use crate::{CheckOptions, InlayHint, InlayHintKind};

pub(crate) fn inlay_hints(
    db: &dyn Db,
    file: SourceFile,
    range: Option<TextSpan>,
) -> Vec<InlayHint> {
    let mut hints = Vec::new();
    let units = lyze_check::infer_file_units(db, file, CheckOptions::default());

    for unit in &units {
        for stmt in &unit.hir.stmts {
            if let Stmt::VarDecl {
                declarators,
                kind: BindingKind::Let | BindingKind::Const | BindingKind::Var,
            } = stmt
            {
                for decl in declarators {
                    let mut bindings = Vec::new();
                    collect_pattern_bindings(&decl.pattern, &mut bindings);
                    for binding_id in bindings {
                        let idx = binding_id.0 as usize;
                        let Some(&life_ty) = unit.inference.binding_types.get(idx) else {
                            continue;
                        };
                        let init_ty = unit
                            .inference
                            .binding_init_types
                            .get(idx)
                            .copied()
                            .unwrap_or(life_ty);
                        if !is_concrete_type(&unit.inference.store, life_ty) {
                            continue;
                        }
                        let life_display = unit.inference.store.display(life_ty);
                        if init_ty != life_ty && life_display.len() > 25 {
                            continue;
                        }
                        let Some(&span) = unit.source_map.binding_spans.get(idx) else {
                            continue;
                        };
                        let offset = span.end.saturating_add(unit.base_offset);
                        if let Some(r) = range
                            && (offset < r.start || offset > r.end)
                        {
                            continue;
                        }
                        hints.push(InlayHint {
                            offset,
                            label: format!(": {life_display}"),
                            kind: InlayHintKind::Type,
                        });
                    }
                }
            }
        }
    }

    hints.sort_by(|a, b| (a.offset, a.label.as_str()).cmp(&(b.offset, b.label.as_str())));
    hints
}
