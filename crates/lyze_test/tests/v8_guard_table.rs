use std::collections::HashMap;
use std::path::PathBuf;

use lyze_check::{CheckOptions, check_file_with_options, infer_file_units};
use lyze_db::{Durability, RootDatabase};
use lyze_types::Ty;
use serde::Deserialize;

#[derive(Deserialize)]
struct GuardCell {
    val: String,
    guard: String,
    outcome: String,
}

#[test]
fn v8_guard_truth_table_soundness() {
    let raw = include_str!("v8_guard_truth_table.json");
    let cells: Vec<GuardCell> = serde_json::from_str(raw).expect("valid v8 guard truth table JSON");
    assert_eq!(cells.len(), 1140, "expected 30 x 38 = 1140 cells");

    let mut source = String::with_capacity(cells.len() * 140);
    for (i, cell) in cells.iter().enumerate() {
        source.push_str(&format!(
            "export function f_{i}() {{\n  const x = ({});\n  if ({}) {{\n    const t_{i} = x;\n    return t_{i};\n  }} else {{\n    const e_{i} = x;\n    return e_{i};\n  }}\n}}\n",
            cell.val, cell.guard
        ));
    }

    let mut db = RootDatabase::new();
    db.set_workspace_root(PathBuf::from("/"));
    let sf = db
        .set_file_from_path(
            PathBuf::from("/v8_guard_table.js"),
            source.as_str(),
            Durability::LOW,
        )
        .expect("register virtual file");

    let opts = CheckOptions {
        strict: true,
        verify_invariants: true,
        ..Default::default()
    };
    let _diags = check_file_with_options(&db, sf, opts);

    let units = infer_file_units(&db, sf, opts);
    assert_eq!(units.len(), 1);
    let unit = &units[0];
    let store = &unit.inference.store;

    let mut binding_types: HashMap<&str, Ty> = HashMap::with_capacity(unit.hir.bindings.len());
    for (idx, binding) in unit.hir.bindings.iter().enumerate() {
        let ty_id = unit.inference.binding_init_types[idx];
        binding_types.insert(binding.name.as_ref(), store.get(ty_id).clone());
    }

    let mut failures = Vec::new();
    let mut verified = 0usize;
    let mut narrowed_to_never = 0usize;
    let mut sample_narrowed = Vec::new();

    for (i, cell) in cells.iter().enumerate() {
        let t_name = format!("t_{i}");
        let e_name = format!("e_{i}");
        let t_ty = binding_types
            .get(t_name.as_str())
            .unwrap_or_else(|| panic!("missing binding {t_name}"));
        let e_ty = binding_types
            .get(e_name.as_str())
            .unwrap_or_else(|| panic!("missing binding {e_name}"));

        if matches!(t_ty, Ty::Never) || matches!(e_ty, Ty::Never) {
            narrowed_to_never += 1;
            if sample_narrowed.len() < 10 {
                sample_narrowed.push(format!(
                    "  val=`{}` guard=`{}` outcome={} t={t_ty:?} e={e_ty:?}",
                    cell.val, cell.guard, cell.outcome
                ));
            }
        }

        match cell.outcome.as_str() {
            "true" => {
                if matches!(t_ty, Ty::Never) {
                    failures.push(format!(
                        "cell {i}: val=`{}` guard=`{}` V8=true, but then-branch t_{i} narrowed to never (e_{i}={e_ty:?})",
                        cell.val, cell.guard
                    ));
                }
            }
            "false" => {
                if matches!(e_ty, Ty::Never) {
                    failures.push(format!(
                        "cell {i}: val=`{}` guard=`{}` V8=false, but else-branch e_{i} narrowed to never (t_{i}={t_ty:?})",
                        cell.val, cell.guard
                    ));
                }
            }
            "throws" => {
                if matches!(t_ty, Ty::Never) && matches!(e_ty, Ty::Never) {
                    failures.push(format!(
                        "cell {i}: val=`{}` guard=`{}` V8=throws, but both branches narrowed to never",
                        cell.val, cell.guard
                    ));
                }
            }
            other => panic!("unexpected V8 outcome: {other}"),
        }
        verified += 1;
    }

    println!(
        "v8_guard_truth_table: checked {verified}/{} cells, narrowed_to_never={narrowed_to_never}, {} soundness failure(s)",
        cells.len(),
        failures.len()
    );
    for s in sample_narrowed {
        println!("{s}");
    }
    assert!(
        narrowed_to_never >= 400,
        "expected substantial narrowing coverage, got narrowed_to_never={narrowed_to_never}"
    );
    assert!(
        failures.is_empty(),
        "V8 guard soundness failures ({}):\n{}",
        failures.len(),
        failures.join("\n")
    );
}
