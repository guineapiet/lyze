use lyze_db::{Durability, FileKind, JsUnit, RootDatabase};
use lyze_hir::{BindingId, Expr, ExprId, HirUnit, StmtId, unit_hir};
use lyze_proof::{ProofMode, ProofViolationKind, verify_unit_proof};
use lyze_types::{
    CaptureCertificate, EscapeHatchKind, EscapeHatchRecord, InferOptions, LoopCertificate,
    SummaryCertificate, TryCatchCertificate, TypeStore, UnitInferenceResult, infer_unit,
};
use std::path::PathBuf;
use std::sync::Arc;

fn infer_with_cert(src: &str, mode: ProofMode) -> (HirUnit, UnitInferenceResult) {
    let mut db = RootDatabase::new();
    let file = db.set_file(
        PathBuf::from("/test.js"),
        FileKind::Js,
        Arc::<str>::from(src),
        Durability::LOW,
    );
    let hir = (*unit_hir(&db, JsUnit::Standalone(file))).clone();
    let opts = InferOptions {
        strict: matches!(mode, ProofMode::Strict | ProofMode::Certified),
        strict_null: matches!(mode, ProofMode::Strict | ProofMode::Certified),
        strict_throws: matches!(mode, ProofMode::Strict | ProofMode::Certified),
        certified: mode == ProofMode::Certified,
        emit_proof_cert: true,
        ..Default::default()
    };
    let res = infer_unit(&hir, &opts);
    (hir, res)
}

#[test]
fn valid_module_passes_proof_checker_in_all_modes() {
    let src = r#"
export function sumTo(n) {
  let acc = 0;
  let i = 0;
  while (i < n) {
    acc = acc + 1;
    i = i + 1;
  }
  return acc;
}
"#;
    let src_typed = r#"
/** @param {number} n @returns {number} */
export function sumTo(n) {
  let acc = 0;
  let i = 0;
  while (i < n) {
    acc = acc + 1;
    i = i + 1;
  }
  return acc;
}
"#;
    let (hir_std, res_std) = infer_with_cert(src, ProofMode::Standard);
    assert!(
        verify_unit_proof(&hir_std, &res_std, ProofMode::Standard).is_empty(),
        "standard proof violations"
    );

    let (hir_cert, res_cert) = infer_with_cert(src_typed, ProofMode::Certified);
    assert!(
        res_cert.diagnostics.is_empty(),
        "unexpected diagnostics: {:?}",
        res_cert.diagnostics
    );
    let violations = verify_unit_proof(&hir_cert, &res_cert, ProofMode::Certified);
    assert!(
        violations.is_empty(),
        "certified violations: {violations:?}"
    );
}

#[test]
fn missing_certificate_is_rejected() {
    let mut db = RootDatabase::new();
    let file = db.set_file(
        PathBuf::from("/missing.js"),
        FileKind::Js,
        Arc::<str>::from("const x = 1;"),
        Durability::LOW,
    );
    let hir = unit_hir(&db, JsUnit::Standalone(file));
    let res = infer_unit(&hir, &InferOptions::default());
    let violations = verify_unit_proof(&hir, &res, ProofMode::Standard);
    assert!(
        violations
            .iter()
            .any(|v| v.kind == ProofViolationKind::MissingCertificate)
    );
}

#[test]
fn tamper_1_non_inductive_loop_header_path_rejected() {
    let (hir, mut res) = infer_with_cert("export const ok = 1;", ProofMode::Standard);
    let num = TypeStore::NUMBER;
    let cert = res.proof_cert.as_mut().expect("cert present");
    cert.loop_certificates.push(LoopCertificate {
        stmt: StmtId(0),
        entry_bindings: Vec::new(),
        header_bindings: Vec::new(),
        backedge_reachable: true,
        backedge_bindings: Vec::new(),
        header_paths: vec![("this.cell".into(), num)],
        backedge_paths: Vec::new(),
        header_array_nonempty: vec![BindingId(0)],
        backedge_array_nonempty: Vec::new(),
    });
    let violations = verify_unit_proof(&hir, &res, ProofMode::Standard);
    assert!(
        violations
            .iter()
            .any(|v| v.kind == ProofViolationKind::NonInductiveLoopInvariant)
    );
    assert!(violations.len() >= 2);
}

#[test]
fn tamper_2_unsound_closure_capture_rejected() {
    let (hir, mut res) = infer_with_cert("export const ok = 1;", ProofMode::Standard);
    let cert = res.proof_cert.as_mut().expect("cert present");
    cert.capture_certificates.push(CaptureCertificate {
        closure_expr: ExprId(0),
        binding: BindingId(0),
        captured_ty: TypeStore::NUMBER,
        creation_ty: TypeStore::UNDEFINED,
        all_writes_union_ty: TypeStore::NUMBER,
        dominated_post_init: false,
    });
    let violations = verify_unit_proof(&hir, &res, ProofMode::Standard);
    assert!(
        violations
            .iter()
            .any(|v| v.kind == ProofViolationKind::UnsoundClosureCapture)
    );
}

#[test]
fn tamper_3_corrupted_expression_type_rejected() {
    let (hir, mut res) = infer_with_cert("export const x = 42;", ProofMode::Standard);
    let num_idx = hir
        .exprs
        .iter()
        .position(|e| matches!(e, Expr::Number(_)))
        .expect("number literal expr");
    res.expr_types[num_idx] = TypeStore::STRING;
    let violations = verify_unit_proof(&hir, &res, ProofMode::Standard);
    assert!(
        violations
            .iter()
            .any(|v| v.kind == ProofViolationKind::InvalidExprJudgment)
    );
}

#[test]
fn tamper_4_unsound_try_catch_entry_rejected() {
    let (hir, mut res) = infer_with_cert("export const ok = 1;", ProofMode::Standard);
    let cert = res.proof_cert.as_mut().expect("cert present");
    cert.try_catch_certificates.push(TryCatchCertificate {
        stmt: StmtId(0),
        pre_try_bindings: vec![(BindingId(0), TypeStore::NUMBER)],
        may_throw_join_bindings: vec![(BindingId(0), TypeStore::STRING)],
        catch_entry_bindings: vec![(BindingId(0), TypeStore::NUMBER)],
    });
    let violations = verify_unit_proof(&hir, &res, ProofMode::Standard);
    assert!(
        violations
            .iter()
            .any(|v| v.kind == ProofViolationKind::UnsoundCatchEntry)
    );
}

#[test]
fn tamper_5_contradictory_summary_return_rejected() {
    let (hir, mut res) = infer_with_cert("export const ok = 1;", ProofMode::Standard);
    let cert = res.proof_cert.as_mut().expect("cert present");
    cert.summary_certificates.push(SummaryCertificate {
        fn_name: "bad".into(),
        declared_or_inferred_ret: TypeStore::NUMBER,
        summary_ret_union: TypeStore::STRING,
        can_return_is_false: false,
        has_normal_return_stmt: true,
        guarded_throws_have_valid_bdd: true,
    });
    let violations = verify_unit_proof(&hir, &res, ProofMode::Standard);
    assert!(
        violations
            .iter()
            .any(|v| v.kind == ProofViolationKind::ContradictorySummary)
    );
}

#[test]
fn tamper_6_undiagnosed_escape_hatch_rejected_in_certified_mode() {
    let (hir, mut res) = infer_with_cert("export const ok = 1;", ProofMode::Certified);
    let cert = res.proof_cert.as_mut().expect("cert present");
    cert.escape_hatches.push(EscapeHatchRecord {
        kind: EscapeHatchKind::EvalCall,
        expr: Some(ExprId(0)),
        stmt: None,
        detail: "smuggled eval".into(),
    });
    let violations = verify_unit_proof(&hir, &res, ProofMode::Certified);
    assert!(
        violations
            .iter()
            .any(|v| v.kind == ProofViolationKind::UncertifiedEscapeHatch)
    );
}

#[test]
fn tamper_7_unsound_direct_write_rejected() {
    let (hir, mut res) =
        infer_with_cert("let x = 1; x = 2; export const y = x;", ProofMode::Standard);
    let assign_idx = hir
        .exprs
        .iter()
        .position(|e| matches!(e, Expr::Assign { .. }))
        .expect("assign expr");
    let Expr::Assign {
        target: lyze_hir::AssignTarget::Binding {
            binding: Some(bid), ..
        },
        value,
        ..
    } = &hir.exprs[assign_idx]
    else {
        panic!("expected direct binding assign");
    };
    res.binding_types[bid.0 as usize] = TypeStore::STRING;
    res.expr_types[value.0 as usize] = TypeStore::NUMBER;
    let violations = verify_unit_proof(&hir, &res, ProofMode::Standard);
    assert!(
        violations
            .iter()
            .any(|v| v.kind == ProofViolationKind::UnsoundDirectWrite)
    );
}
