use lyze_hir::{BindingId, HirUnit};
use lyze_types::{Ty, TypeId, TypeStore, UnitInferenceResult, UnitProofCertificate};

use crate::{ProofViolation, ProofViolationKind, type_id_valid};

fn lookup_binding_ty(pairs: &[(BindingId, TypeId)], target: BindingId) -> Option<TypeId> {
    pairs.iter().find(|(b, _)| *b == target).map(|(_, ty)| *ty)
}

fn lookup_path_ty(pairs: &[(Box<str>, TypeId)], target: &str) -> Option<TypeId> {
    pairs
        .iter()
        .find(|(k, _)| k.as_ref() == target)
        .map(|(_, ty)| *ty)
}

fn is_sound_sub(res: &UnitInferenceResult, sub: TypeId, sup: TypeId) -> bool {
    if !type_id_valid(res, sub) || !type_id_valid(res, sup) {
        return false;
    }
    if sub == sup {
        return true;
    }
    if matches!(
        res.store.get(sub),
        Ty::Error | Ty::Never | Ty::Any | Ty::Dynamic(_)
    ) || matches!(
        res.store.get(sup),
        Ty::Error | Ty::Unknown | Ty::Any | Ty::Dynamic(_)
    ) {
        return true;
    }
    res.store.is_assignable(sub, sup)
}

pub(crate) fn check_bindings(
    hir: &HirUnit,
    res: &UnitInferenceResult,
    _cert: &UnitProofCertificate,
    violations: &mut Vec<ProofViolation>,
) {
    for idx in 0..hir.bindings.len() {
        let init_ty = res.binding_init_types[idx];
        let full_ty = res.binding_types[idx];
        if init_ty == TypeStore::UNKNOWN || full_ty == TypeStore::UNKNOWN {
            continue;
        }
        if !is_sound_sub(res, init_ty, full_ty) {
            let init_is_undef = matches!(res.store.get(init_ty), Ty::Undefined);
            let full_is_nullable = res.store.is_nullable(full_ty);
            if init_is_undef && !full_is_nullable {
                continue;
            }
            violations.push(
                ProofViolation::new(
                    ProofViolationKind::BindingMonotonicity,
                    format!(
                        "binding `{}` init type `{}` is not assignable to binding type `{}`",
                        hir.bindings[idx].name,
                        res.store.display(init_ty),
                        res.store.display(full_ty)
                    ),
                )
                .with_binding(BindingId(idx as u32)),
            );
        }
    }
}

pub(crate) fn check_loops(
    res: &UnitInferenceResult,
    cert: &UnitProofCertificate,
    violations: &mut Vec<ProofViolation>,
) {
    for lp in &cert.loop_certificates {
        for &(bid, pre_ty) in &lp.entry_bindings {
            if let Some(hdr_ty) = lookup_binding_ty(&lp.header_bindings, bid)
                && !is_sound_sub(res, pre_ty, hdr_ty)
            {
                violations.push(
                    ProofViolation::new(
                        ProofViolationKind::NonInductiveLoopInvariant,
                        format!(
                            "loop entry binding #{} type `{}` not included in header type `{}`",
                            bid.0,
                            res.store.display(pre_ty),
                            res.store.display(hdr_ty)
                        ),
                    )
                    .with_stmt(lp.stmt)
                    .with_binding(bid),
                );
            }
        }

        if !lp.backedge_reachable {
            continue;
        }

        for &(bid, back_ty) in &lp.backedge_bindings {
            if let Some(hdr_ty) = lookup_binding_ty(&lp.header_bindings, bid)
                && !is_sound_sub(res, back_ty, hdr_ty)
            {
                violations.push(
                    ProofViolation::new(
                        ProofViolationKind::NonInductiveLoopInvariant,
                        format!(
                            "loop backedge binding #{} type `{}` not included in header type `{}`",
                            bid.0,
                            res.store.display(back_ty),
                            res.store.display(hdr_ty)
                        ),
                    )
                    .with_stmt(lp.stmt)
                    .with_binding(bid),
                );
            }
        }

        for (path, hdr_path_ty) in &lp.header_paths {
            match lookup_path_ty(&lp.backedge_paths, path) {
                None => {
                    violations.push(
                        ProofViolation::new(
                            ProofViolationKind::NonInductiveLoopInvariant,
                            format!(
                                "loop header path narrowing `{path}: {}` dropped on reachable backedge",
                                res.store.display(*hdr_path_ty)
                            ),
                        )
                        .with_stmt(lp.stmt),
                    );
                }
                Some(back_path_ty) if !is_sound_sub(res, back_path_ty, *hdr_path_ty) => {
                    violations.push(
                        ProofViolation::new(
                            ProofViolationKind::NonInductiveLoopInvariant,
                            format!(
                                "loop backedge path `{path}: {}` not assignable to header `{}`",
                                res.store.display(back_path_ty),
                                res.store.display(*hdr_path_ty)
                            ),
                        )
                        .with_stmt(lp.stmt),
                    );
                }
                Some(_) => {}
            }
        }

        for &arr_bid in &lp.header_array_nonempty {
            if !lp.backedge_array_nonempty.contains(&arr_bid) {
                violations.push(
                    ProofViolation::new(
                        ProofViolationKind::NonInductiveLoopInvariant,
                        format!(
                            "loop header claims array binding #{} is non-empty, but backedge dropped non-empty fact",
                            arr_bid.0
                        ),
                    )
                    .with_stmt(lp.stmt)
                    .with_binding(arr_bid),
                );
            }
        }
    }
}

pub(crate) fn check_captures(
    res: &UnitInferenceResult,
    cert: &UnitProofCertificate,
    violations: &mut Vec<ProofViolation>,
) {
    for cap in &cert.capture_certificates {
        if cap.dominated_post_init {
            continue;
        }
        if !is_sound_sub(res, cap.creation_ty, cap.captured_ty) {
            violations.push(
                ProofViolation::new(
                    ProofViolationKind::UnsoundClosureCapture,
                    format!(
                        "closure capture of binding #{} has creation type `{}` not assignable to captured type `{}`",
                        cap.binding.0,
                        res.store.display(cap.creation_ty),
                        res.store.display(cap.captured_ty)
                    ),
                )
                .with_expr(cap.closure_expr)
                .with_binding(cap.binding),
            );
        }
        if !is_sound_sub(res, cap.all_writes_union_ty, cap.captured_ty) {
            violations.push(
                ProofViolation::new(
                    ProofViolationKind::UnsoundClosureCapture,
                    format!(
                        "closure capture of binding #{} misses writes union `{}` (captured `{}`)",
                        cap.binding.0,
                        res.store.display(cap.all_writes_union_ty),
                        res.store.display(cap.captured_ty)
                    ),
                )
                .with_expr(cap.closure_expr)
                .with_binding(cap.binding),
            );
        }
    }
}

pub(crate) fn check_try_catch(
    res: &UnitInferenceResult,
    cert: &UnitProofCertificate,
    violations: &mut Vec<ProofViolation>,
) {
    for tc in &cert.try_catch_certificates {
        for &(bid, join_ty) in &tc.may_throw_join_bindings {
            if let Some(catch_ty) = lookup_binding_ty(&tc.catch_entry_bindings, bid)
                && !is_sound_sub(res, join_ty, catch_ty)
            {
                violations.push(
                    ProofViolation::new(
                        ProofViolationKind::UnsoundCatchEntry,
                        format!(
                            "try/catch binding #{} may-throw join `{}` not included in catch entry `{}`",
                            bid.0,
                            res.store.display(join_ty),
                            res.store.display(catch_ty)
                        ),
                    )
                    .with_stmt(tc.stmt)
                    .with_binding(bid),
                );
            }
        }
    }
}
