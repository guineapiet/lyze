use std::collections::HashSet;
use std::path::PathBuf;
use std::process::Command;

use lyze_db::{Durability, FileKind, JsUnit, RootDatabase};
use lyze_hir::{unit_hir, unit_source_map};
use lyze_syntax::CanonF64;
use lyze_types::{
    BoundVal, InferOptions, NanState, NumDomain, StrDomain, Ty, TypeId, TypeStore, ZeroSign,
    infer_unit,
};
use serde_json::Value;

fn load_cube() -> Value {
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let script = manifest_dir.join("../../tools/gen_v8_operator_cube.mjs");
    let out = Command::new("node")
        .arg(&script)
        .output()
        .expect("node binary required for v8_operator_cube");
    assert!(out.status.success(), "node failed: {:?}", out.status);
    serde_json::from_slice(&out.stdout).expect("valid cube json")
}

fn is_pure_cat(cat: &str) -> bool {
    matches!(
        cat,
        "num" | "bigint" | "str" | "bool" | "null" | "undef" | "sym" | "null_proto"
    )
}

fn is_prim_or_null_proto_throw_op(op: &str, l_cat: &str, r_cat: &str) -> bool {
    if op == "in" || op == "instanceof" {
        return matches!(
            r_cat,
            "num" | "bigint" | "str" | "bool" | "null" | "undef" | "sym"
        );
    }
    is_pure_cat(l_cat) && is_pure_cat(r_cat)
}

fn num_domain_contains(dom: &NumDomain, f: f64, is_neg_zero: bool) -> bool {
    if f.is_nan() {
        return !matches!(dom.nan, NanState::Absent);
    }
    if f == 0.0 {
        let sign_ok = match dom.zero_sign {
            ZeroSign::Both => true,
            ZeroSign::Neg => is_neg_zero,
            ZeroSign::Pos => !is_neg_zero,
        };
        if !sign_ok {
            return false;
        }
    }
    if dom.is_int && (!f.is_finite() || f.fract() != 0.0) {
        return false;
    }
    if dom.intervals.is_empty() {
        return false;
    }
    let val_bv = BoundVal::finite(f);
    dom.intervals.iter().any(|iv| {
        let lo_cmp = val_bv.cmp_val(iv.lo.val);
        let lo_ok = if iv.lo.inclusive {
            !matches!(lo_cmp, std::cmp::Ordering::Less)
        } else {
            matches!(lo_cmp, std::cmp::Ordering::Greater)
        };
        let hi_cmp = val_bv.cmp_val(iv.hi.val);
        let hi_ok = if iv.hi.inclusive {
            !matches!(hi_cmp, std::cmp::Ordering::Greater)
        } else {
            matches!(hi_cmp, std::cmp::Ordering::Less)
        };
        lo_ok && hi_ok
    })
}

fn str_domain_contains(dom: &StrDomain, s: &str) -> bool {
    let u16_len = s.encode_utf16().count() as f64;
    if !num_domain_contains(&dom.len, u16_len, false) {
        return false;
    }
    if !dom.prefix.is_empty() && !s.starts_with(dom.prefix.as_ref()) {
        return false;
    }
    if !dom.suffix.is_empty() && !s.ends_with(dom.suffix.as_ref()) {
        return false;
    }
    for sub in &dom.contains {
        if !s.contains(sub.as_ref()) {
            return false;
        }
    }
    for ex in &dom.excludes_lit {
        if s == ex.as_ref() {
            return false;
        }
    }
    for ex in &dom.excludes_sub {
        if s.contains(ex.as_ref()) {
            return false;
        }
    }
    true
}

fn parse_v8_f64(v8_v: &str) -> (f64, bool) {
    if v8_v == "NaN" {
        return (f64::NAN, false);
    }
    if v8_v == "-0" {
        return (-0.0f64, true);
    }
    if v8_v == "Infinity" {
        return (f64::INFINITY, false);
    }
    if v8_v == "-Infinity" {
        return (f64::NEG_INFINITY, false);
    }
    let f = v8_v.parse::<f64>().unwrap_or(f64::NAN);
    (f, f == 0.0 && f.is_sign_negative())
}

fn v8_inhabits_ty(store: &TypeStore, ty: TypeId, v8_t: &str, v8_v: &str) -> bool {
    match store.get(ty) {
        Ty::Never => false,
        Ty::Any | Ty::Unknown | Ty::Dynamic(_) | Ty::Error => true,
        Ty::Union(members) => members
            .iter()
            .any(|&m| v8_inhabits_ty(store, m, v8_t, v8_v)),
        Ty::Number => v8_t == "number",
        Ty::NumberLiteral(bits) => {
            if v8_t != "number" {
                return false;
            }
            let (f, is_neg_zero) = parse_v8_f64(v8_v);
            let actual = if is_neg_zero {
                CanonF64::from_f64(-0.0).bits()
            } else {
                CanonF64::from_f64(f).bits()
            };
            CanonF64::from_wire_bits(*bits).bits() == actual
        }
        Ty::RefinedNumber(dom) => {
            if v8_t != "number" {
                return false;
            }
            let (f, is_neg_zero) = parse_v8_f64(v8_v);
            num_domain_contains(dom, f, is_neg_zero)
        }
        Ty::BigInt => v8_t == "bigint",
        Ty::RefinedBigInt(dom) => {
            if v8_t != "bigint" {
                return false;
            }
            if let Ok(n) = v8_v.parse::<i128>() {
                dom.contains(n)
            } else {
                true
            }
        }
        Ty::String => v8_t == "string",
        Ty::StringLiteral(s) => v8_t == "string" && s.as_ref() == v8_v,
        Ty::RefinedString(dom) => v8_t == "string" && str_domain_contains(dom, v8_v),
        Ty::Boolean => v8_t == "boolean",
        Ty::BoolLiteral(b) => v8_t == "boolean" && (*b == (v8_v == "true")),
        Ty::Null => v8_t == "null",
        Ty::Undefined | Ty::Void => v8_t == "undefined",
        Ty::Symbol | Ty::RefinedSymbol(_) => v8_t == "symbol",
        Ty::Object(_)
        | Ty::Array(_)
        | Ty::Tuple(_)
        | Ty::Promise(_)
        | Ty::Map(_, _)
        | Ty::Set(_) => v8_t == "object" || v8_t == "function",
        Ty::Callable(_) => v8_t == "function",
        Ty::TypeParam(_) => true,
    }
}

fn infer_src(
    src: &str,
) -> (
    lyze_types::UnitInferenceResult,
    std::sync::Arc<lyze_hir::HirUnit>,
    std::sync::Arc<lyze_hir::HirSourceMap>,
) {
    let mut db = RootDatabase::default();
    let file = db.set_file(
        PathBuf::from("/proj/cube.mjs"),
        FileKind::Js,
        src,
        Durability::LOW,
    );
    let unit = JsUnit::Standalone(file);
    let hir = unit_hir(&db, unit);
    let sm = unit_source_map(&db, unit);
    let opts = InferOptions {
        strict: true,
        ..InferOptions::default()
    };
    let res = infer_unit(&hir, &opts);
    (res, hir, sm)
}

fn binding_init_ty(
    res: &lyze_types::UnitInferenceResult,
    hir: &lyze_hir::HirUnit,
    name: &str,
) -> Option<TypeId> {
    for (idx, b) in hir.bindings.iter().enumerate() {
        if b.name.as_ref() == name {
            return res.binding_init_types.get(idx).copied();
        }
    }
    None
}

#[test]
fn v8_operator_cube_exception_and_value_soundness() {
    let cube = load_cube();
    let values = cube["header"]["values"].as_array().expect("values");
    let unary_ops = cube["header"]["unaryOps"].as_array().expect("unaryOps");
    let binary_ops = cube["header"]["binaryOps"].as_array().expect("binaryOps");
    let unary = cube["unary"].as_array().expect("unary");
    let binary = cube["binary"].as_array().expect("binary");

    let total_cells =
        unary_ops.len() * values.len() + binary_ops.len() * values.len() * values.len();
    assert!(
        total_cells >= 40_000,
        "expected >= 40,000 V8 cells, got {total_cells}"
    );

    let mut throw_stmts: Vec<(String, String)> = Vec::new();
    let mut value_stmts: Vec<(String, String, String, String)> = Vec::new();

    for (oi, op_val) in unary_ops.iter().enumerate() {
        let op = op_val.as_str().expect("op str");
        let row = unary[oi].as_array().expect("unary row");
        for (xi, v) in values.iter().enumerate() {
            let cat = v["cat"].as_str().expect("cat");
            let js = v["js"].as_str().expect("js");
            let cell = &row[xi];
            let expr = match op {
                "template" => format!("`${{{js}}}`"),
                "Boolean" | "String" => format!("{op}({js})"),
                _ => format!("{op} ({js})"),
            };
            if let Some(err) = cell.get("e").and_then(|e| e.as_str()) {
                if is_pure_cat(cat) {
                    throw_stmts.push((expr, format!("UNARY {op}({js}) threw {err}")));
                }
            } else {
                let t = cell["t"].as_str().expect("t").to_string();
                let val_s = cell["v"].as_str().expect("v").to_string();
                value_stmts.push((expr, t, val_s, format!("UNARY {op}({js})")));
            }
        }
    }

    for (oi, op_val) in binary_ops.iter().enumerate() {
        let op = op_val.as_str().expect("op str");
        let mat = binary[oi].as_array().expect("bin mat");
        for (li, lv) in values.iter().enumerate() {
            let l_cat = lv["cat"].as_str().expect("l_cat");
            let l_js = lv["js"].as_str().expect("l_js");
            let row = mat[li].as_array().expect("bin row");
            for (ri, rv) in values.iter().enumerate() {
                let r_cat = rv["cat"].as_str().expect("r_cat");
                let r_js = rv["js"].as_str().expect("r_js");
                let cell = &row[ri];
                let expr = format!("({l_js}) {op} ({r_js})");
                if let Some(err) = cell.get("e").and_then(|e| e.as_str()) {
                    if is_prim_or_null_proto_throw_op(op, l_cat, r_cat) {
                        throw_stmts.push((expr, format!("BIN ({l_js}) {op} ({r_js}) threw {err}")));
                    }
                } else {
                    let t = cell["t"].as_str().expect("t").to_string();
                    let val_s = cell["v"].as_str().expect("v").to_string();
                    value_stmts.push((expr, t, val_s, format!("BIN ({l_js}) {op} ({r_js})")));
                }
            }
        }
    }

    let mut throw_violations = Vec::new();
    let chunk_size = 200usize;
    for chunk_start in (0..throw_stmts.len()).step_by(chunk_size) {
        let chunk_end = (chunk_start + chunk_size).min(throw_stmts.len());
        let mut lines = Vec::with_capacity(chunk_end - chunk_start);
        for (k, (expr, _)) in throw_stmts[chunk_start..chunk_end].iter().enumerate() {
            lines.push(format!("const _t{k} = {expr};"));
        }
        let src = lines.join("\n");
        let (res, _hir, sm) = infer_src(&src);
        let throw_src_lines: HashSet<usize> = res
            .diagnostics
            .iter()
            .filter(|d| d.code.as_str() == "always-throws")
            .map(|d| {
                let sp = sm.expr_spans[d.expr.0 as usize];
                src[..sp.start as usize]
                    .bytes()
                    .filter(|&b| b == b'\n')
                    .count()
            })
            .collect();
        for k in 0..(chunk_end - chunk_start) {
            if !throw_src_lines.contains(&k) {
                throw_violations.push(throw_stmts[chunk_start + k].1.clone());
            }
        }
    }

    let mut value_violations = Vec::new();
    let val_chunk_size = 500usize;
    for chunk_start in (0..value_stmts.len()).step_by(val_chunk_size) {
        let chunk_end = (chunk_start + val_chunk_size).min(value_stmts.len());
        let mut lines = Vec::with_capacity(chunk_end - chunk_start);
        for (k, (expr, _, _, _)) in value_stmts[chunk_start..chunk_end].iter().enumerate() {
            lines.push(format!("const _v{k} = {expr};"));
        }
        let src = lines.join("\n");
        let (res, hir, _) = infer_src(&src);
        for k in 0..(chunk_end - chunk_start) {
            let bname = format!("_v{k}");
            let (_, ref t, ref val_s, ref label) = value_stmts[chunk_start + k];
            if let Some(ty) = binding_init_ty(&res, &hir, &bname)
                && !v8_inhabits_ty(&res.store, ty, t, val_s)
            {
                let disp = res.store.display(ty);
                value_violations.push(format!("{label} -> V8 {t}({val_s}), lyze={disp}"));
            }
        }
    }

    println!(
        "V8 Operator Truth-Cube (ALL cells, TypeStore-exact): {total_cells} total, {} throw checked ({} violations), {} value checked ({} violations)",
        throw_stmts.len(),
        throw_violations.len(),
        value_stmts.len(),
        value_violations.len()
    );
    assert!(
        throw_violations.is_empty(),
        "throw soundness violations ({}):\n{}",
        throw_violations.len(),
        throw_violations
            .iter()
            .take(30)
            .cloned()
            .collect::<Vec<_>>()
            .join("\n")
    );
    assert!(
        value_violations.is_empty(),
        "value soundness violations ({}):\n{}",
        value_violations.len(),
        value_violations
            .iter()
            .take(30)
            .cloned()
            .collect::<Vec<_>>()
            .join("\n")
    );
}
