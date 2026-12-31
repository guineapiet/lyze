use std::fs;
use std::path::Path;

use lyze_syntax::CanonF64;
use lyze_types::{BigIntDomain, Truth3, TypeId, TypeStore};
use serde_json::Value;

fn parse_hex_u64(s: &str) -> u64 {
    u64::from_str_radix(s.trim_start_matches("0x"), 16).unwrap()
}

fn parse_truth3(s: &str) -> Truth3 {
    match s {
        "false" => Truth3::False,
        "true" => Truth3::True,
        "maybe" => Truth3::Maybe,
        other => panic!("unexpected truth3 value: {other}"),
    }
}

fn parse_base_ty(s: &str) -> TypeId {
    match s {
        "never" => TypeStore::NEVER,
        "number" => TypeStore::NUMBER,
        "string" => TypeStore::STRING,
        "bigint" => TypeStore::BIGINT,
        "null" => TypeStore::NULL,
        "unknown" => TypeStore::UNKNOWN,
        other => panic!("unexpected base ty: {other}"),
    }
}

fn collect_lean_files(dir: &Path, out: &mut Vec<std::path::PathBuf>) {
    for entry in fs::read_dir(dir).unwrap() {
        let entry = entry.unwrap();
        let path = entry.path();
        if path.is_dir() {
            if path.file_name().is_some_and(|n| n == ".lake") {
                continue;
            }
            collect_lean_files(&path, out);
        } else if path.extension().is_some_and(|e| e == "lean") {
            out.push(path);
        }
    }
}

#[test]
fn lean_formal_sources_have_zero_sorry_or_axiom() {
    let manifest_dir = Path::new(env!("CARGO_MANIFEST_DIR"));
    let formal_dir = manifest_dir.join("../../formal");
    let mut files = Vec::new();
    collect_lean_files(&formal_dir, &mut files);
    assert!(
        files.len() >= 5,
        "expected at least 5 lean files in formal/, found {}",
        files.len()
    );
    for file in files {
        let src = fs::read_to_string(&file).unwrap();
        for tok in src.split(|c: char| !c.is_alphanumeric() && c != '_') {
            assert_ne!(tok, "sorry", "found `sorry` in {}", file.display());
            assert_ne!(tok, "admit", "found `admit` in {}", file.display());
            assert_ne!(tok, "axiom", "found `axiom` in {}", file.display());
        }
    }
}

#[test]
fn lean_exported_vectors_match_rust_bit_exact() {
    let manifest_dir = Path::new(env!("CARGO_MANIFEST_DIR"));
    let fixture = manifest_dir.join("fixtures/lean_vectors.jsonl");
    let text = fs::read_to_string(&fixture).unwrap();
    let mut count = 0usize;

    for line in text.lines() {
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        let v: Value = serde_json::from_str(trimmed).unwrap();
        let kind = v["kind"].as_str().unwrap();
        count += 1;

        match kind {
            "canon_f64" => {
                let raw = parse_hex_u64(v["in"].as_str().unwrap());
                let exp_canon = parse_hex_u64(v["canon"].as_str().unwrap());
                let exp_svz = parse_hex_u64(v["svz"].as_str().unwrap());
                let exp_zero = v["eq_zero"].as_bool().unwrap();
                let actual = CanonF64::from_wire_bits(raw);
                assert_eq!(actual.bits(), exp_canon, "canon mismatch for {raw:#018x}");
                assert_eq!(
                    actual.same_value_zero().bits(),
                    exp_svz,
                    "svz mismatch for {raw:#018x}"
                );
                assert_eq!(
                    actual.is_any_zero(),
                    exp_zero,
                    "eq_zero mismatch for {raw:#018x}"
                );
            }
            "truth3_not" => {
                let a = parse_truth3(v["a"].as_str().unwrap());
                let exp = parse_truth3(v["out"].as_str().unwrap());
                assert_eq!(!a, exp);
            }
            "truth3_bin" => {
                let a = parse_truth3(v["a"].as_str().unwrap());
                let b = parse_truth3(v["b"].as_str().unwrap());
                let exp_and = parse_truth3(v["and"].as_str().unwrap());
                let exp_or = parse_truth3(v["or"].as_str().unwrap());
                assert_eq!(a.and(b), exp_and, "and mismatch for {a:?}, {b:?}");
                assert_eq!(a.or(b), exp_or, "or mismatch for {a:?}, {b:?}");
            }
            "bigint_shl" => {
                let a = v["a"].as_i64().unwrap() as i128;
                let b = v["b"].as_i64().unwrap() as i128;
                let exp = v["out"].as_str().unwrap();
                let actual = BigIntDomain::singleton(a).shl(&BigIntDomain::singleton(b));
                if let Some(rest) = exp.strip_prefix("exact:") {
                    let expected_v: i128 = rest.parse().unwrap();
                    assert_eq!(
                        actual.singleton_value(),
                        Some(expected_v),
                        "shl exact mismatch for {a} << {b}"
                    );
                } else if exp == "pos_overflow" {
                    assert!(
                        actual.singleton_value().is_none()
                            && !actual.contains(-1)
                            && !actual.contains(0),
                        "expected positive overflow widening for {a} << {b}, got {actual:?}"
                    );
                } else if exp == "neg_overflow" {
                    assert!(
                        actual.singleton_value().is_none()
                            && !actual.contains(1)
                            && !actual.contains(0),
                        "expected negative overflow widening for {a} << {b}, got {actual:?}"
                    );
                } else if exp == "top" {
                    assert!(
                        actual.is_top(),
                        "expected top for {a} << {b}, got {actual:?}"
                    );
                } else {
                    panic!("unknown bigint_shl outcome: {exp}");
                }
            }
            "lattice" => {
                let mut store = TypeStore::new();
                let a = parse_base_ty(v["a"].as_str().unwrap());
                let b = parse_base_ty(v["b"].as_str().unwrap());
                let exp_leq = v["leq"].as_bool().unwrap();
                let exp_meet = parse_base_ty(v["meet"].as_str().unwrap());
                let exp_join = parse_base_ty(v["join"].as_str().unwrap());
                assert_eq!(
                    store.is_assignable(a, b),
                    exp_leq,
                    "leq mismatch for {a:?} <: {b:?}"
                );
                assert_eq!(
                    store.meet(a, b),
                    exp_meet,
                    "meet mismatch for {a:?} & {b:?}"
                );
                let actual_join = store.union([a, b]);
                assert!(store.is_assignable(a, actual_join));
                assert!(store.is_assignable(b, actual_join));
                if exp_join != TypeStore::UNKNOWN {
                    assert_eq!(actual_join, exp_join, "join mismatch for {a:?} | {b:?}");
                } else {
                    assert!(
                        store.is_assignable(actual_join, TypeStore::UNKNOWN),
                        "join upper bound mismatch for {a:?} | {b:?}"
                    );
                }
            }
            other => panic!("unexpected vector kind: {other}"),
        }
    }

    assert!(count >= 60, "expected >= 60 Lean vectors, got {count}");
}
