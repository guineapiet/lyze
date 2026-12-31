use std::path::PathBuf;
use std::process::Command;

use lyze_db::{FileKind, RootDatabase, SourceFile};
use lyze_hir::TextSpan;
use lyze_ide::{CheckOptions, TextEdit, code_actions};

fn apply_edits(src: &str, edits: &[TextEdit]) -> String {
    let mut sorted = edits.to_vec();
    sorted.sort_by_key(|a| std::cmp::Reverse(a.span.start));
    let mut out = src.to_string();
    for e in sorted {
        out.replace_range(e.span.start as usize..e.span.end as usize, &e.new_text);
    }
    out
}

fn run_node_stdout(script: &str) -> String {
    let output = Command::new("node")
        .arg("--input-type=module")
        .arg("-e")
        .arg(script)
        .output()
        .expect("run node");
    assert!(
        output.status.success(),
        "node failed: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8_lossy(&output.stdout).trim().to_string()
}

#[test]
fn bug1_unused_binding_object_shorthand_preserves_property_lookup_in_v8() {
    let opts = CheckOptions {
        strict: true,
        ..CheckOptions::default()
    };
    let src = "let reads = [];\nconst obj = new Proxy({ foo: 7, _foo: 999 }, { get(t, k) { reads.push(String(k)); return t[k]; } });\nfunction read(o) { const { foo } = o; }\nread(obj);\nconsole.log(JSON.stringify(reads));\n";
    let db = RootDatabase::new();
    let file = SourceFile::new(&db, PathBuf::from("/b1.js"), FileKind::Js, src.into());
    let pos = src.find("foo }").unwrap() as u32;
    let acts = code_actions(&db, file, TextSpan::new(pos, pos + 3), opts);
    let fix = acts
        .iter()
        .find(|a| a.diagnostic_code == Some("unused-binding"))
        .expect("expected unused-binding quick fix");
    let patched = apply_edits(src, &fix.edits);
    assert!(
        patched.contains("{ foo: _foo }"),
        "expected shorthand rewrite to {{ foo: _foo }}, got: {patched}"
    );
    assert_eq!(run_node_stdout(src), "[\"foo\"]");
    assert_eq!(run_node_stdout(&patched), "[\"foo\"]");
}

#[test]
fn bug1_unused_binding_scope_collision_avoids_redeclaration() {
    let opts = CheckOptions {
        strict: true,
        ..CheckOptions::default()
    };
    let src = "function f() { const _foo = 1; const foo = 2; return _foo; }\nf();\n";
    let db = RootDatabase::new();
    let file = SourceFile::new(&db, PathBuf::from("/b1c.js"), FileKind::Js, src.into());
    let pos = src.find("foo = 2").unwrap() as u32;
    let acts = code_actions(&db, file, TextSpan::new(pos, pos + 3), opts);
    if let Some(fix) = acts
        .iter()
        .find(|a| a.diagnostic_code == Some("unused-binding"))
    {
        let patched = apply_edits(src, &fix.edits);
        assert!(
            patched.contains("const __foo = 2;"),
            "expected collision-free __foo, got: {patched}"
        );
    }
}

#[test]
fn bug2_unbound_method_rejects_impure_call_receiver() {
    let opts = CheckOptions {
        strict: true,
        ..CheckOptions::default()
    };
    let src = r#"class Box {
  val = 1;
  read() { return this.val; }
}
let calls = 0;
function getBox() { calls += 1; return new Box(); }
[1].map(getBox().read);
"#;
    let db = RootDatabase::new();
    let file = SourceFile::new(&db, PathBuf::from("/b2.js"), FileKind::Js, src.into());
    let pos = src.find("getBox().read").unwrap() as u32;
    let acts = code_actions(&db, file, TextSpan::new(pos, pos + 13), opts);
    assert!(
        !acts
            .iter()
            .any(|a| a.diagnostic_code == Some("unbound-method")),
        "must not emit .bind(getBox()) which duplicates side effects"
    );
}

#[test]
fn bug3_may_throw_same_line_sibling_decl_not_trapped_in_try() {
    let opts = CheckOptions {
        strict: true,
        ..CheckOptions::default()
    };
    let src = "/** @throws {RangeError} */\nfunction risky() { return new Array(-1); }\nfunction run() {\n  const a = 1; risky();\n  return a;\n}\nrun();\n";
    let db = RootDatabase::new();
    let file = SourceFile::new(&db, PathBuf::from("/b3.js"), FileKind::Js, src.into());
    let pos = src.find("risky();").unwrap() as u32;
    let acts = code_actions(&db, file, TextSpan::new(pos, pos + 7), opts);
    if let Some(fix) = acts.iter().find(|a| a.diagnostic_code == Some("may-throw")) {
        let patched = apply_edits(src, &fix.edits);
        assert!(
            patched.contains("const a = 1; try { risky(); }"),
            "sibling const a = 1 must stay outside try block, got: {patched}"
        );
    }
}

#[test]
fn bug4_nullable_access_rejects_assignment_lhs() {
    let opts = CheckOptions {
        strict: true,
        ..CheckOptions::default()
    };
    let src =
        "/** @param {{ name: string } | null} u */\nexport function f(u) { u.name = \"x\"; }\n";
    let db = RootDatabase::new();
    let file = SourceFile::new(&db, PathBuf::from("/b4.js"), FileKind::Js, src.into());
    let pos = src.find("u.name").unwrap() as u32;
    let acts = code_actions(&db, file, TextSpan::new(pos, pos + 6), opts);
    assert!(
        !acts
            .iter()
            .any(|a| a.diagnostic_code == Some("nullable-access")),
        "must not emit illegal optional chaining on assignment LHS"
    );
}

#[test]
fn bug5_floating_promise_sync_closure_inside_async_method_never_emits_await() {
    let opts = CheckOptions {
        strict: true,
        ..CheckOptions::default()
    };
    let src = r#"class Runner {
  async run(items) {
    items.forEach(() => {
      fetch("https://example.com");
    });
  }
}
export { Runner };
"#;
    let db = RootDatabase::new();
    let file = SourceFile::new(&db, PathBuf::from("/b5.js"), FileKind::Js, src.into());
    let pos = src.find("fetch(").unwrap() as u32;
    let acts = code_actions(&db, file, TextSpan::new(pos, pos + 5), opts);
    assert!(
        !acts.iter().any(|a| a.title.contains("await")),
        "must not emit illegal await inside sync closure within async method: {acts:?}"
    );
    assert!(
        acts.iter().any(|a| a.title.contains("void")),
        "should still offer void quick fix"
    );
}
