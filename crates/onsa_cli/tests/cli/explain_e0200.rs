//! `onsa explain E0200` lists what this version does not support (spec §18.1,
//! S-224, W2-07): every feature of `onsa_diag::unsupported`, the list every
//! E0200 comes from, once.

use std::process::Command;

use crate::test_support::Dir;
use onsa_diag::unsupported::{Feature, list_line};

#[test]
fn explain_e0200_lists_every_unsupported_feature() {
    let out = Command::new(env!("CARGO_BIN_EXE_onsa")).args(["explain", "E0200"]).output().expect("run onsa");
    assert_eq!(out.status.code(), Some(0), "{out:?}");
    let text = String::from_utf8(out.stdout).expect("UTF-8 output");
    assert!(text.starts_with("# E0200: "), "{text}");
    assert!(!text.contains("No long explanation"), "{text}");
    assert!(!Feature::ALL.is_empty());
    for &f in Feature::ALL {
        let line = list_line(f);
        assert_eq!(text.lines().filter(|l| *l == line).count(), 1, "{line}\n---\n{text}");
    }
    for want in ["or-patterns with bindings", "`return`, `break`, `continue` or `?` that leaves the body of a `par`"] {
        assert!(text.contains(want), "{want}\n---\n{text}");
    }
}

/// An E0200 of lowering names the offending source (`found`, §18.1) and
/// carries the form this version accepts as a note.
#[test]
fn a_lowering_e0200_has_found_and_a_note() {
    let dir = Dir::bare("e0200_found");
    let file = dir.0.join("m.onsa");
    std::fs::write(
        &file,
        "pub enum E {\n  A(Buf[F32], Buf[F32]),\n  B(Buf[F32], Buf[F32]),\n}\n\n\
         pub fn f(move e: E) -> U32 uses {Alloc} {\n  match move e { E.A(n, _) | E.B(_, n) => n.len() }\n}\n\n\
         test \"t\" {\n  assert f(E.A(Buf.zeroed(1), Buf.zeroed(2))) == 1\n}\n",
    )
    .unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_onsa"))
        .args(["test", "--json", file.to_str().unwrap()])
        .output()
        .expect("run onsa");
    assert_eq!(out.status.code(), Some(1), "{out:?}");
    let v: serde_json::Value = serde_json::from_slice(&out.stdout).expect("JSON");
    // The document of `onsa test --json` (§18.1, S-233): no test ran.
    assert_eq!(v["tests"].as_array().map(Vec::len), Some(0), "{v}");
    let d = &v["diagnostics"][0];
    assert_eq!(d["code"], "E0200", "{v}");
    assert_eq!(d["found"], "E.A(n, _) | E.B(_, n)", "{v}");
    assert_eq!(d["notes"].as_array().map(Vec::len), Some(1), "{v}");
}
