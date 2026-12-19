//! §11.6, §18.2 (R-620, S-1418): names are relative to the module whose interface is printed.

use crate::test_support::*;

fn interface(d: &Dir, args: &[&str]) -> Out {
    let out = run(d.root(), args);
    assert!(out.code == 0 && out.stderr.is_empty(), "{args:?}: {}{}", out.stdout, out.stderr);
    out
}

#[test]
fn same_names_in_two_modules() {
    let d = Dir::bare("same_names");
    d.write(
        "onsa.toml",
        r#"[package]
name = "hm"
edition = "2026"
"#,
    );
    d.write(
        "util.onsa",
        r#"pub flow lp(x: F32 at sample) -> F32 at sample {
  let y = prev~(x)
  y
}
pub struct Pt { a: F32 }
impl Default for Pt { rt fn default() -> Pt { Pt { a: 0.0 } } }
"#,
    );
    d.write(
        "other.onsa",
        r#"pub flow lp(x: F32 at sample) -> F32 at sample {
  let y = prev~(x) + prev~(x)
  y
}
pub struct Pt { a: F32, b: F32 }
impl Default for Pt { rt fn default() -> Pt { Pt { a: 0.0, b: 0.0 } } }
"#,
    );
    d.write(
        "main.onsa",
        r#"use util
use other
pub flow both(x: F32 at sample) -> F32 at sample {
  let a = prev~(util.Pt { a: x })
  let b = prev~(other.Pt { a: x, b: x })
  util.lp~(x) + other.lp~(x) + a.a + b.b
}
pub fn takes(p: util.Pt, q: other.Pt) -> F32 { p.a + q.b }
"#,
    );

    let text = interface(&d, &["interface"]).stdout;
    let main = interface(&d, &["interface", "main.onsa"]).stdout;
    assert_eq!(main, text.split_once("\nmodule other\n").unwrap().0);
    let signature = "pub fn takes(p: util.Pt, q: other.Pt) -> F32";
    assert!(main.lines().any(|l| l == signature), "{main}");
    assert!(main.contains("-> both.Rendered uses {Alloc}"), "{main}");
    for module in ["util", "other"] {
        let body = text.split_once(&format!("module {module}\n")).unwrap().1.split("\nmodule ").next().unwrap();
        for local in ["pub struct Pt ", "pub struct lp.State ", "impl Default for Pt\n  rt fn default() -> Pt"] {
            assert!(body.contains(local), "{body}");
        }
    }

    let doc = doc_of(&interface(&d, &["interface", "--json", "main.onsa"]));
    let items = &doc["modules"][0]["items"];
    assert_eq!(items[1]["signature"], signature);
    assert_eq!(items[1]["params"][0]["ty"], "util.Pt");
    assert_eq!(items[1]["params"][1]["ty"], "other.Pt");
    let state = &items[0]["members"][0];
    assert_eq!(state["name"], "both.State");
    let mut lines = main.lines().skip_while(|l| !l.contains("pub struct both.State")).skip(1);
    let fields = [
        ("a", "prev[util.Pt]"),
        ("b", "prev[other.Pt]"),
        ("_out.lp_0", "util.lp.State"),
        ("_out.lp_1", "other.lp.State"),
    ];
    for (i, (name, ty)) in fields.into_iter().enumerate() {
        assert_eq!(lines.next().unwrap().trim().split_once("  //").unwrap().0, format!("{name}: {ty}"));
        assert_eq!(state["fields"][i]["name"], name);
        assert_eq!(state["fields"][i]["ty"], ty);
    }
}

#[test]
fn unique_and_imported_types() {
    let d = Dir::pkg("imported_types");
    d.write("util.onsa", "pub struct Pt { x: F32 }\n");
    d.write("dsp/osc.onsa", "pub struct Wave { x: F32 }\npub flow lp(x: F32 at sample) -> F32 at sample { x }\n");
    d.write(
        "main.onsa",
        r#"use util.{Pt}
use dsp.osc
use std.text.FixedStr
pub struct Pair { wave: osc.Wave, pt: Pt }
pub type Maybe = Option[Pt]
pub const LABEL: FixedStr[4] = "sine"
pub fn take(p: Pt) -> Option[Pt] { Some(p) }
pub fn keep(move s: osc.lp.State) -> osc.lp.State { s }
"#,
    );
    let text = interface(&d, &["interface"]).stdout;
    for expected in [
        "wave: dsp.osc.Wave ",
        "pt: util.Pt ",
        "pub type Maybe = Option[util.Pt]",
        "pub const LABEL: std.text.FixedStr[4]",
        "pub fn take(p: util.Pt) -> Option[util.Pt]",
        "pub fn keep(move s: dsp.osc.lp.State) -> dsp.osc.lp.State",
    ] {
        assert!(text.contains(expected), "missing {expected} in {text}");
    }
}

#[test]
fn single_module_keeps_local_and_prelude_names() {
    let d = Dir::pkg("local_names");
    d.write("main.onsa", "pub struct Pt { x: F32 }\npub fn take(p: Option[Pt]) -> Option[Pt] { p }\n");
    assert_eq!(
        interface(&d, &["interface"]).stdout,
        "package demo\n\nmodule main\n\npub struct Pt  // Copy; size 4, align 4\n  x: F32  // offset 0\n\npub fn take(p: Option[Pt]) -> Option[Pt]\n"
    );
}

#[test]
fn values_of_types_of_another_module() {
    let d = Dir::pkg("other_values");
    d.write("util.onsa", "pub struct Pt { a: F32 }\npub enum Kind { A, B(F32) }\npub const D: Pt = Pt { a: 5.0 }\n");
    d.write(
        "main.onsa",
        r#"use util
pub const C: util.Pt = util.Pt { a: 1.0 }
pub const L: [util.Kind; 2] = [util.Kind.A, util.Kind.B(2.0)]
pub struct W { p: util.Pt = util.D }
"#,
    );
    let text = interface(&d, &["interface"]).stdout;
    for expected in [
        "pub const C: util.Pt = util.Pt { a: 1.0 }\n",
        "pub const L: [util.Kind; 2] = [util.Kind.A, util.Kind.B(2.0)]\n",
        "  p: util.Pt = util.Pt { a: 5.0 }  //",
        "pub const D: Pt = Pt { a: 5.0 }\n",
    ] {
        assert!(text.contains(expected), "missing {expected} in {text}");
    }
}
