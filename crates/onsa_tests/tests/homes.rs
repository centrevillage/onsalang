//! §5.1–5.4, §7, §12.7. The interpreter uses the logical locals. Compare
//! both paths of each function to one C program using the chosen storage.
use onsa_interp::{Interp, Value};
use onsa_tests::{fragment, host};
use std::fmt::Write as _;

const CASES: usize = 60;
const INPUTS: [u32; 4] = [0, 1, 6, 9];

fn program() -> String {
    let mut text = String::from(
        r#"// onsa.toml
// [package]
// name = "copies"
// edition = "2026"
// [export]
// prefix = "c_"
// [targets.t]
// kind = "source"
// lang = "c"
// platform = "host"
// panic = "poison"
// provides = []
// [test]
// host = [
"#,
    );
    for i in 0..CASES {
        writeln!(text, "// {{ name = \"f{i}\", target = \"t\", fn = \"copies.f{i}\", steps = [").unwrap();
        for x in INPUTS {
            writeln!(text, "// {{ call = \"fn\", args = {{ x = {x} }}, status = 0, result = 0 }},").unwrap();
        }
        text.push_str("// ] },\n");
    }
    text.push_str(
        r#"// ]

use std.array
struct P { v: [U32; 4], n: U32 }
struct Pair { l: P, r: P }
struct Nested { l: P, r: Pair }
fn mk(x: U32) -> P { P { v: [x, x+1, x+2, x+3], n: x+4 } }
fn sig(a: P) -> U32 { a.v[0] + 3*a.v[1] + 5*a.v[2] + 7*a.v[3] + 11*a.n }
fn wrap(p: P) -> P { mk(p.n + 1) }
fn pair_sig(p: Pair) -> U32 { sig(p.l) + 31*sig(p.r) }
fn change(inout p: P, x: U32) {
  p.n = x + 31
  if x > 3 { return }
  p.v[2] = 17
}
fn view(s: Span[U32]) -> U32 { s[1] + 9*s[3] }
"#,
    );
    // Each row gives the result type, the tail after copying v to w, and
    // the observation of the returned value in the exported function.
    let pair = ("Pair", "pair_sig(r)");
    let literals = [
        (pair, "Pair { l: v, r: wrap(w) }"),
        (pair, "return Pair { l: v, r: wrap(w) }"),
        (pair, "let u = w\n Pair { l: v, r: wrap(u) }"),
        (pair, "Pair { l: wrap(w), r: v }"),
        (pair, "Pair { l: v, r: mk(w.n) }"),
        (pair, "Pair { l: v, r: if x > 2 { let u = w\n wrap(u) } else { mk(x) } }"),
        (pair, "let c = Pair { l: v, r: wrap(w) }\n c"),
        (("Nested", "sig(r.l) + 31*pair_sig(r.r)"), "Nested { l: v, r: Pair { l: wrap(w), r: mk(x) } }"),
        (("(P, P)", "sig(r.0) + 31*sig(r.1)"), "(v, wrap(w))"),
        (("Option[(P, P)]", "match r { Some(t) => sig(t.0) + 31*sig(t.1), None => 0 }"), "Some((v, wrap(w)))"),
        (pair, "var o = Nested { l: v, r: Pair { l: mk(x), r: mk(x) } }\n o.r = Pair { l: v, r: wrap(w) }\n o.r"),
        (("U32", "r"), "pair_sig(Pair { l: v, r: wrap(w) })"),
        (pair, "if x > 2 { let a = wrap(w)\n let b = a\n Pair { l: a, r: wrap(b) } } else { Pair { l: w, r: v } }"),
    ];
    let mut seed = 1009u32;
    for i in 0..CASES {
        seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
        let (k, n) = (seed >> 30, 1 + (seed >> 12) % 17);
        let (a, b) = if seed & 256 == 0 { ("a", "b") } else { ("b", "a") };
        if let Some(&((ty, observe), tail)) = literals.get(i) {
            writeln!(
                text,
                "fn literal{i}(x: U32) -> {ty} {{
  var v = mk(x + {n})
  let w = v
  {tail}
}}
@export
pub fn f{i}(x: U32) -> U32 {{
  let r = literal{i}(x)
  {observe}
}}"
            )
            .unwrap();
            continue;
        }
        writeln!(
            text,
            "@export\npub fn f{i}(x: U32) -> U32 {{
  var a = mk(x + {n})
  var b = a
  let c = {b}
  var h = sig(c)"
        )
        .unwrap();
        let action = match i % 10 {
            0 => format!("{a}.v[{k}] = x + 19"),
            1 => format!("if x > 2 {{ {a}.n = 7 }} else {{ {b}.v[{k}] = 43 }}"),
            2 => format!("for j in 0 ..< 4 {{ h = h + sig(c)\n {a}.v[j] = j + x }}"),
            3 => format!("let d = mk(x)\n if x > 2 {{ return sig({a}) }}\n {a} = d"),
            4 => format!("change(inout {a}, x)"),
            5 => format!("{a}.v[{k}] = 101\n h = view(c.v.slice(0, 4))"),
            6 => format!("{a}.v = array.from_fn(fn(j: U32) -> U32 {{ c.v[3-j] + {b}.n }})"),
            7 => format!("var o = Some({a})\n h = match o {{ Some(p) => {{ o = Some(mk(x))\n sig(p) }}, _ => 0 }}"),
            8 => format!("{a} = if x > 3 {{ let t = mk(x)\n t }} else {{ {b} }}"),
            _ => format!("var d = mk(x)\n d.v[{k}] = {b}.n\n {a} = d"),
        };
        writeln!(text, "  {action}\n  h + 7*sig(a) + 31*sig(b) + 97*sig(c)\n}}").unwrap();
    }
    text
}

#[test]
fn copies_agree_with_the_interpreter() {
    let text = program();
    let mut frag = fragment::parse(&text).unwrap().unwrap();
    let input = onsa_driver::PackageInput {
        manifest: frag.manifest_source("copies.onsa"),
        files: vec![onsa_driver::SourceFile { path: "copies.onsa".into(), text }],
        ..Default::default()
    };
    let mut loaded = onsa_driver::Loaded::from_input(input).unwrap();
    let analyzed = onsa_driver::analyze_loaded(&mut loaded).unwrap();
    assert!(analyzed.diagnostics.is_empty(), "{}", onsa_diag::to_text(&loaded.sources, &analyzed.diagnostics));
    let out = onsa_driver::build_analyzed(&loaded, &analyzed, "t").unwrap();
    let interp = Interp::new(&out.module);
    let mut homes = 0;
    for seq in &mut frag.test.host {
        let id = interp.fn_by_name(seq.fn_.as_ref().unwrap()).unwrap();
        homes += out.module.fn_(id).homes.len();
        assert_eq!(seq.steps.len(), INPUTS.len());
        for (step, x) in seq.steps.iter_mut().zip(INPUTS) {
            let v = interp.call(id, vec![Value::U32(x)]).unwrap();
            step.result = Some(toml::Value::Integer(v.to_i128().unwrap().try_into().unwrap()));
        }
    }
    assert!(homes > 0);
    let run = host::run_target("t", &frag.test.host.iter().collect::<Vec<_>>(), &out);
    assert_eq!(run.results.len(), CASES, "{run:?}");
    for seq in &run.results {
        assert!(
            matches!(seq.outcome, host::Outcome::Passed { compared } if compared == 2 * INPUTS.len()),
            "{seq:?} {run:?}"
        );
    }
}
