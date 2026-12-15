//! Units not lowered after an error of the check (§18.1).

use crate::test_support::sweep::{Rng, Texts, check_file, check_input, input_of};

#[test]
fn failed_units_stop_their_users_but_not_independent_roots() {
    // Without Str, lowering must reach verification. With Str, only the
    // independent canary may report E0200, never the reader marked by $ or #.
    // For a default read only during lowering, mark the body after the call.
    let rows = [
        // An impl heading and a member, then a struct and its field defaults.
        ("E0302", "struct T { x: Missing }\nimpl T { fn read($) -> U32 { 0 } }", ""),
        ("E0401", "struct T { x: U32 }\nimpl T { fn bad() -> U32 { true } }\nfn read($) -> U32 { T.bad() }", ""),
        ("E0302", "struct T { x: Missing, y: U32 = 0 - 1 }\nfn read($t: T) -> U32 { 0 }", ""),
        ("E0304", "struct T { x: U32 = 1, x: U32 = 2 }\nfn read($) -> T { T { ... } }", ""),
        ("E0304", "struct T { x: U32 = 1 }\nstruct T { x: U32 = 2 }\nfn read($t: T) -> U32 { 0 }", ""),
        ("E0304", "struct T { x: U32, x: U32, y: U32 = 0 - 1 }\nfn read($t: T) -> U32 { 0 }", ""),
        ("E0304", "struct T: Default { x: U32 = 1, x: U32 = 2 }\nfn read($) -> T { T.default() }", ""),
        ("E0401", "struct T: Default { x: U32 = true }\nfn read() -> T {\n  let t = T.default()\n  #t\n}", ""),
        // Attribute values, generated items and a caller through an instance.
        (
            "E0302",
            "use absent.{K}\n\
             flow f(x: F32 at sample, \
             @param(min: 0.0, max: 1.0, default: K) p: F32 at block) -> F32 at sample { x * p }\n\
             fn read($t: f.Params) -> U32 { 0 }",
            "",
        ),
        (
            "E0302",
            "use absent.{K}\n\
             flow f(x: F32 at sample, \
             @param(min: K, max: 1.0, default: 0.5) p: F32 at block) -> F32 at sample { x * p }\n\
             fn read($t: f.Params) -> U32 { 0 }",
            "",
        ),
        (
            "E0302",
            "use absent.{K}\n\
             flow f(x: F32 at sample, \
             @param(min: 0.0, max: 1.0, default: 0.5, label: K) p: F32 at block) -> F32 at sample { x * p }\n\
             fn read($t: f.Params) -> U32 { 0 }",
            "",
        ),
        (
            "E0401",
            "const K: F32 = true\n\
             flow f(x: F32 at sample, \
             @param(min: 0.0, max: 1.0, default: K) p: F32 at block) -> F32 at sample { x * p }\n\
             flow g(x: F32 at sample) -> F32 at sample { f~(x, 0.5) }\n\
             fn read($t: g.Rendered) -> U32 { 0 }",
            "",
        ),
        ("E0302", "flow f(x: F32 at sample) -> F32 at sample { missing }\nfn read($t: f.Rendered) -> U32 { 0 }", ""),
        // Alias expansion and cycles reported only at a use.
        ("E0302", "type T = Missing\ntype A = T\nfn read($t: A) -> U32 { 0 }", ""),
        ("E0310", "use b.{B}\npub const A: U32 = B\nfn read($) -> U32 { A }", "use a.{A}\npub const B: U32 = A"),
        (
            "E0310",
            "use b.{fb}\n\
             pub flow fa(x: F32 at sample) -> F32 at sample { fb~(x) }\n\
             fn read($t: fa.Rendered) -> U32 { 0 }",
            "use a.{fa}\npub flow fb(x: F32 at sample) -> F32 at sample { fa~(x) }",
        ),
        ("E0310", "use b.{B}\npub type A = B\nfn read($t: A) -> U32 { 0 }", "use a.{A}\npub type B = A"),
    ];
    for (code, a, b) in rows {
        for marked in [false, true] {
            let mut files = Texts::new();
            let src = a
                .replace('$', if marked { "s: Str, " } else { "" })
                .replace('#', if marked { "let _ = \"marker\"\n  " } else { "" });
            files.insert("a.onsa".into(), format!("{src}\n"));
            if !b.is_empty() {
                files.insert("b.onsa".into(), format!("{b}\n"));
            }
            if marked {
                files.insert("canary.onsa".into(), "pub fn independent(s: Str) -> U32 { 0 }\n".into());
            }
            let c = check_input(&input_of("held", &files));
            assert_eq!(c.code, 1, "{files:?}\n{}", c.stderr);
            assert_eq!(c.of_code(code).len(), 1, "{files:?}\n{:?}", c.diags);
            assert_eq!(c.diags.len(), 1 + usize::from(marked), "{files:?}\n{:?}", c.diags);
            if marked {
                assert!(matches!(&c.of_code("E0200")[..], [d] if d.file == "canary.onsa"), "{files:?}\n{:?}", c.diags);
            }
        }
    }
}

#[test]
fn deleting_or_duplicating_a_line_does_not_break_lowering() {
    let mut rng = Rng::new(11);
    for (name, src) in [
        ("gain", include_str!("../../../../tests/spec/flow/gain.onsa")),
        ("before", include_str!("../../../../tests/spec/flow/generated_before_flow.onsa")),
        ("inputs", include_str!("../../../../tests/spec/flow/flow_gen_args_run_inputs.onsa")),
        ("param", include_str!("../../../../tests/spec/flow_semantics/param_value_typed.onsa")),
        ("assoc", include_str!("../../../../tests/spec/flow_semantics/scalar_assoc_const_param.onsa")),
        ("generic", include_str!("../../../../tests/spec/derive/field_default_generic.onsa")),
        ("values", include_str!("../../../../tests/spec/derive/field_default_values.onsa")),
        ("params", include_str!("../../../../tests/spec/derive/field_default_params.onsa")),
        ("panics", include_str!("../../../../tests/spec/negative/field_default_panics.onsa")),
        ("cycle", include_str!("../../../../tests/spec/negative/struct_fill_cycle.onsa")),
    ] {
        let lines: Vec<_> = src.lines().collect();
        let mut code: Vec<_> = lines
            .iter()
            .enumerate()
            .filter_map(|(i, l)| (!l.trim().is_empty() && !l.trim_start().starts_with("//")).then_some(i))
            .collect();
        rng.shuffle(&mut code);
        for &i in &code[..4] {
            for copies in [0, 2] {
                let mut changed = lines.clone();
                changed.splice(i..=i, std::iter::repeat_n(lines[i], copies));
                let c = check_file("main.onsa", &changed.join("\n"));
                assert_ne!(c.code, 101, "{name} line {} x {copies}: {}", i + 1, c.stderr);
            }
        }
    }
}
