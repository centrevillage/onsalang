//! Units not lowered after an error of the check (§18.1).

use crate::test_support::sweep::{Rng, Texts, check_file, check_input, ended_well, input_of};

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
    check_rows(&rows);
}

/// Checks each row (the code of the one mistake, the text of `a.onsa`, the text of `b.onsa` or empty) twice: without a `Str`, which lowering must get through to the verifier, and with one
/// (`$` is a parameter `s: Str`, `#` a statement `let _ = "marker"`), where the only E0200 is the one of an independent function: a `Str` of a unit that is not lowered is no diagnostic.
fn check_rows(rows: &[(&str, &str, &str)]) {
    for &(code, a, b) in rows {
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

/// R-611, S-1362 (W9-12 B4b-2a): a type alias whose type argument has a mistake of the checks (a name that is not found, a struct that repeats a field, a prefix `-` that is no `U32`, an alias of
/// another module) is an error type, reported once (§4.4: "別名の右辺の型に、使う位置によらない誤り…があれば、別名の宣言に報告し、別名を誤りの型として扱う（使う所には出さない）"; §18.1). The
/// units that read it (`$` is the `Str` that would be an E0200 if the unit were lowered) are not lowered and have no diagnostic (§18.1: "読めなかった部分を使う側には診断を出さない"; S-1362): the
/// head of a path of an associated constant, directly and through a constant, and of an associated function, a pattern, a struct literal, and the body of a flow whose generated type another unit reads.
#[test]
fn an_alias_that_has_a_mistake_in_its_arguments_stops_the_units_that_read_it() {
    let rows = [
        // An associated constant, through a constant of the alias.
        (
            "E0302",
            "struct Sh[T] { x: U32 }\nimpl[T] Sh[T] { const B: U32 = 2 }\ntype C = Sh[Nope]\nconst K: U32 = C.B\nfn read($) -> U32 { K }",
            "",
        ),
        // An associated function.
        (
            "E0302",
            "struct Sh[T] { x: U32 }\nimpl[T] Sh[T] { fn mk() -> U32 { 2 } }\ntype C = Sh[Nope]\nfn read($) -> U32 { C.mk() }",
            "",
        ),
        // A pattern.
        (
            "E0302",
            "struct Sh[T] { x: U32 }\nimpl[T] Sh[T] { const B: U32 = 2 }\ntype C = Sh[Nope]\n\
             fn read($v: U32) -> Bool { match v { C.B => true, _ => false } }",
            "",
        ),
        // A struct literal.
        (
            "E0302",
            "struct Sh[T] { x: U32 }\nimpl[T] Sh[T] { const B: U32 = 2 }\ntype C = Sh[Nope]\nfn read($) -> U32 { C { x: 1 }.x }",
            "",
        ),
        // The body of a flow, and a unit that reads its generated type.
        (
            "E0302",
            "struct Sh[T] { x: U32 }\nimpl[T] Sh[T] { const B: U32 = 2 }\ntype C = Sh[Nope]\n\
             flow f(x: F32 at sample) -> F32 at sample { x * F32.round_from(C.B) }\n\
             fn read($t: f.Rendered) -> U32 { 0 }",
            "",
        ),
        // The mistake is in the declaration of the type argument.
        (
            "E0304",
            "struct Sh[T] { x: U32 }\nimpl[T] Sh[T] { const B: U32 = 2 }\nstruct Rep { a: U32, a: U32 }\ntype C = Sh[Rep]\nfn read($) -> U32 { C.B }",
            "",
        ),
        // A const argument that is no `U32`.
        (
            "E0401",
            "struct Rg[T, const N: U32] { a: [T; N] }\nimpl[T, const N: U32] Rg[T, N] { const CAP: U32 = N }\ntype C = Rg[F32, -1]\nfn read($) -> U32 { C.CAP }",
            "",
        ),
        // The alias is declared in another module.
        (
            "E0302",
            "use b.{C}\nfn read($) -> U32 { C.B }",
            "pub struct Sh[T] { x: U32 }\nimpl[T] Sh[T] { pub const B: U32 = 2 }\npub type C = Sh[Nope]",
        ),
    ];
    check_rows(&rows);
}

#[test]
fn an_array_length_reads_the_alias_of_its_associated_constant() {
    // §4.4, S-744, S-1350: C is the first declaration of the cycle through
    // X, even when the path to C.BASE passes through a function. A mistake
    // in C alone is reported there, never at a use (§18.1).
    for (read, call) in [
        ("fn h(a: [U32; C.BASE]) -> U32 { a[0] }", "h([1, 2, 3])"),
        ("fn h() -> [U32; C.BASE] { [1, 2, 3] }", "h()[0]"),
        ("const A: [U32; C.BASE] = [1, 2, 3]\nfn h() -> U32 { A[0] }", "h()"),
        ("type A = [U32; C.BASE]\nfn h(a: A) -> U32 { a[0] }", "h([1, 2, 3])"),
        ("fn h() -> U32 {\n  let a: [U32; C.BASE] = [1, 2, 3]\n  a[0]\n}", "h()"),
        ("fn g[T]() -> U32 { 1 }\nfn h() -> U32 { g::[[U32; C.BASE]]() }", "h()"),
        ("fn h() -> U32 {\n  let f = fn(a: [U32; C.BASE]) -> U32 { a[0] }\n  f.([1, 2, 3])\n}", "h()"),
        ("struct S { a: [U32; C.BASE] }\nfn h(s: S) -> U32 { s.a[0] }", "h(S { a: [1, 2, 3] })"),
        ("enum E { A([U32; C.BASE]) }\nfn h(e: E) -> U32 { match e { E.A(a) => a[0] } }", "h(E.A([1, 2, 3]))"),
    ] {
        for (arg, x, expected) in [
            ("[U32; X]", "1 + 1", None),
            ("[U32; X]", call, Some(("E0311", 6))),
            ("Nope", "1 + 1", Some(("E0302", 12))),
        ] {
            let src = format!(
                "struct W[T] {{ n: U32 }}\nimpl[T] W[T] {{ const BASE: U32 = 3 }}\n\
                 type C = W[{arg}]\nconst X: U32 = {x}\n{read}\nconst Y: U32 = {call}\ntype R = [U32; Y]\n"
            );
            let c = check_file("main.onsa", &src);
            assert!(ended_well(&c), "{src}\n{}", c.stderr);
            assert_eq!(c.code, i32::from(expected.is_some()), "{src}\n{:?}", c.diags);
            let got: Vec<_> = c.diags.iter().map(|d| (d.code.as_str(), d.line, d.col)).collect();
            assert_eq!(got, expected.map(|(code, col)| (code, 3, col)).as_slice(), "{src}\n{:?}", c.diags);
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
