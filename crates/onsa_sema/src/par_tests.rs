//! The types stage of `par` outside a flow body (§7, S-1177; W8-12 U1):
//! its type and the table the lowering reads, its range (E0808, E0417), what
//! leaves its body and its place in an initializer (E0200), and its element
//! of any type (S-1300).

use onsa_diag::Code;

use crate::Analysis;
use crate::tests::def;

/// The analysis of `src`, which has no syntax error.
fn check(src: &str) -> Analysis {
    let parsed = onsa_syntax::parse(onsa_diag::FileId(0), src);
    assert!(parsed.diagnostics.is_empty(), "{src}\n{:?}", parsed.diagnostics);
    crate::tests::check(src)
}

/// The code, the text at the main place and the message of each diagnostic.
fn diags(a: &Analysis, src: &str) -> Vec<(Code, String, String)> {
    let at = |d: &onsa_diag::Diagnostic| src[d.span.start as usize..d.span.end as usize].to_string();
    a.diagnostics.iter().map(|d| (d.code, at(d), d.message.clone())).collect()
}

/// The one diagnostic of `src`: its code and the text at its main place.
fn one(src: &str) -> (Code, String) {
    let a = check(src);
    let ds = diags(&a, src);
    assert_eq!(ds.len(), 1, "{src}\n{ds:?}");
    (ds[0].0, ds[0].1.clone())
}

fn clean(src: &str) -> Analysis {
    let a = check(src);
    assert!(a.diagnostics.is_empty(), "{src}\n{:?}", diags(&a, src));
    a
}

/// The first, the count and the type of each `par` of a body.
type Copies = &'static [(u32, u32, &'static str)];

#[test]
fn a_par_is_the_array_of_its_copies_with_its_first_and_count_recorded() {
    let rows: [(&str, &str, Copies); 6] = [
        ("par i in 0 ..< 4 { i }", "[U32; 4]", &[(0, 4, "[U32; 4]")]),
        ("par i in 2 ..= 4 { i }", "[U32; 3]", &[(2, 3, "[U32; 3]")]),
        ("par i in 3 ..< 5 { i * 2 }", "[U32; 2]", &[(3, 2, "[U32; 2]")]),
        ("par i in 1 ..< K { i }", "[U32; 3]", &[(1, 3, "[U32; 3]")]),
        ("par i in (K) ..= (K) { 7 }", "[I32; 1]", &[(4, 1, "[I32; 1]")]),
        (
            "par i in 0 ..< 2 { par j in 1 ..< 4 { i + j } }",
            "[[U32; 3]; 2]",
            &[(0, 2, "[[U32; 3]; 2]"), (1, 3, "[U32; 3]")],
        ),
    ];
    for (par, ty, want) in rows {
        let src = format!("const K: U32 = 4\npub fn f() -> {ty} {{\n  let xs = {par}\n  xs\n}}\n");
        let a = clean(&src);
        let body = &a.bodies[&def(&a, "f")];
        let mut got: Vec<(u32, u32, String)> =
            body.pars.iter().map(|(e, &(from, n))| (from, n, a.display_type(body.expr_types[e]))).collect();
        got.sort_by_key(|g| std::cmp::Reverse(g.2.len()));
        let want: Vec<(u32, u32, String)> = want.iter().map(|&(f, n, t)| (f, n, t.to_string())).collect();
        assert_eq!(got, want, "{par}");
    }
}

#[test]
fn the_expected_element_type_goes_to_the_body() {
    clean("pub fn f() -> [U8; 2] {\n  let xs: [U8; 2] = par i in 0 ..< 2 { 255 }\n  xs\n}\n");
    let src = "pub fn f() -> [U8; 2] {\n  let xs: [U8; 2] = par i in 0 ..< 2 { 256 }\n  xs\n}\n";
    assert_eq!(one(src), (Code::E0408, "256".into()));
    // The parameter of an anonymous function takes its type from it.
    clean(
        "pub fn f(k: U32) -> U32 {\n  let fs: [fn(U32) -> U32; 2] = par i in 0 ..< 2 { fn(x) { x + k } }\n  fs[0].(1)\n}\n",
    );
}

#[test]
fn the_range_of_a_par_is_a_nonempty_constant_range_that_u32_counts() {
    let rows = [
        ("par i in 3 ..< 3 { i }", Code::E0808, "par i in 3 ..< 3 { i }"),
        ("par i in 4 ..= 3 { i }", Code::E0808, "par i in 4 ..= 3 { i }"),
        ("par i in 0 ..= 4294967295 { i }", Code::E0808, "par i in 0 ..= 4294967295 { i }"),
        ("par i in 0 ..< n { i }", Code::E0417, "n"),
        ("par i in 0 ..< 2 { par j in 0 ..< i { j } }", Code::E0417, "i"),
    ];
    for (par, code, at) in rows {
        let src = format!("pub fn f(n: U32) -> U32 {{\n  let _ = {par}\n  n\n}}\n");
        assert_eq!(one(&src), (code, at.to_string()), "{par}");
    }
    // The largest count `U32` holds.
    clean("pub fn f() -> U32 {\n  let _ = par i in 1 ..= 4294967295 { 1 }\n  0\n}\n");
}

/// S-1299 (provisional): an end that is a const parameter is E0200 at it.
#[test]
fn an_end_of_a_par_that_is_a_const_parameter_is_e0200() {
    let src = "pub fn g[const N: U32]() -> [U32; N] {\n  par i in 0 ..< N { i }\n}\n";
    let a = check(src);
    let ds = diags(&a, src);
    assert_eq!(ds.len(), 1, "{ds:?}");
    assert_eq!((ds[0].0, ds[0].1.as_str()), (Code::E0200, "N"));
    assert!(ds[0].2.contains("a bound of a `par` that is a const parameter"), "{}", ds[0].2);
}

/// §7: nothing leaves the body of a `par` (E0200 at the exit); what a
/// loop or an anonymous function of the body closes is no exit.
#[test]
fn an_exit_out_of_the_body_of_a_par_is_e0200_and_a_closed_one_is_not() {
    let pre = "fn half(n: U32) -> Option[U32] {\n  if n < 9 { Some(n) } else { None }\n}\n";
    let rows = [
        ("if i == a { return None } else { i }", "return None"),
        ("half(i)?", "half(i)?"),
        ("(par j in 0 ..< 2 { if j == a { return None } else { j } })[0]", "return None"),
    ];
    for (body, at) in rows {
        let src = format!(
            "{pre}pub fn f(a: U32) -> Option[U32] {{\n  let xs = par i in 0 ..< 3 {{ {body} }}\n  Some(xs[0])\n}}\n"
        );
        let a = check(&src);
        let ds = diags(&a, &src);
        assert_eq!(ds.len(), 1, "{body}: {ds:?}");
        assert_eq!((ds[0].0, ds[0].1.as_str()), (Code::E0200, at), "{body}");
        assert!(ds[0].2.contains("that leaves the body of a `par`"), "{}", ds[0].2);
    }
    for word in ["break", "continue"] {
        let src = format!(
            "pub fn f(a: U32) -> U32 {{\n  for k in 0 ..< 2 {{\n    let xs = par i in 0 ..< 3 {{ if i == a {{ {word} }} else {{ i + k }} }}\n    let _ = xs\n  }}\n  a\n}}\n"
        );
        assert_eq!(one(&src), (Code::E0200, word.to_string()), "{word}");
    }
    // A `break` with no loop at all is the E0002 still.
    let src = "pub fn f() -> U32 {\n  break\n  0\n}\n";
    assert_eq!(one(src).0, Code::E0002);
    // Closed in the body: a loop's `break` and `continue`, an anonymous
    // function's `return`; and the exits of the function out of the `par`.
    clean(&format!(
        "{pre}pub fn f(a: U32) -> Option[U32] {{\n  let xs = par i in 0 ..< 3 {{\n    var s: U32 = 0\n    for k in 0 ..< 9 {{\n      if k == 1 {{\n        continue\n      }}\n      if k > i {{\n        break\n      }}\n      s = s + k\n    }}\n    let g = fn(x: U32) -> U32 {{\n      if x > 1 {{\n        return 0\n      }}\n      x\n    }}\n    s + g.(i)\n  }}\n  let h = half(xs[0])?\n  if h > 3 {{\n    return None\n  }}\n  Some(h)\n}}\n"
    ));
}

/// §6.6, §4.4: a `par` in an initializer, at any depth, is E0200 at its
/// `par` until the evaluator has it (W9-03); a `const` that calls a
/// function that has one is not.
#[test]
fn a_par_in_an_initializer_is_e0200() {
    let rows = [
        "const C: [U32; 2] = par i in 0 ..< 2 { i }",
        "const C: U32 = { let xs = par i in 0 ..< 2 { i }\n  xs[1] }",
        "use std.array\nconst C: [U32; 2] = array.from_fn(fn(i: U32) -> U32 { (par j in 0 ..< 2 { j + i })[0] })",
        "struct P {\n  xs: [U32; 2] = par i in 0 ..< 2 { i },\n}",
    ];
    for item in rows {
        let src = format!("{item}\n");
        let a = check(&src);
        let ds = diags(&a, &src);
        assert_eq!(ds.len(), 1, "{item}: {ds:?}");
        assert_eq!((ds[0].0, ds[0].1.as_str()), (Code::E0200, "par"), "{item}");
        assert!(ds[0].2.contains("in the initializer of a `const` or the default of a field"), "{}", ds[0].2);
    }
    clean("fn sq() -> [U32; 2] {\n  par i in 0 ..< 2 { i * i }\n}\nconst C: [U32; 2] = sq()\n");
}

/// S-1300: the element of a `par` is of any type, as of `array.from_fn`:
/// one that is not Copy (the state of a flow) and a type parameter with no
/// bound are no error of the checks.
#[test]
fn the_element_of_a_par_need_not_be_copy() {
    clean(
        "pub flow lp(x: F32 at sample) -> F32 at sample {\n  x\n}\n\
         pub fn states() -> [lp.State; 2] {\n  par i in 0 ..< 2 { lp.init(48000.0) }\n}\n\
         pub fn g[T](t: T) -> [T; 2] {\n  par i in 0 ..< 2 { t }\n}\n",
    );
}

/// §4.4: the type a `par` makes is within the limits (E0422 at the `par`
/// that passes the depth 256), as every expression's.
#[test]
fn a_par_past_the_depth_of_a_type_is_e0422() {
    let run = || {
        let mut src = String::from("pub fn f() -> U32 {\n  let a0: U32 = 0\n");
        for k in 1..=257 {
            src.push_str(&format!("  let a{k} = par i in 0 ..< 1 {{ a{} }}\n", k - 1));
        }
        src.push_str("  let _ = a257\n  0\n}\n");
        let a = check(&src);
        let ds = diags(&a, &src);
        assert_eq!(ds.len(), 1, "{ds:?}");
        assert_eq!((ds[0].0, ds[0].1.as_str()), (Code::E0422, "par i in 0 ..< 1 { a256 }"));
    };
    onsa_diag::stack::spawn("t", run).unwrap().join().unwrap();
}
