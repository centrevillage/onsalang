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

/// The first and the type of each `par` of a body.
type Copies = &'static [(u32, &'static str)];

#[test]
fn a_par_is_the_array_of_its_copies_with_its_first_recorded() {
    let rows: [(&str, &str, Copies); 6] = [
        ("par i in 0 ..< 4 { i }", "[U32; 4]", &[(0, "[U32; 4]")]),
        ("par i in 2 ..= 4 { i }", "[U32; 3]", &[(2, "[U32; 3]")]),
        ("par i in 3 ..< 5 { i * 2 }", "[U32; 2]", &[(3, "[U32; 2]")]),
        ("par i in 1 ..< K { i }", "[U32; 3]", &[(1, "[U32; 3]")]),
        ("par i in (K) ..= (K) { 7 }", "[I32; 1]", &[(4, "[I32; 1]")]),
        ("par i in 0 ..< 2 { par j in 1 ..< 4 { i + j } }", "[[U32; 3]; 2]", &[(0, "[[U32; 3]; 2]"), (1, "[U32; 3]")]),
    ];
    for (par, ty, want) in rows {
        let src = format!("const K: U32 = 4\npub fn f() -> {ty} {{\n  let xs = {par}\n  xs\n}}\n");
        let a = clean(&src);
        let body = &a.bodies[&def(&a, "f")];
        let mut got: Vec<(u32, String)> =
            body.pars.iter().map(|(e, &from)| (from, a.display_type(body.expr_types[e]))).collect();
        got.sort_by_key(|g| std::cmp::Reverse(g.1.len()));
        let want: Vec<(u32, String)> = want.iter().map(|&(f, t)| (f, t.to_string())).collect();
        assert_eq!(got, want, "{par}");
    }
}

#[test]
fn the_expected_element_type_goes_to_the_body() {
    clean("pub fn f() -> [U8; 2] {\n  let xs: [U8; 2] = par i in 0 ..< 2 { 255 }\n  xs\n}\n");
    let src = "pub fn f() -> [U8; 2] {\n  let xs: [U8; 2] = par i in 0 ..< 2 { 256 }\n  xs\n}\n";
    assert_eq!(one(src), (Code::E0408, "256".into()));
    // The parameter of an anonymous function takes its type from it (one
    // that captures is the E0710 of its place after, as in `array.from_fn`).
    clean(
        "pub fn f() -> U32 {\n  let fs: [fn(U32) -> U32; 2] = par i in 0 ..< 2 { fn(x) { x + 1 } }\n  fs[0].(1)\n}\n",
    );
    let src = "pub fn f(k: U32) -> U32 {\n  let fs: [fn(U32) -> U32; 2] = par i in 0 ..< 2 { fn(x) { x + k } }\n  fs[0].(1)\n}\n";
    assert_eq!(one(src), (Code::E0710, "fn(x) { x + k }".into()));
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

/// S-1299: an end that is a const parameter is E0200 at it (this version, §7).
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
/// bound are no error of the types; a `t` of no bound read from outside is
/// the E0200 of a Shared value (S-1301), as an anonymous function's capture.
#[test]
fn the_element_of_a_par_need_not_be_copy() {
    clean(
        "pub flow lp(x: F32 at sample) -> F32 at sample {\n  x\n}\n\
         pub fn states() -> [lp.State; 2] {\n  par i in 0 ..< 2 { lp.init(48000.0) }\n}\n",
    );
    let src = "pub fn g[T](t: T) -> [T; 2] {\n  par i in 0 ..< 2 { t }\n}\n";
    assert_eq!(one(src), (Code::E0200, "t".into()));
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

/// The callees of the tests of the body (W8-12 U2).
const CALLEES: &str = "pub struct C { n: U32 }
impl C {
  pub fn inc(inout self) {}
}
pub fn bump(inout z: U32) {}
pub fn apply(g: fn!(U32) -> U32) -> U32 { g.(1) }
pub fn mk_s(n: U32) -> Str uses {Alloc} { \"{n}\" }
pub fn ts(move s: Str) uses {Alloc} {}
pub fn plain(n: U32) -> U32 { n }
";

/// The one diagnostic of `body` after [`CALLEES`]: its code, the text at
/// its main place, its message, its notes and its number of candidates.
fn one_of(body: &str) -> (Code, String, String, Vec<String>, usize) {
    let src = format!("{CALLEES}{body}");
    let a = check(&src);
    assert_eq!(a.diagnostics.len(), 1, "{body}\n{:?}", diags(&a, &src));
    let d = &a.diagnostics[0];
    let at = src[d.span.start as usize..d.span.end as usize].to_string();
    (d.code, at, d.message.clone(), d.notes.iter().map(|n| n.message.clone()).collect(), d.fixes.len())
}

/// §7, S-1177 (4), S-1301: the body of a `par` reads what is outside as an
/// anonymous function captures it (the modes stage), in the words of a
/// `par`: a write of it (an assignment, `!`, `inout`) is E0701 at the
/// write, an `inout` parameter and an Affine value E0712 at the `par`, a
/// second-class value E0710 and a Shared one E0200 at the read; a function
/// that captures, its element, E0710 of rule 4 where a `fn` is expected
/// (the types stage, S-1029). The words are of
/// the innermost frame that holds the value outside (an anonymous function
/// in the body has its own). What the body declares it writes.
#[test]
fn the_body_of_a_par_reads_what_is_outside_as_a_capture() {
    let par_write = "is outside the body of `par`, read-only in it (§7)";
    let rows: [(&str, Code, &str, &str); 11] = [
        (
            "pub fn f() -> U32 {\n  var a = 1\n  let ys = par i in 0 ..< 2 { a = i\n i }\n  ys[0] + a\n}\n",
            Code::E0701,
            "a",
            par_write,
        ),
        (
            "pub fn f() -> U32 {\n  var c = C { n: 0 }\n  let ys = par i in 0 ..< 2 { c.inc!()\n i }\n  ys[0] + c.n\n}\n",
            Code::E0701,
            "c",
            par_write,
        ),
        (
            "pub fn f() -> U32 {\n  var x = 0\n  let ys = par i in 0 ..< 2 { bump(inout x)\n i }\n  ys[0] + x\n}\n",
            Code::E0701,
            "x",
            par_write,
        ),
        (
            "pub fn f() -> U32 {\n  var x = 0\n  apply(fn(y: U32) -> U32 {\n    let ys = par i in 0 ..< 2 { x = i\n i }\n    ys[0] + y + x\n  }) + x\n}\n",
            Code::E0701,
            "x",
            par_write,
        ),
        (
            "pub fn f() -> [U32; 2] {\n  var x = 0\n  let ys = par i in 0 ..< 2 { apply(fn(y: U32) -> U32 { x = y\n y + x }) }\n  [ys[0] + x, 0]\n}\n",
            Code::E0701,
            "x",
            "is captured by a closure, read-only (§5.3)",
        ),
        (
            "pub fn f(inout k: U32) -> [U32; 2] {\n  par i in 0 ..< 2 { k + i }\n}\n",
            Code::E0712,
            "par",
            "`k` is an `inout` parameter (§7)",
        ),
        (
            "pub fn f(b: Buf[F32]) -> [U32; 2] {\n  par i in 0 ..< 2 { b.len() + i }\n}\n",
            Code::E0712,
            "par",
            "`b` is Affine",
        ),
        (
            "pub fn f(xs: Span[F32]) -> [F32; 2] {\n  par i in 0 ..< 2 { xs[i] }\n}\n",
            Code::E0710,
            "xs[i]",
            "cannot be read in the body of `par`",
        ),
        (
            "pub fn f(g: fn!(U32) -> U32) -> [U32; 2] {\n  par i in 0 ..< 2 { g.(i) }\n}\n",
            Code::E0710,
            "g",
            "cannot be read in the body of `par`",
        ),
        (
            "pub fn f(s: Str) -> [U32; 2] {\n  par i in 0 ..< 2 { s.len() + i }\n}\n",
            Code::E0200,
            "s",
            "a Shared value from outside in the body of a `par`",
        ),
        (
            "pub fn f(q: U32) -> [fn(U32) -> U32; 2] {\n  par i in 0 ..< 2 { fn(x: U32) -> U32 { x + q } }\n}\n",
            Code::E0710,
            "fn(x: U32) -> U32 { x + q }",
            "may capture",
        ),
    ];
    for (body, code, at, says) in rows {
        let (c, a, message, notes, fixes) = one_of(body);
        assert_eq!((c, a.as_str(), fixes), (code, at, 0), "{body}");
        assert!(message.contains(says), "{body}\n{message}");
        if code == Code::E0712 {
            assert!(message.starts_with("the body of `par` reads outer values"), "{message}");
            assert_eq!(notes, ["outer value declared here"]);
        }
    }
    let src = format!(
        "{CALLEES}pub fn f(a: U32) -> [U32; 2] {{\n  par i in 0 ..< 2 {{\n    var c = C {{ n: a + i }}\n    c.inc!()\n    bump(inout c.n)\n    c.n = c.n + 1\n    c.n\n  }}\n}}\n"
    );
    clean(&src);
}

/// §5.2, S-1030: what the body of a `par` reads is read where the `par` is
/// in the walk around it, so a Dup value released before it is used after:
/// its release copies, by the `par` (after its E0200, S-1301).
#[test]
fn a_value_released_before_a_par_that_reads_it_copies() {
    use crate::body::CopiedWhy;
    let src = format!(
        "{CALLEES}pub fn f() -> U32 uses {{Alloc}} {{\n  let s = mk_s(1)\n  ts(s)\n  let ys = par i in 0 ..< 2 {{ s.len() + i }}\n  ys[0]\n}}\n"
    );
    let p = crate::tests::pkg(&[("main", &src)]);
    let a = crate::tests::analyze(&p);
    assert_eq!(diags(&a, &src).iter().map(|d| (d.0, d.1.as_str())).collect::<Vec<_>>(), [(Code::E0200, "s")]);
    let id = def(&a, "f");
    let info = &a.bodies[&id];
    let at = |s: onsa_diag::Span| &src[s.start as usize..s.end as usize];
    let ast = &crate::module_of_def(&p, &a, id).expect("its module").parsed.ast;
    let got: Vec<_> = (info.copied.iter())
        .map(|c| match c.why {
            CopiedWhy::After(by, _) => (at(ast.expr(c.at).span), at(by)),
            _ => panic!("{:?}", c.why),
        })
        .collect();
    assert_eq!(got, [("s", "par")]);
}

/// §8.1, §7: the body of a `par` is a scope of the effects with an empty
/// row, whatever the row of the function (`uses {Alloc}`, a `test`'s, an
/// `rt` one's): its use of `Alloc` is E0601 at the use, of the body of
/// `par`, with no candidate and a note at the `par`. A use before it, and
/// the drop of the value it makes, are the function's.
#[test]
fn the_body_of_a_par_is_a_scope_with_an_empty_row() {
    let row = "which is not in the effect row of the body of `par` (§8.1)";
    let note = "the body of `par` is checked with an empty effect row (§7)";
    let rows = [
        ("pub fn f() -> [U32; 2] {\n  par i in 0 ..< 2 { \"{i}\".len() }\n}\n", "\"{i}\""),
        ("pub fn f() -> [U32; 2] uses {Alloc} {\n  par i in 0 ..< 2 { \"{i}\".len() }\n}\n", "\"{i}\""),
        ("pub fn f() -> [U32; 2] uses {Alloc} {\n  par i in 0 ..< 2 { mk_s(1).len() + i }\n}\n", "mk_s(1)"),
        ("pub rt fn f() -> [U32; 2] {\n  par i in 0 ..< 2 { \"{i}\".len() }\n}\n", "\"{i}\""),
        ("test \"t\" {\n  let ys: [U32; 2] = par i in 0 ..< 2 { \"{i}\".len() }\n  assert ys[0] == 1\n}\n", "\"{i}\""),
    ];
    for (body, at) in rows {
        let (code, a, message, notes, fixes) = one_of(body);
        assert_eq!((code, a.as_str(), fixes), (Code::E0601, at, 0), "{body}");
        assert!(message.contains(row), "{message}");
        assert_eq!(notes.first().map(String::as_str), Some(note), "{body}");
    }
    clean(&format!(
        "{CALLEES}pub fn f() -> [U32; 2] uses {{Alloc}} {{\n  let n = mk_s(1).len()\n  par i in 0 ..< 2 {{ n + i }}\n}}\n"
    ));
    // The value a `par` makes, dropped where it is (a value made, R-32), is of the scope around it.
    let (code, at, message, ..) =
        one_of("pub fn made[T: Default]() -> T {\n  (par i in 0 ..< 2 { T.default() })[1]\n}\n");
    assert_eq!((code, at.as_str()), (Code::E0601, "par i in 0 ..< 2 { T.default() }"));
    assert!(message.contains("dropped after it is used") && message.contains("row of `made`"), "{message}");
}

/// §10 rules 4 and 5, §8.1: the body of a `par` in an `rt` function is
/// `rt` (a call of a function that is not is E0901), and a call in it is
/// the function's own: an edge of the rt recursion (E0903), unless an
/// anonymous function around it holds it.
#[test]
fn the_body_of_a_par_in_an_rt_function_is_its_own() {
    let (code, at, ..) = one_of("pub rt fn f() -> [U32; 2] {\n  par i in 0 ..< 2 { plain(i) }\n}\n");
    assert_eq!((code, at.as_str()), (Code::E0901, "plain(i)"));
    let src = "pub rt fn ap(g: rt fn(U32) -> U32, n: U32) -> U32 { g.(n) }
pub rt fn h(n: U32) -> U32 {
  let ys = par i in 0 ..< 2 { h(i) }
  let zs = par i in 0 ..< 1 { ap(fn(y: U32) -> U32 { let ws = par j in 0 ..< 1 { h(y + j) }
 ws[0] }, i) }
  ys[0] + zs[0]
}
";
    let p = crate::tests::pkg(&[("main", src)]);
    let a = crate::tests::analyze(&p);
    let id = def(&a, "h");
    let ast = &crate::module_of_def(&p, &a, id).expect("its module").parsed.ast;
    let got: Vec<_> = (crate::uses::rt_edges(&a, ast, &a.bodies[&id]).into_iter())
        .map(|(at, c)| (&src[at.start as usize..at.end as usize], a.def(c).name.as_str()))
        .collect();
    assert_eq!(got[0], ("h(i)", "h"));
    assert!(got[1].0.starts_with("ap(fn(y") && got.len() == 2, "{got:?}");
    assert!(a.diagnostics.iter().any(|d| d.code == Code::E0903), "{:?}", diags(&a, src));
}

/// R-567: the words of two diagnostics of a `par` (§18.1: not a promise).
/// An assignment to its index is E0701 with no `var` to declare it with
/// (§7), and the E0601 of `Alloc` in its body has the note of the empty row
/// and then the one of what is `rt` (§10 rule 1): the function, or the
/// anonymous function it is in, as outside a `par`; none where what it is
/// in is not `rt`.
#[test]
fn the_words_of_an_index_written_and_of_alloc_in_an_rt_par() {
    let (code, at, message, notes, fixes) =
        one_of("pub fn f() -> [U32; 3] {\n  par i in 0 ..< 3 {\n    i = 2\n    i\n  }\n}\n");
    assert_eq!((code, at.as_str(), fixes), (Code::E0701, "i", 0));
    assert!(message.ends_with("`i` is the index of `par`, read-only (§5.2)"), "{message}");
    assert_eq!(notes, ["declared here"]);
    let par = "the body of `par` is checked with an empty effect row (§7)";
    let rt = |who: &str| format!("{who}, which cannot have `Alloc` in its effect row (§10 rule 1)");
    let (w, anon) = (rt("`w` is `rt`"), rt("the anonymous function is `rt` by the type expected"));
    let s = "\"{i}\".len()";
    let rows: [(String, Vec<&str>); 5] = [
        (format!("pub rt fn w() -> U32 {{\n  let i = 1\n  {s}\n}}\n"), vec![&w]),
        (format!("pub rt fn w() -> [U32; 2] {{\n  par i in 0 ..< 2 {{ {s} }}\n}}\n"), vec![par, &w]),
        (
            format!("pub rt fn w() -> [[U32; 1]; 2] {{\n  par j in 0 ..< 2 {{ par i in 0 ..< 1 {{ {s} }} }}\n}}\n"),
            vec![par, &w],
        ),
        (
            format!(
                "pub fn w() -> U32 {{\n  let h: rt fn() -> [U32; 2] = fn() {{ par i in 0 ..< 2 {{ {s} }} }}\n  h.()[0]\n}}\n"
            ),
            vec![par, &anon],
        ),
        (
            format!(
                "pub fn w() -> [U32; 2] {{\n  let h = fn() -> [U32; 2] {{ par i in 0 ..< 2 {{ {s} }} }}\n  h.()\n}}\n"
            ),
            vec![par],
        ),
    ];
    for (body, want) in rows {
        let (code, at, _, notes, _) = one_of(&body);
        assert_eq!((code, at.as_str()), (Code::E0601, "\"{i}\""), "{body}");
        assert_eq!(notes, want, "{body}");
    }
}
