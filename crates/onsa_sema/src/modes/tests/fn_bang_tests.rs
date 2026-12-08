//! W8-21 U4, S-1029: the modes stage reads a second-class function value by
//! its type alone ([`Walker::class_of`]): a `fn!` is
//! [`SecondClass::Capturing`], a plain `fn` (a parameter of the default mode
//! too) is first-class. The E0710 of a `fn!` value has the note of what keeps
//! one ([`KEEP_AS_FN`]), that of an anonymous function that captures none.

use onsa_diag::{Code, FileId};

use super::super::check::{Walker, check_all};
use super::super::second::SecondClass;
use super::{PRELUDE, analyzed, bare, fixes};
use crate::requirement::KEEP_AS_FN;

/// [`Walker::class_of`] of the type of each parameter of `classes`: by the
/// type, a `fn!` alone of the function types.
#[test]
fn the_class_of_a_value_is_of_its_type() {
    let src = format!(
        "{PRELUDE}pub fn classes[T: ?Escape, U](b: fn!(U32) -> U32, f: fn(U32) -> U32, r: rt fn!(U32) -> U32, \
         fs: [fn(U32) -> U32; 2], xs: Span[F32], ys: [Span[F32]; 2], t: T, u: U, o: pair.Out, n: U32) {{}}\n"
    );
    let rows = [
        ("b", Some(SecondClass::Capturing)),
        ("f", None),
        ("r", Some(SecondClass::Capturing)),
        ("fs", None),
        ("xs", Some(SecondClass::View)),
        ("ys", Some(SecondClass::View)),
        ("t", Some(SecondClass::Lifted)),
        ("u", None),
        ("o", Some(SecondClass::Generated)),
        ("n", None),
    ];
    let (pkg, a) = analyzed(&src);
    let id = (0..a.defs.len() as u32).map(crate::DefId).find(|&d| a.def(d).name == "classes").expect("the function");
    let root = crate::body::root_of(&a, id).expect("a body");
    let ast = &crate::module_of_def(&pkg, &a, id).expect("its module").parsed.ast;
    let generics = crate::body::generics_of(&a, id);
    let w = Walker::new(&a, (ast, &src), (&a.names[&id], &a.bodies[&id], root), generics);
    for (name, want) in rows {
        let local = w.info.locals.iter().find(|l| l.name == name).expect("the parameter");
        assert_eq!(w.class_of(local.ty), want, "{name}");
    }
}

/// The positions out of an argument where the modes stage judges a
/// function value (no type is expected there, §5.3, §5.4): `let` (a
/// borrow row), a `match` head, a capture, the body of a `par`, an element
/// of an array and of a tuple with no type expected, `let` of a `move`.
/// The `fn` parameter is first-class at each (S-1029), and the same with
/// `fn!` is E0710 at each.
const PLACES: [&str; 7] = [
    "  let g = f\n  g.(1)",
    "  match f {\n    g => g.(1),\n  }",
    "  apply(fn(x: U32) -> U32 { f.(x) })",
    "  let ys = par i in 0 ..< 2 { f.(i) }\n  ys[0]",
    "  let fs = [f]\n  fs[0].(1)",
    "  let p = (f, 1)\n  p.0.(1)",
    "  let g = move f\n  g.(1)",
];

/// The source of a function a place, its parameter `f` of the type `fn` or `fn!`.
fn functions(bang: &str) -> String {
    let mut src = String::new();
    for (k, body) in PLACES.iter().enumerate() {
        src += &format!("pub fn at{k}(f: fn{bang}(U32) -> U32) -> U32 {{\n{body}\n}}\n");
    }
    src
}

#[test]
fn a_fn_parameter_is_first_class_where_the_modes_stage_judges() {
    assert_eq!(fixes(&functions("")), []);
}

/// The `fn!` parameter at each place: one E0710 a function, at the first
/// line of its body (the value `f`), with the words of a `fn!` value and the
/// note of what keeps one.
#[test]
fn a_bang_parameter_is_e0710_with_the_note_of_what_keeps_one() {
    let body = functions("!");
    let src = format!("{PRELUDE}{body}");
    let (pkg, mut a) = analyzed(&src);
    let before = a.diagnostics.len();
    check_all(&pkg, &mut a);
    let mut lines = Vec::new();
    for d in a.diagnostics[before..].iter().filter(|d| d.span.file == FileId(0)) {
        assert_eq!(d.code, Code::E0710, "{d:?}");
        assert_eq!(&src[d.span.start as usize..d.span.end as usize], "f", "{d:?}");
        assert!(d.message.contains("a function value that may capture (`fn!`)"), "{}", d.message);
        assert_eq!(d.notes.iter().map(|n| &n.message[..]).collect::<Vec<_>>(), [KEEP_AS_FN]);
        lines.push(src[PRELUDE.len()..d.span.start as usize].matches('\n').count() + 1);
    }
    let firsts: Vec<usize> = (0..PLACES.len()).map(|k| first_line(&body, k)).collect();
    assert_eq!(lines, firsts);
}

/// The line (from 1) of the first line of the body of the function `at{k}` in `body`.
fn first_line(body: &str, k: usize) -> usize {
    let head = format!("pub fn at{k}(");
    body.lines().position(|l| l.starts_with(&head)).expect("the function") + 2
}

/// An anonymous function that captures, where the modes stage judges it (a
/// `let`, a capture), is E0710 with its own words and no note (S-1029).
#[test]
fn an_anonymous_function_that_captures_has_no_note() {
    let body = "pub fn let_(k: U32) -> U32 {
  let g = fn(x: U32) -> U32 { x + k }
  g.(1)
}
pub fn par_(k: U32) -> U32 {
  let ys = par i in 0 ..< 2 { fn(x: U32) -> U32 { x + k + i } }
  1
}
";
    let src = format!("{PRELUDE}{body}");
    let (pkg, mut a) = analyzed(&src);
    let before = a.diagnostics.len();
    check_all(&pkg, &mut a);
    let found: Vec<_> = (a.diagnostics[before..].iter())
        .filter(|d| d.span.file == FileId(0))
        .map(|d| (d.code, d.message.contains("an anonymous function that captures"), d.notes.len()))
        .collect();
    assert_eq!(found, [(Code::E0710, true, 0), (Code::E0710, true, 0)]);
}

/// S-809's B1 (§18.1): a mark `move` on an `if` or a block whose tail is a
/// `fn!`, at a consuming position, is the E0710 of the tail (not of the
/// node, whose type is the `fn!` too), and only that. B1 is of the function
/// values: of a `Span` it is the node's (W4-11).
#[test]
fn a_mark_on_a_node_whose_tail_is_a_bang_is_the_e0710_of_the_tail() {
    let body = "pub fn inc(x: U32) -> U32 { x + 1 }
pub fn of_an_if(f: fn!(U32) -> U32, c: Bool) -> U32 {
  let g = move if c {
    f
  } else {
    inc
  }
  g.(1)
}
pub fn of_a_block(f: fn!(U32) -> U32) -> U32 {
  var g = move {
    f
  }
  g.(1)
}
pub fn of_a_span(xs: Span[F32], ys: Span[F32], c: Bool) -> U32 {
  let g = move if c {
    xs
  } else {
    ys
  }
  g.len()
}
";
    assert_eq!(fixes(body), bare(Code::E0710, &[4, 12, 17]));
}
