//! What the types stage records of the anonymous functions for the
//! lowering (W8-09 U0): those a `return` or a `?` of their body leaves
//! (`BodyInfo::exits`, S-192, §9.1), and what each entry of the captures is
//! (`BodyInfo::capturer`, §5.3, §7: the one judgment, D-15).

use onsa_diag::Code;

use crate::Analysis;
use crate::body::Capturer;
use crate::tests::def;

/// The analysis of `src` (after `use std.array`) and the text of each
/// expression `pick` takes from the body of `f`, sorted.
fn texts(
    src: &str,
    pick: impl Fn(&Analysis, &onsa_syntax::ast::Ast) -> Vec<onsa_syntax::ast::ExprId>,
) -> (Analysis, Vec<String>) {
    let src = format!("use std.array\n{src}");
    let p = crate::tests::pkg(&[("main", &src)]);
    let a = crate::tests::analyze(&p);
    let ast = &crate::module_of_def(&p, &a, def(&a, "f")).expect("its module").parsed.ast;
    let mut got: Vec<String> = (pick(&a, ast).into_iter())
        .map(|e| ast.expr(e).span)
        .map(|s| src[s.start as usize..s.end as usize].to_string())
        .collect();
    got.sort();
    (a, got)
}

/// The anonymous functions of the body of `f` in `exits`, and its diagnostics.
fn exits(src: &str) -> (Vec<Code>, Vec<String>) {
    let (a, got) = texts(src, |a, _| a.bodies[&def(a, "f")].exits.iter().copied().collect());
    (a.diagnostics.iter().map(|d| d.code).collect(), got)
}

/// S-192, §9.1: a `return` or a `?` leaves the innermost function, so it
/// marks the anonymous function whose body it is in, wherever that is (an
/// argument of `from_fn`, a `let`, the body of a `par`); not one around it,
/// nor one with no exit. In the body of a `par` it is E0200 (§7) and marks
/// none.
#[test]
fn a_return_or_a_try_marks_the_anonymous_function_it_leaves() {
    let ret = "fn(i: U32) -> U32 { if i == 0 { return 7 }\n i }";
    let try_ = "fn(i: U32) -> Option[U32] { let v = Some(i)?\n Some(v + 1) }";
    let rows: [(String, &[&str]); 8] = [
        (format!("pub fn f() -> [U32; 2] {{\n  array.from_fn({ret})\n}}\n"), &[ret]),
        (format!("pub fn f() -> [Option[U32]; 2] {{\n  array.from_fn({try_})\n}}\n"), &[try_]),
        (format!("pub fn f() -> U32 {{\n  let h = {ret}\n  h.(1)\n}}\n"), &[ret]),
        (format!("pub fn f() -> Option[U32] {{\n  let h = {try_}\n  h.(1)\n}}\n"), &[try_]),
        // The inner one alone.
        (
            format!("pub fn f() -> [U32; 2] {{\n  array.from_fn(fn(j: U32) -> U32 {{ let h = {ret}\n h.(j) }})\n}}\n"),
            &[ret],
        ),
        // In the body of a `par`: the anonymous function's.
        (format!("pub fn f() -> [U32; 2] {{\n  par k in 0 ..< 2 {{ let h = {ret}\n h.(k) }}\n}}\n"), &[ret]),
        // None: no exit, or the function's own.
        ("pub fn f() -> [U32; 2] {\n  array.from_fn(fn(i: U32) -> U32 { i + 1 })\n}\n".into(), &[]),
        (
            "pub fn f(o: Option[U32]) -> Option[U32] {\n  let h = fn(i: U32) -> U32 { i }\n  let v = o?\n  if v == 0 { return None }\n  Some(h.(v))\n}\n"
                .into(),
            &[],
        ),
    ];
    for (src, want) in rows {
        assert_eq!(exits(&src), (vec![], want.iter().map(|s| s.to_string()).collect()), "{src}");
    }
    // A `return` or a `?` that would leave the body of a `par` in one.
    for exit in ["return [1, 2]", "let _ = Some(k)?"] {
        let src = format!(
            "pub fn f() -> Option[[U32; 2]] {{\n  let h = fn() -> [U32; 2] {{ par k in 0 ..< 2 {{ {exit}\n k }} }}\n  Some(h.())\n}}\n"
        );
        assert_eq!(exits(&src), (vec![Code::E0200], vec![]), "{src}");
    }
}

/// §5.3, §7, D-15: each entry of the captures is an anonymous function or
/// a `par` outside a flow body (with its body), nested or not; no other
/// expression is one, nor a `par` of a flow body.
#[test]
fn the_capturer_of_each_entry_of_the_captures() {
    let src = "pub fn ap(g: fn!(U32) -> U32, n: U32) -> U32 { g.(n) }
pub fn f(q: U32) -> [U32; 2] {
  par i in 0 ..< 2 { ap(fn(x: U32) -> U32 { (par j in 0 ..< 1 { x + j + q })[0] }, i) }
}
";
    let kind = |want: Option<bool>| {
        move |a: &Analysis, ast: &onsa_syntax::ast::Ast| {
            let info = &a.bodies[&def(a, "f")];
            let all = info.expr_types.keys().copied();
            let of = |e| match info.capturer(ast, e) {
                Some(Capturer::Closure) => Some(false),
                Some(Capturer::Par { body }) => {
                    let ExprKind::Par { body: b, .. } = ast.expr(e).kind else { panic!("no par") };
                    assert_eq!(body, b);
                    Some(true)
                }
                None => None,
            };
            all.filter(|&e| of(e) == want).filter(|e| want.is_some() || info.captures.contains_key(e)).collect()
        }
    };
    use onsa_syntax::ast::ExprKind;
    let pars = texts(src, kind(Some(true))).1;
    assert_eq!(pars.iter().map(|s| &s[..9]).collect::<Vec<_>>(), ["(par j in", "par i in "]);
    assert_eq!(texts(src, kind(Some(false))).1, ["fn(x: U32) -> U32 { (par j in 0 ..< 1 { x + j + q })[0] }"]);
    // Every entry is one.
    assert_eq!(texts(src, kind(None)).1, Vec::<String>::new());
    let (a, _) = texts(src, |_, _| vec![]);
    assert!(a.diagnostics.is_empty(), "{:?}", a.diagnostics);
    // A `par` of a flow body has no entry.
    let flow = "pub flow f(x: F32 at sample) -> [F32; 2] at sample {\n  par i in 0 ..< 2 { x }\n}\n";
    let (a, got) = texts(flow, |a, ast| {
        let info = &a.plan(crate::FlowId::decl(def(a, "f"))).unwrap().body;
        assert!(info.expr_types.keys().any(|&e| matches!(ast.expr(e).kind, ExprKind::Par { .. })));
        info.expr_types.keys().copied().filter(|&e| info.capturer(ast, e).is_some()).collect()
    });
    assert!(a.diagnostics.is_empty() && got.is_empty(), "{got:?} {:?}", a.diagnostics);
}
