//! The clocks the walk gives (§11.3): the loops of the `let`s (S-567 P3),
//! a `^y` that is no loop, and the places whose clock is not their
//! operand's. The expectations are of §11.3 and of the table of the rules.

use onsa_diag::FileId;
use onsa_syntax::ast::Ast;

use super::{WALKED, Walked};
use crate::clock::{Clock, Ratio};
use crate::tests::check;
use crate::{Analysis, DefId};

const S: Clock = Clock::SAMPLE;

/// The walk of the flow `flow` of `src`, with the tree to find its
/// expressions by their text, and whether the flow had no diagnostic.
struct Found {
    src: String,
    ast: Ast,
    a: Analysis,
    flow: DefId,
    walked: Walked,
    complete: bool,
}

fn walk_of(src: &str, flow: &str) -> Found {
    WALKED.with(|w| w.borrow_mut().clear());
    let a = check(src);
    let id = crate::tests::own_def(&a, flow);
    let (_, walked, complete) =
        WALKED.with(|w| w.borrow_mut().drain(..).find(|(d, ..)| *d == id)).expect("the walk of the flow");
    let ast = onsa_syntax::parse(FileId(0), src).ast;
    Found { src: src.into(), ast, a, flow: id, walked, complete }
}

impl Found {
    /// The clock of the first expression written `text`.
    fn expr(&self, text: &str) -> Clock {
        let span = |e: &onsa_syntax::ast::Expr| &self.src[e.span.start as usize..e.span.end as usize];
        let e = self.ast.exprs.iter().position(|e| span(e) == text).unwrap_or_else(|| panic!("no `{text}`"));
        self.walked.info.exprs[&onsa_syntax::ast::ExprId(e as u32)]
    }

    /// The clock of the `let` `name`, the same in the two stages.
    fn let_(&self, name: &str) -> Clock {
        let lets = self.a.plan(crate::FlowId::decl(self.flow)).unwrap().all_lets();
        let k = lets.iter().position(|l| l.name.as_deref() == Some(name)).unwrap_or_else(|| panic!("no let {name}"));
        assert_eq!(self.walked.lets[k], self.walked.checked[k], "the two stages of {name}");
        self.walked.lets[k]
    }

    /// The code of the first diagnostic of the walk.
    fn code(&self) -> Option<onsa_diag::Code> {
        self.walked.diag.as_ref().map(|d| d.code)
    }

    fn local(&self, name: &str) -> Clock {
        let locals = &self.a.plan(crate::FlowId::decl(self.flow)).unwrap().body.locals;
        let l = locals.iter().position(|l| l.name == name).unwrap_or_else(|| panic!("no local {name}"));
        self.walked.info.locals[&crate::body::LocalId(l as u32)]
    }
}

#[test]
fn a_loop_with_no_tick_from_outside_is_the_sample_of_the_body() {
    let f = walk_of(
        "pub flow f(x: F32 at sample, p: F32 at param) -> F32 at sample {\n  let c = prev~(^c) + 1.0\n  let d = prev~(^d) + p\n  c + d + x\n}\n",
        "f",
    );
    assert!(f.complete);
    assert_eq!((f.let_("c"), f.let_("d")), (S, S));
    assert_eq!((f.expr("^c"), f.expr("prev~(^c)"), f.expr("1.0")), (S, S, Clock::Const));
    assert_eq!((f.expr("p"), f.expr("prev~(^d) + p")), (Clock::Param, S));
}

#[test]
fn the_default_loop_note_requires_no_event_read_in_the_loop() {
    for (body, note) in [
        ("prev~(^n) + 1", true),
        ("prev~(^n) + x", true),
        ("prev~(^n) + a + x", false),
        ("prev~(^n) + m", false),
        ("prev~(^n) + (a at sample)", false),
        ("prev~(^b) + 1\n  let b = n + (a at sample)", false),
        ("prev~(^n) + x\n  let b = a at sample", true),
    ] {
        let src = format!(
            "pub flow f(a: U32 at event, x: U32 at sample) -> U32 at sample {{\n  let m = a + x\n  let n default 0 = {body}\n  n\n}}\n"
        );
        let d = walk_of(&src, "f").walked.diag.unwrap();
        assert_eq!(d.code, onsa_diag::Code::E0810, "{src}");
        assert_eq!(d.notes.iter().any(|n| n.message.contains("reads no event value")), note, "{src}");
    }
}

#[test]
fn two_lets_that_read_each_other_have_one_clock() {
    let f = walk_of(
        "pub flow f(g: F32 at param) -> F32 at sample {\n  let a = prev~(^b) * g\n  let b = a + g\n  b\n}\n",
        "f",
    );
    assert!(f.complete);
    assert_eq!((f.let_("a"), f.let_("b")), (S, S));
    assert_eq!((f.expr("^b"), f.expr("a + g")), (S, S));
}

#[test]
fn a_feedback_to_a_later_let_with_no_loop_reads_its_clock() {
    let f = walk_of(
        "pub flow f(x: F32 at sample, g: F32 at param) -> F32 at sample {\n  let a = prev~(^b)\n  let b = x * 2.0\n  let c = g * 2.0\n  a + b + c\n}\n",
        "f",
    );
    assert!(f.complete);
    assert_eq!((f.let_("a"), f.let_("b"), f.let_("c")), (S, S, Clock::Param));
    // A `param` read by `^` (E0813): the delay is in error in stage 1 too
    // (R-496), and in stage 2 (§18.1), and `b` after it is walked.
    let f = walk_of(
        "pub flow f(g: F32 at param) -> F32 at sample {\n  let a = prev~(^b)\n  let b = g * 2.0\n  a\n}\n",
        "f",
    );
    assert!(!f.complete);
    assert_eq!(f.code(), Some(onsa_diag::Code::E0813));
    assert_eq!((f.walked.lets[0], f.walked.lets[1]), (Clock::Error, Clock::Param));
    assert_eq!((f.local("a"), f.local("b"), f.expr("^b")), (Clock::Error, Clock::Param, Clock::Param));
}

#[test]
fn the_operand_of_at_is_no_read_of_its_let() {
    let f = walk_of(
        "pub flow f(g: F32 at param) -> F32 at sample {\n  let bs = g at sample\n  let a = prev~(bs)\n  a\n}\n",
        "f",
    );
    assert!(f.complete);
    assert_eq!((f.let_("bs"), f.let_("a"), f.expr("g")), (S, S, Clock::Param));
    // §11.3: `a` is `sample` whatever the clock of `b`.
    let f = walk_of(
        "pub flow f(g: F32 at param) -> F32 at sample {\n  let a = prev~(^b at sample)\n  let b = g\n  a + b\n}\n",
        "f",
    );
    assert!(f.complete);
    assert_eq!(f.code(), None);
    assert_eq!((f.walked.lets[0], f.walked.lets[1]), (S, Clock::Param));
    assert_eq!((f.expr("^b"), f.expr("^b at sample")), (Clock::Param, S));
}

#[test]
fn the_init_of_a_delay_has_its_own_clock() {
    let f = walk_of(
        "pub flow f(x: F32 at sample, k: F32 at init) -> F32 at sample {\n  let k2 = k * 2.0\n  let c = prev~(x, k2)\n  c\n}\n",
        "f",
    );
    assert!(f.complete);
    assert_eq!((f.let_("k2"), f.let_("c")), (Clock::Init, S));
    assert_eq!((f.expr("k2"), f.expr("prev~(x, k2)")), (Clock::Init, S));
}

#[test]
fn a_call_of_a_flow_has_the_clock_of_its_output_not_of_its_arguments() {
    let f = walk_of(
        "pub flow g(y: F32 at param) -> F32 at sample { y * 2.0 }\npub flow f(c: F32 at param) -> F32 at sample {\n  let a = g~(c)\n  a\n}\n",
        "f",
    );
    assert!(f.complete);
    assert_eq!((f.let_("a"), f.expr("c"), f.expr("g~(c)")), (S, Clock::Param, S));
}

#[test]
fn the_bindings_of_a_match_and_the_index_of_a_par() {
    let f = walk_of(
        "pub flow f(x: F32 at sample, c: F32 at param) -> F32 at sample {\n  let p = par i in 0..<2 { x }\n  let m = match Some(c) {\n    Some(v) => v,\n    None => 0.0,\n  }\n  p[0] + m\n}\n",
        "f",
    );
    assert!(f.complete);
    assert_eq!((f.local("x"), f.local("c")), (S, Clock::Param));
    assert_eq!((f.local("p"), f.local("i")), (S, Clock::Const));
    assert_eq!((f.local("m"), f.local("v")), (Clock::Param, Clock::Param));
}

/// §18.1 (M-5): the output of the callee has its clock in error, so the call
/// is in error, and no place of the caller that reads it has a diagnostic.
#[test]
fn a_call_of_a_flow_whose_output_clock_is_in_error_is_in_error_and_quiet() {
    let callee = "pub flow g(y: F32 at sample) -> F32 at nope { y }\n";
    let callers = [
        "pub flow f(x: F32 at sample) -> F32 at sample {\n  let a = g~(x) at param\n  x\n}\n",
        "fn half(v: F32) -> F32 { v * 0.5 }\npub flow f(x: F32 at sample) -> F32 at sample {\n  let a = half(g~(x))\n  x\n}\n",
        "pub flow h(c: F32 at param) -> F32 at sample { c }\npub flow f(x: F32 at sample) -> F32 at sample {\n  let a = h~(g~(x))\n  x + a\n}\n",
        "pub flow f(x: F32 at sample) -> F32 at sample {\n  let a = prev~(x, g~(x))\n  a\n}\n",
    ];
    for caller in callers {
        let f = walk_of(&format!("{callee}{caller}"), "f");
        assert!(f.complete, "{caller}");
        assert_eq!(f.expr("g~(x)"), Clock::Error, "{caller}");
        assert_eq!(f.walked.diag, None, "{caller}");
    }
}

/// The codes of the diagnostics of `src` and the text each is at.
fn reported(src: &str) -> Vec<(onsa_diag::Code, String)> {
    let a = check(src);
    let at = |d: &onsa_diag::Diagnostic| src[d.span.start as usize..d.span.end as usize].to_string();
    a.diagnostics.iter().map(|d| (d.code, at(d))).collect()
}

/// Stage 2 walks on past an error and keeps the first diagnostic in the
/// order of the file (§18.1), of two errors in either order, an outer one
/// before an inner one; and the walk records the clocks and the nodes after
/// an error.
#[test]
fn the_walk_keeps_the_first_diagnostic_by_position() {
    let head = "pub fn noisy(v: F32) -> F32 uses {Alloc} { v }\npub flow f(x: F32 at sample, g: F32 at param) -> F32 at sample {\n";
    let cases = [
        ("  let a = x at param\n  let b = prev~(g)\n  x\n}\n", onsa_diag::Code::E0815, "x at param"),
        ("  let b = prev~(g)\n  let a = x at param\n  x\n}\n", onsa_diag::Code::E0813, "g"),
        ("  let s = (noisy(x), \"a\")\n  x\n}\n", onsa_diag::Code::E0810, "let s = (noisy(x), \"a\")"),
        // E0805 reads no clock: the outer call is reported.
        ("  let a = noisy(noisy(x))\n  x\n}\n", onsa_diag::Code::E0805, "noisy(noisy(x))"),
    ];
    for (body, code, at) in cases {
        let src = format!("{head}{body}");
        assert_eq!(reported(&src), vec![(code, at.to_string())], "{body}");
    }
    let f = walk_of(&format!("{head}{}", cases[0].0), "f");
    assert_eq!(f.walked.node_of.len(), 1);
    assert_eq!((f.local("a"), f.local("b")), (Clock::Param, Clock::Error));
    // `vdelay~` of no float (E0416, §11.4) before a later `let` of no Copy
    // (E0810).
    let src =
        "pub flow f(x: I32 at sample) -> I32 at sample {\n  let a = vdelay~(x, 1, 8)\n  let s = \"text\"\n  a\n}\n";
    assert_eq!(reported(src), vec![(onsa_diag::Code::E0416, "vdelay~(x, 1, 8)".to_string())]);
    // An E0713 held is the first by position too, and behind an error of the
    // flow checks (§18.1).
    let inout = "pub struct Pt { x: F32 }\nimpl Pt {\n  pub rt fn bump(inout self, v: F32) -> F32 { v }\n}\npub flow f(x: F32 at sample, c: F32 at param) -> F32 at sample {\n  let p = Pt { x: 1.0 }\n";
    let src = format!("{inout}  let k = p.bump(p.bump(x))\n  x + k\n}}\n");
    assert_eq!(reported(&src), vec![(onsa_diag::Code::E0713, "p.bump(p.bump(x))".to_string())]);
    let f = walk_of(&format!("{inout}  let k = p.bump(x)\n  let a = prev~(c)\n  x + k\n}}\n"), "f");
    assert_eq!(f.code(), Some(onsa_diag::Code::E0813));
    assert!(f.walked.inout_call.is_some());
}

/// §18.1: an expression whose rule of the clock rests on a check that fails
/// is in error (the E0813 of a delay, the E0805 and the E0815 of a call of a
/// function), and the places that read it have no diagnostic; an error that
/// leaves the clock known (the E0815 of `at`) does not quiet them.
#[test]
fn a_part_in_error_gives_no_diagnostic_to_its_users() {
    let head = "pub fn slow(v: F32) -> F32 { v }\npub fn noisy(v: F32) -> F32 uses {Alloc} { v }\npub flow f(x: F32 at sample, c: F32 at init, p: F32 at param) -> F32 at sample {\n";
    let cases = [
        // The `at` of a computed expression (E0200) and a function that is
        // not `rt` (E0815) read a delay in error.
        ("  let a = (prev~(p) + 1.0) at sample\n  x\n}\n", onsa_diag::Code::E0813, "p"),
        ("  let a = slow(prev~(p))\n  x\n}\n", onsa_diag::Code::E0813, "p"),
        // The E0815 of the marking at a call of `slow` at `init` in a
        // branch a condition at `sample` selects (§11.5) is before the
        // E0813 after it.
        ("  (if x > 0.0 { slow(c) } else { 0.0 }) + prev~(p)\n}\n", onsa_diag::Code::E0815, "slow(c)"),
        // The calls with E0805 and E0815 are in error.
        ("  let a = slow(slow(x) + c)\n  x\n}\n", onsa_diag::Code::E0815, "slow(x)"),
        ("  let a = slow(noisy(x))\n  x\n}\n", onsa_diag::Code::E0805, "noisy(x)"),
        ("  let a = (noisy(x)) at param\n  x\n}\n", onsa_diag::Code::E0805, "(noisy(x))"),
        // `e at k` is at `k` with its E0815: the E0813 of the delay over it
        // is at the same place, and first by its code (§18.1).
        ("  let a = prev~(x at param)\n  x\n}\n", onsa_diag::Code::E0813, "x at param"),
    ];
    for (body, code, at) in cases {
        let src = format!("{head}{body}");
        assert_eq!(reported(&src), vec![(code, at.to_string())], "{body}");
    }
    let f = walk_of(&format!("{head}{}", cases[0].0), "f");
    assert_eq!((f.expr("prev~(p)"), f.expr("(prev~(p) + 1.0) at sample"), f.local("a")), (Clock::Error, S, S));
}

/// S-1043 C2 (§11.5): an interpolated string, the result of a call of a
/// function and a literal whose own type is not Dup make a value dropped
/// with `Alloc`: E0805 at it, and in error in both stages, so that no outer
/// check reads its clock (the first argument of a delay, a function that is
/// not `rt`, `at`). A literal that is Dup is not one (the call in it is), nor
/// a static value, nor a call whose result is Copy (§5.4, S-1076).
#[test]
fn a_value_made_with_alloc_to_drop_is_in_error() {
    let head = "pub fn slow(s: Str) -> F32 { 1.0 }\npub rt fn mk(n: U32) -> Str { \"x\" }\npub rt fn pick(o: Option[Str]) -> F32 { 1.0 }\npub rt fn has(o: Option[Buf[F32]]) -> F32 { 1.0 }\npub rt fn pair(v: F32) -> (F32, F32) { (v, v) }\npub flow f(x: F32 at sample, c: Bool at sample) -> F32 at sample {\n";
    let cases = [
        ("  let a = prev~(slow(\"{x}\"))\n  x\n}\n", "\"{x}\"", Clock::Error),
        // `e at k` is at `k` (§11.3).
        ("  let a = F32.from(mk(1).len()) at param\n  x\n}\n", "mk(1)", Clock::Param),
        ("  let a = pick(Some(mk(1)))\n  x\n}\n", "mk(1)", Clock::Error),
        ("  let a = has(None)\n  x\n}\n", "None", Clock::Error),
    ];
    for (body, at, a) in cases {
        let src = format!("{head}{body}");
        assert_eq!(reported(&src), vec![(onsa_diag::Code::E0805, at.to_string())], "{body}");
        let f = walk_of(&src, "f");
        assert_eq!((f.expr(at), f.let_("a")), (Clock::Error, a), "{body}");
    }
    let body = "  let a = pick(Some(if c { \"a\" } else { \"b\" })) + pick(None) + pair(x).0\n  a\n}\n";
    let f = walk_of(&format!("{head}{body}"), "f");
    assert!(f.complete && f.code().is_none());
    assert_eq!((f.expr("pick(None)"), f.expr("pair(x)")), (Clock::Const, S));
}

/// S-1049 (§6.6, §11.5): E0805 suggests a constant only for a call of
/// constants, for both an explicit effect and a drop that needs Alloc.
#[test]
fn alloc_note_only_for_constant_arguments() {
    let head =
        "pub fn noisy(x: F32, y: F32) -> F32 uses {Alloc} { x + y }\npub rt fn mk(x: F32, y: F32) -> Str { \"x\" }\n";
    let head = format!("{head}rt fn sq(v: F32) -> F32 {{ v * v }}\n");
    for (args, expected) in [("1.0, 2.0", true), ("1.0, x", false), ("sq(1.0), 2.0", true), ("sq(x), 2.0", false)] {
        for value in [format!("noisy({args})"), format!("F32.from(mk({args}).len())")] {
            let src = format!("{head}pub flow f(x: F32 at sample) -> F32 at sample {{ x + {value} }}\n");
            let a = check(&src);
            let [d] = a.diagnostics.as_slice() else { panic!("{src}: {:?}", a.diagnostics) };
            assert_eq!(d.code, onsa_diag::Code::E0805, "{src}");
            assert!(d.fixes.is_empty(), "{src}");
            let notes: Vec<_> = d.notes.iter().filter(|n| n.message.contains("`const`")).collect();
            assert_eq!(notes.len(), usize::from(expected), "{src}: {d:?}");
            assert!(notes.iter().all(|n| n.span.is_none() && n.message.contains("`Alloc`")), "{src}");
        }
    }
}

#[test]
fn alloc_note_excludes_an_index_even_in_a_nested_argument() {
    let a = check(
        "fn noisy(i: U32) -> U32 uses {Alloc} { i }
pub flow f(x: U32 at sample) -> U32 at sample {
  (par i in 0 ..< 2 { x + noisy(i + 1) })[0]
}
",
    );
    let [d] = a.diagnostics.as_slice() else { panic!("{:?}", a.diagnostics) };
    assert_eq!(d.code, onsa_diag::Code::E0805);
    assert!(!d.notes.iter().any(|n| n.message.contains("`const`")));
}

/// S-1048 (b), R-551 (§11.3): the type of an expression of a flow body is
/// not Affine (E0810): a flow state, and a tuple, an `Option` and a struct
/// that hold one, at the first by place (an arm's binding of one is then
/// never made, nor moved twice); it keeps the clock its rule gives. Of one
/// that is also made with `Alloc` to drop, E0805 (S-1153); of one that also
/// holds a function type, the E0810 of that, whose note walks the type. A
/// Shared value (a static string an arm binds) is none.
#[test]
fn an_affine_value_in_a_flow_body_is_e0810() {
    let head = "pub flow h(x: F32 at sample) -> F32 at sample { prev~(x) }
pub struct W { s: h.State, v: F32 }
pub struct WF { s: h.State, f: rt fn(F32) -> F32, v: F32 }
pub struct WB { s: h.State, b: Buf[F32], v: F32 }
pub rt fn mks(v: F32) -> h.State { panic(\"x\") }
pub rt fn mko(v: F32) -> Option[h.State] { None }
pub rt fn mkt(v: F32) -> (h.State, F32) { panic(\"x\") }
pub rt fn mkw(v: F32) -> W { panic(\"x\") }
pub rt fn mkwf(v: F32) -> WF { panic(\"x\") }
pub rt fn mkwb(v: F32) -> WB { panic(\"x\") }
pub rt fn peek(s: h.State) -> F32 { 1.0 }
pub rt fn eat(move s: h.State) -> F32 { 1.0 }
pub rt fn slen(s: Str) -> F32 { 1.0 }
pub flow f(x: F32 at sample, c: Bool at sample) -> F32 at sample {\n";
    let e0810 = onsa_diag::Code::E0810;
    let cases = [
        ("  x * peek(mks(x))\n}\n", e0810, "mks(x)"),
        ("  x * mkt(x).1\n}\n", e0810, "mkt(x)"),
        ("  match mko(x) {\n    Some(st) => x * eat(st) * eat(st),\n    None => 0.0,\n  }\n}\n", e0810, "mko(x)"),
        ("  match mko(x) {\n    Some(st) => x * eat(st) * peek(st),\n    None => 0.0,\n  }\n}\n", e0810, "mko(x)"),
        ("  x * peek(mkw(x).s)\n}\n", e0810, "mkw(x)"),
        ("  x * mkwf(x).v\n}\n", e0810, "mkwf(x)"),
        ("  x * mkwb(x).v\n}\n", onsa_diag::Code::E0805, "mkwb(x)"),
    ];
    for (body, code, at) in cases {
        let src = format!("{head}{body}");
        assert_eq!(reported(&src), vec![(code, at.to_string())], "{body}");
    }
    let src = format!("{head}  x * peek(mks(x))\n}}\n");
    assert_eq!(walk_of(&src, "f").expr("mks(x)"), S);
    let message = |body: &str| check(&format!("{head}{body}")).diagnostics[0].message.clone();
    assert!(message("  x * mkwf(x).v\n}\n").contains("function type"));
    assert!(message("  x * peek(mks(x))\n}\n").contains("`h.State` is Affine"));
    let body = "  match (if c { Some(\"a\") } else { None }) {\n    Some(s) => x * slen(s),\n    None => x,\n  }\n}\n";
    assert_eq!(reported(&format!("{head}{body}")), vec![]);
}

/// A `par` whose body holds state and one whose body holds none are read
/// alike in the flow stage (§11.5, S-1551): no diagnostic of their own.
#[test]
fn a_par_with_or_without_state_in_its_body_has_no_diagnostic() {
    let pre = "pub flow lp(x: F32 at sample) -> F32 at sample {\n  x\n}\n";
    for body in [
        "par i in 0 ..< 2 { x }",
        "par i in 0 ..< 2 { lp~(x) }",
        "par i in 0 ..< 2 { (par j in 0 ..< 2 { lp~(x) })[0] }",
        "par i in 0 ..< 2 { (par j in 0 ..< 2 { x })[0] + lp~(x) }",
    ] {
        let src = format!("{pre}pub flow u(x: F32 at sample) -> [F32; 2] at sample {{\n  {body}\n}}\n");
        let a = check(&src);
        assert!(a.diagnostics.is_empty(), "{body}: {:?}", a.diagnostics);
    }
}

/// §11.3: an `if` chain is the join of its links, and a later `if` of it
/// that of its own links.
#[test]
fn the_later_ifs_of_a_chain_have_the_clocks_of_their_links() {
    let f = walk_of(
        "pub flow f(x: F32 at sample, p: F32 at param) -> F32 at sample {\n  let a = if x > 0.0 { x } else if p > 0.0 { p } else { 1.0 }\n  let u = prev~(x)\n  let v = prev~(p at sample)\n  let b = if p > 1.0 { u } else if p > 0.0 { p } else { v }\n  a + b\n}\n",
        "f",
    );
    assert!(f.complete);
    assert_eq!((f.let_("a"), f.expr("if p > 0.0 { p } else { 1.0 }")), (S, Clock::Param));
    assert_eq!((f.let_("b"), f.expr("if p > 0.0 { p } else { v }")), (S, S));
}

/// M-7, S-1198 (provisional): a loop of two `let`s that two ratios enter is
/// one E0815, at the initializer of the `let` the second enters, and every
/// `let` of the loop is in error; one `let` of a tick of a ratio names the
/// node of its whole value in its scope (S-1139 (a)).
#[test]
fn a_loop_of_two_ratios_is_one_e0815_at_the_let_the_second_enters() {
    let f = walk_of(
        "pub flow f(p: F32 at param, q: F32 at param, x: F32 at sample) -> F32 at sample {\n  let a = p at (sample / 4)\n  let c = q at (sample / 2)\n  let u = prev~(^v) + a\n  let v = u + c\n  x\n}\n",
        "f",
    );
    let d = f.walked.diag.as_ref().expect("a diagnostic");
    assert_eq!((d.code, &f.src[d.span.start as usize..d.span.end as usize]), (onsa_diag::Code::E0815, "u + c"));
    assert_eq!(d.notes.len(), 3, "{d:?}");
    assert_eq!((f.walked.checked[2], f.walked.checked[3]), (Clock::Error, Clock::Error));
    let g = walk_of(
        "pub flow g(p: F32 at param, x: F32 at sample) -> F32 at sample {\n  let d = prev~(p at (sample / 4))\n  x * (d at sample)\n}\n",
        "g",
    );
    assert!(g.complete, "{:?}", g.walked.diag);
    let paths: Vec<&str> =
        g.a.plan(crate::FlowId::decl(g.flow)).unwrap().nodes.iter().map(|n| n.path.as_str()).collect();
    assert_eq!(paths, ["d.prev_0"]);
}

/// A chain whose modifiers multiply past 2^24 is E0808 at the first modifier that passes it, in the order they are written (S-1089), whatever its ratio is (a ratio of 1 and one that
/// no clock names, past 2^63, are the same), and in error, so its readers and its head arguments report nothing: no internal error of a clock with no text.
#[test]
fn a_chain_past_2_to_the_24_is_e0808_at_the_first_modifier_that_passes_and_quiet() {
    let lp = "pub flow lp(x: F32 at sample) -> F32 at sample { x }\n";
    for (chain, at) in [
        ("up~(2147483648).up~(2147483648).up~(2147483648)", "up"),
        ("down~(2147483648).down~(2147483648).down~(2147483648)", "down"),
        ("up~(2147483648).up~(2147483648).down~(2147483648).down~(2147483648)", "up"),
        ("down~(4096).down~(8192).down~(2)", "down"),
        ("up~(8192).down~(8192)", "down"),
    ] {
        let src = format!("{lp}pub flow f(x: F32 at sample) -> F32 at sample {{\n  x + lp~(x).{chain}\n}}\n");
        let got = reported(&src);
        assert_eq!(got.len(), 1, "{chain}: {got:?}");
        assert_eq!((format!("{:?}", got[0].0), got[0].1.as_str()), ("E0808".to_string(), at), "{chain}");
        // The first modifier that passes: the first of the three of 2^31, the second of `.down~(4096).down~(8192).down~(2)` and of `.up~(8192).down~(8192)`.
        let passes = match chain {
            "down~(4096).down~(8192).down~(2)" => chain.find(".down~(8192)").unwrap() + 1,
            "up~(8192).down~(8192)" => chain.find(".down~(8192)").unwrap() + 1,
            _ => 0,
        };
        let start = src.find(chain).unwrap() + passes;
        assert_eq!(check(&src).diagnostics[0].span.start as usize, start, "{chain}: at the first modifier that passes");
    }
}

/// A product of exactly 2^24 is no error, whatever the directions are.
#[test]
fn a_chain_of_exactly_2_to_the_24_is_no_error() {
    let lp = "pub flow lp(x: F32 at sample) -> F32 at sample { x }\n";
    for chain in
        ["down~(4096).down~(4096)", "down~(16777216)", "up~(4096).down~(4096)", "down~(1048576).down~(8).down~(2)"]
    {
        let src = format!("{lp}pub flow f(p: F32 at param) -> F32 at sample {{\n  lp~(p).{chain} at sample\n}}\n");
        let got = reported(&src);
        assert!(got.is_empty(), "{chain}: {got:?}");
    }
}

/// The one diagnostic of the flow `f` of `body` after the `lp` of the
/// `sample` input `x` (`p` at `param`, `c` a `Bool` at `sample`): its code,
/// its text and the titles of its candidates.
fn the_text(body: &str) -> (String, String, Vec<String>) {
    let lp = "pub flow lp(x: F32 at sample) -> F32 at sample { x * 0.5 + prev~(x) * 0.5 }\n";
    let src = format!(
        "{lp}pub flow f(p: F32 at param, x: F32 at sample, c: Bool at sample) -> F32 at sample {{\n{body}\n}}\n"
    );
    let a = check(&src);
    let [d] = &a.diagnostics[..] else { panic!("one diagnostic expected: {:?}\n{src}", a.diagnostics) };
    (format!("{:?}", d.code), d.message.clone(), d.fixes.iter().map(|f| f.title().to_string()).collect())
}

/// A delay in the argument of the head of a chain keeps its state at the
/// tick of the frame (§11.9), which the text of its E0813 names as its
/// candidate does; of a `.up~` frame, whose ticks keep none (S-1097), the
/// `sample` of the body.
#[test]
fn the_e0813_in_the_head_of_a_chain_names_the_tick_of_its_frame() {
    for (body, must) in [
        ("  lp~(prev~(p)).down~(2) at sample", "must be at the clock `sample / 2`; this one is at `param`"),
        ("  lp~(prev~(5.0)).down~(2).down~(2) at sample", "must be at the clock `sample / 4`; this one is a constant"),
        ("  prev~(p) + x", "must be at the clock `sample`; this one is at `param`"),
        ("  let y = lp~(prev~(p)).up~(2)\n  x", "must be at the clock `sample`; this one is at `param`"),
    ] {
        let (code, msg, _) = the_text(body);
        assert_eq!(code, "E0813", "{body}");
        assert!(msg.contains(must), "{body}: {msg}");
    }
}

/// S-1083: even a single argument at `sample * N` makes the whole call E0815.
#[test]
fn a_unary_call_on_an_up_value_is_e0815() {
    let src = "rt fn half(v: F32) -> F32 { v * 0.5 }
pub flow lp(x: F32 at sample) -> F32 at sample { x }
pub flow f(p: F32 at param, x: F32 at sample) -> F32 at sample {
  let y = half(lp~(p).up~(2))
  x
}";
    assert_eq!(reported(src), [(onsa_diag::Code::E0815, "half(lp~(p).up~(2))".to_string())]);
}

/// An operation of a value at `sample * N` of the call side is E0815 for
/// now (S-1083, provisional (1)), whose text says so, not that two equal
/// clocks do not meet; two ticks of other ratios keep the text of a clash.
#[test]
fn the_e0815_of_an_operation_of_an_up_value_says_it_takes_none_for_now() {
    let none = "a value at `sample * 2` takes no operation at the call side for now";
    for (body, text) in [
        ("  let y = lp~(p).up~(2)\n  let z = lp~(p).up~(2)\n  (y + z) * x", none),
        ("  let y = lp~(p).up~(2)\n  (-y) * x", none),
        ("  let y = lp~(p).up~(2)\n  (y + x) * x", none),
        (
            "  let a = lp~(p).down~(2)\n  let b = lp~(p).down~(4)\n  (a + b) at sample",
            "the operands are at the clocks `sample / 2` and `sample / 4`, which do not meet",
        ),
    ] {
        let (code, msg, _) = the_text(body);
        assert_eq!(code, "E0815", "{body}");
        assert!(msg.contains(text), "{body}: {msg}");
    }
}

/// An argument slower than its input is read at it with `at` (§11.3),
/// which the text of its E0815 says; one faster is never made slower.
#[test]
fn the_e0815_of_a_slower_argument_says_to_read_it_with_at() {
    for (body, text) in [
        (
            "  let s = lp~(p).down~(8)\n  lp~(s).down~(4) at sample",
            "is at `sample / 4`; read it at `sample / 4` with `at`",
        ),
        ("  let s = lp~(p).down~(8)\n  lp~(s) at sample", "is at `sample`; read it at `sample` with `at`"),
        ("  lp~(x).down~(2) at sample", "is at `sample / 2`; a value is never made slower"),
    ] {
        let (code, msg, _) = the_text(body);
        assert_eq!(code, "E0815", "{body}");
        assert!(msg.contains(text), "{body}: {msg}");
    }
}

/// A `sample` value given to an input at `sample * N` of the caller (in the
/// frame of an `.up~`, and of the input of a conversion flow) is E0815, whose
/// text names what makes such a value (§11.3, §11.9), not that a value is
/// never made slower: the argument is the slower one (R-513).
#[test]
fn the_e0815_of_a_sample_value_to_an_input_at_sample_times_n_names_what_makes_one() {
    let fold = "flow fold2(x: F32 at (sample * 2)) -> F32 at sample { 0.0 }\n";
    let up = the_text("  let y = lp~(x).up~(2)\n  x");
    let flow = check(&format!("{fold}pub flow f(x: F32 at sample) -> F32 at sample {{\n  fold2~(x)\n}}\n"));
    let [d] = &flow.diagnostics[..] else { panic!("one diagnostic expected: {:?}", flow.diagnostics) };
    for (code, msg) in [(up.0, up.1), (format!("{:?}", d.code), d.message.clone())] {
        assert_eq!(code, "E0815", "{msg}");
        let text =
            "is at `sample * 2`; a value at `sample * 2` comes from a conversion flow or a `.up~` (§11.3, §11.9)";
        assert!(msg.contains(text) && !msg.contains("slower"), "{msg}");
    }
}

/// The two views of a port of a derived clock (§11.9): the body reads an
/// input at `(sample * 2)` as an array of 2 at its `sample` and one at
/// `(sample / 4)` at that tick, and a caller reads them in the frame of its
/// call (`.down~(2)`: `sample` and `sample / 8`), whose output is a tick of
/// the frame.
#[test]
fn a_port_of_a_derived_clock_is_of_the_body_in_the_body_and_of_the_frame_at_a_call() {
    let src = "flow g(x: F32 at (sample * 2), lf: F32 at (sample / 4)) -> F32 at sample {\n  x[1] * (lf at sample)\n}\n\
               pub flow f(p: F32 at param, s: F32 at sample) -> F32 at sample {\n  let a = p at (sample / 8)\n  g~(s, a).down~(2) at sample\n}\n";
    let g = walk_of(src, "g");
    assert!(g.complete);
    assert_eq!((g.local("x"), g.local("lf")), (S, Clock::Tick(Ratio(-2))));
    let locals = &g.a.plan(crate::FlowId::decl(g.flow)).unwrap().body.locals;
    let x = locals.iter().find(|l| l.name == "x").unwrap();
    assert_eq!(g.a.display_type(x.ty), "[F32; 2]");
    let f = walk_of(src, "f");
    assert!(f.complete, "{:?}", f.walked.diag);
    assert_eq!(f.expr("g~(s, a)"), Clock::Tick(Ratio(-1)));
}

/// A port whose derived clock is in error (its N, its base) is in error to
/// its callers, so they report nothing more (§18.1), and the output of the
/// body is read at the clock it writes the output at (S-1098 (b)).
#[test]
fn a_port_of_a_derived_clock_in_error_is_quiet_to_its_callers() {
    let callees = "flow h(x: F32 at (sample * 3)) -> F32 at sample {\n  x\n}\n\
                   flow k(p: F32 at (param / 2)) -> F32 at sample {\n  p\n}\n\
                   flow q(x: F32 at sample) -> F32 at (sample / 6) {\n  x\n}\n";
    let caller = "pub flow f(s: F32 at sample) -> F32 at sample {\n  (h~(s).down~(4) at sample) + k~(s) + q~(s)\n}\n";
    let got = reported(&format!("{callees}{caller}"));
    let texts: Vec<_> = got.iter().map(|(c, t)| (*c, t.as_str())).collect();
    use onsa_diag::Code::{E0808, E0810};
    assert_eq!(texts, [(E0808, "3"), (E0810, "at (param / 2)"), (E0808, "6")]);
    let slow = "pub flow o(l8: F32 at (sample / 8)) -> F32 at (sample / 4) {\n  l8\n}\n";
    let got = reported(slow);
    assert_eq!(got.iter().map(|(c, t)| (*c, t.as_str())).collect::<Vec<_>>(), [(onsa_diag::Code::E0815, "l8")]);
}

/// R-496: stage 1 knows each check that gives a clock in error (the E0813
/// of a delay, the E0805 and the non-`rt` E0815 of a call, a delay in a
/// branch), so `^b` of a `let` in error is in error and reports nothing
/// (§18.1), and the error reported is the one of `b`. An instance in a
/// branch is no error of the walk in either stage (§11.5), including a
/// block (`.up~` / `.down~`), its `let`s at their clocks. A tickless clock in
/// the first argument of a delay that reads a ⊥ of the loop being solved is
/// ⊥ there, not an error: the loop is the `sample` of the body (S-567 P3).
#[test]
fn stage_one_knows_a_let_in_error() {
    let head = "pub fn slow(v: F32) -> F32 { v * 0.5 }\npub fn noisy(v: F32) -> F32 uses {Alloc} { v }\n\
                pub flow lp(x: F32 at sample) -> F32 at sample {\n  prev~(x)\n}\n";
    for (b, code) in [
        ("prev~(p * 2.0)", onsa_diag::Code::E0813),
        ("noisy(p)", onsa_diag::Code::E0805),
        ("slow(p)", onsa_diag::Code::E0815),
        ("if c { prev~(x) } else { x }", onsa_diag::Code::E0811),
    ] {
        let src = format!(
            "{head}pub flow f(x: F32 at sample, p: F32 at param, c: Bool at sample) -> F32 at sample {{\n  let a = prev~(slow(^b))\n  let b = {b}\n  a + x\n}}\n"
        );
        let f = walk_of(&src, "f");
        assert_eq!(f.code(), Some(code), "{b}: {:?}", f.walked.diag);
        assert_eq!((f.walked.lets[0], f.walked.lets[1]), (Clock::Error, Clock::Error), "{b}");
    }
    let f = walk_of(
        "pub flow f(x: F32 at sample, k: F32 at param) -> F32 at sample {\n  let y = prev~(^y * k)\n  y + x\n}\n",
        "f",
    );
    assert!(f.complete, "{:?}", f.walked.diag);
    assert_eq!(f.let_("y"), S);
    let src = format!(
        "{head}pub flow f(x: F32 at sample, c: Bool at param) -> F32 at sample {{\n  let a = prev~(^b)\n  let b = if c {{ lp~(x).up~(2).down~(2) }} else {{ x }}\n  a + x\n}}\n"
    );
    let f = walk_of(&src, "f");
    assert_eq!(f.code(), None, "{:?}", f.walked.diag);
    assert!(f.complete);
    assert_eq!((f.walked.lets[0], f.walked.lets[1]), (S, S));
    assert_eq!((f.walked.checked[0], f.walked.checked[1]), (S, S));
}

/// What may hold state in a branch (§11.5, §11.2, S-1546), one flow per form:
/// an instance and a `par` with no delay in it are no error of the walk (of
/// a branch chosen at `param`, lowered); a built-in delay
/// is an error in a branch, in the arguments of an instance and in a `par`
/// too, at the outermost; any thing with state is one in a branch a `^name`
/// chooses, by the condition of an `if` or any guard of a `match`, in a
/// guard (one in a branch in a guard too) and on the right of `&&`. A
/// `^name` in a later condition of a chain leaves the branches before it
/// as they are (S-1563).
#[test]
fn what_holds_state_in_a_branch() {
    use onsa_diag::Code::{E0806, E0811};
    let head = "flow lp(x: F32 at sample) -> F32 at sample {\n  prev~(x) + x\n}\n";
    let flows = [
        ("if k { lp~(x) } else { lp~(x * 2.0) }", None),
        ("if k { (par i in 0 ..< 2 { lp~(x) })[0] } else { x }", None),
        ("if c { lp~(prev~(x)) } else { x }", Some((E0811, "prev~(x)"))),
        ("if c { (par i in 0 ..< 2 { prev~(x) })[0] } else { x }", Some((E0811, "(par i in 0 ..< 2 { prev~(x) })"))),
        ("let y: F32 = prev~(if ^y > 0.0 { lp~(x) } else { x })\n  y", Some((E0811, "lp~(x)"))),
        ("let y: F32 = prev~(match c { true if ^y > 0.0 => x, _ => lp~(x) })\n  y", Some((E0811, "lp~(x)"))),
        (
            "let y: F32 = prev~(if c { lp~(x) } else if ^y > 0.0 { lp~(x * 2.0) } else { x })\n  y",
            Some((E0811, "lp~(x * 2.0)")),
        ),
        ("match c { true if (if c { lp~(x) } else { x }) > 0.0 => x, _ => 0.0 }", Some((E0811, "lp~(x)"))),
        ("if c && (if c { lp~(x) } else { x }) > 0.0 { x } else { 0.0 }", Some((E0806, "lp~(x)"))),
    ];
    for (body, want) in flows {
        let src = format!(
            "{head}pub flow f(x: F32 at sample, c: Bool at sample, k: Bool at param) -> F32 at sample {{\n  {body}\n}}\n"
        );
        let got = reported(&src);
        let want: Vec<_> = want.into_iter().collect();
        assert_eq!(got.iter().map(|(c, t)| (*c, t.as_str())).collect::<Vec<_>>(), want, "{body}");
    }
}

/// The note of a thing with state where it may not be (§11.2, §11.5) is the
/// one of a flow call there, of the innermost place that forbids one: a
/// delay in a branch where a flow call may be is wrapped in a flow, one in a
/// branch a `^name` chooses (an instance too) takes the `if` into a `let`,
/// and a guard or the right of `&&` around has none.
#[test]
fn the_note_of_a_thing_with_state_is_of_a_flow_call_there() {
    let (wrap, take) = (Some("write the delay in a flow"), Some("`prev~(^t)`"));
    let head = "flow lp(x: F32 at sample) -> F32 at sample {\n  prev~(x) + x\n}\n";
    let flows = [
        ("if c { prev~(x) } else { x }", wrap),
        ("let y: F32 = prev~(if ^y > 0.0 { prev~(x) } else { x })\n  y", take),
        ("let y: F32 = prev~(if ^y > 0.0 { lp~(x) } else { x })\n  y", take),
        ("match c { true if (if c { prev~(x) } else { x }) > 0.0 => x, _ => 0.0 }", None),
        ("if c && (if c { prev~(x) } else { x }) > 0.0 { x } else { 0.0 }", None),
    ];
    for (body, want) in flows {
        let src = format!("{head}pub flow f(x: F32 at sample, c: Bool at sample) -> F32 at sample {{\n  {body}\n}}\n");
        let a = check(&src);
        let [d] = &a.diagnostics[..] else { panic!("one diagnostic expected: {:?}\n{src}", a.diagnostics) };
        let rules: Vec<&str> = d.notes.iter().filter(|n| n.span.is_none()).map(|n| n.message.as_str()).collect();
        match want {
            Some(w) => assert!(matches!(&rules[..], [r] if r.contains(w)), "{body}: {rules:?}"),
            None => assert!(rules.is_empty(), "{body}: {rules:?}"),
        }
    }
}

/// A part in a branch leaves the E0713 of a call of an `inout self`
/// method visible (§18.1, §5.2).
#[test]
fn an_inout_call_comes_before_a_part_in_a_branch() {
    let src = "pub struct Pt { x: F32 }
impl Pt {
  pub rt fn bump(inout self, v: F32) -> F32 { v }
}
flow acc(x: F32 at sample) -> F32 at sample {
  let y = x + prev~(^y)
  y
}
pub flow f(x: F32 at sample, c: Bool at param) -> F32 at sample {
  let a = if c { acc~(x) } else { 0.0 }
  let p = Pt { x: 1.0 }
  let k = p.bump(x)
  a + k
}
";
    assert_eq!(reported(src), [(onsa_diag::Code::E0713, "p.bump(x)".to_string())]);
}

/// `sample_tick()` (§11.4, S-567 K6) takes the clock of the place it is used
/// at: the tick beside it, the input it is passed to, in the table of the
/// expressions too; a `let` of it alone is the `sample` of the body (S-1180
/// (1)), and the output of it alone the clock the body writes the output at.
#[test]
fn sample_tick_takes_the_clock_of_its_place() {
    let src = "flow hold4(g: U32 at (sample / 4)) -> U32 at sample {\n  g at sample\n}\n\
               pub flow f(x: F32 at sample, lf: F32 at (sample / 4)) -> F32 at sample {\n  let t = sample_tick()\n  let u = lf + F32.from(sample_tick() + 1)\n  let v = hold4~(sample_tick() * 2)\n  x * F32.from(t + v) + (u at sample)\n}\n\
               pub flow o(lf: F32 at (sample / 4)) -> U32 at (sample / 4) {\n  sample_tick()\n}\n";
    let f = walk_of(src, "f");
    assert!(f.complete, "{:?}", f.walked.diag);
    assert_eq!((f.let_("t"), f.let_("u")), (S, Clock::Tick(Ratio(-2))));
    let l4 = Clock::Tick(Ratio(-2));
    assert_eq!((f.expr("sample_tick() + 1"), f.expr("sample_tick() * 2")), (l4, l4));
    let port =
        f.a.plan(crate::FlowId::decl(f.flow)).unwrap().derived_port.map(|s| &src[s.start as usize..s.end as usize]);
    assert_eq!(port, Some("lf: F32 at (sample / 4)"), "a port of a derived clock");
    let o = walk_of(src, "o");
    assert!(o.complete, "{:?}", o.walked.diag);
    let out = o.a.plan(crate::FlowId::decl(o.flow)).unwrap().output.expect("the output");
    assert_eq!(o.walked.info.exprs[&out], Clock::Tick(Ratio(-2)));
}

/// §18.1: the candidate of an event given to a `param` input (§11.11) edits
/// the flow called, so one of another package has none.
#[test]
fn an_event_to_a_param_input_of_another_package_has_no_candidate() {
    let held = "pub flow held(p: U32 at param) -> U32 at sample {\n  p\n}\n";
    let caller = "pub flow f(m: U32 at event) -> U32 at sample {\n  held~(m)\n}\n";
    let candidates = |a: Analysis| {
        let [d] = &a.diagnostics[..] else { panic!("{:?}", a.diagnostics) };
        assert_eq!(d.code, onsa_diag::Code::E0815);
        d.fixes.len()
    };
    let main = format!("use d.m.{{held}}\n\n{caller}");
    let d = crate::tests::pkg_at("d", 10, &[("m", held)], vec![crate::tests::std_package()]);
    let deps = vec![std::sync::Arc::new(d), crate::tests::std_package()];
    let user = crate::tests::pkg_at("t", 20, &[("main", &main)], deps);
    assert_eq!(candidates(crate::analyze(&user)), 0);
    assert_eq!(candidates(check(&format!("{held}\n{caller}"))), 1);
}

/// The edges of the walk that `to` reads, by the name of the local read
/// (`from`) and whether it is read a tick later.
fn reads_of(f: &Found, to: crate::flow::Vertex) -> Vec<(String, bool)> {
    let locals = &f.a.plan(crate::FlowId::decl(f.flow)).unwrap().body.locals;
    let named = |v: crate::flow::Vertex| match v {
        crate::flow::Vertex::Local(l) => locals[l.0 as usize].name.clone(),
        other => format!("{other:?}"),
    };
    f.walked.edges.iter().filter(|e| e.to == to).map(|e| (named(e.from), e.lookback)).collect()
}

/// W7-15 U3 (5), §11.4 and §18.1: only a node that was recorded reads its
/// first argument a tick later. A delay of a type that has no `Default` and
/// no `init` is an E0816 and has no node (the plan of the flow is none), so
/// what its first argument reads is read by the reader around it as it
/// reads it, and the reader's own look-back is kept for what that reader
/// reads after the delay.
#[test]
fn a_delay_that_is_no_node_leaves_the_look_back_of_the_reader_around_it() {
    use crate::flow::{NodeId, Vertex};
    let head = "pub rt fn pick(c: Char) -> F32 {\n  if c == 'a' { 1.0 } else { 0.0 }\n}\n";
    let flow = |a: &str| {
        format!(
            "{head}pub flow f(x: F32 at sample) -> F32 at sample {{\n  let v: Char = if x > 0.0 {{ 'a' }} else {{ 'b' }}\n  let a = {a}\n  a\n}}\n"
        )
    };
    // The reader is a `let` that is no look-back: `v` is read at once.
    let f = walk_of(&flow("pick(prev~(v))"), "f");
    assert_eq!(f.code(), Some(onsa_diag::Code::E0816), "{:?}", f.walked.diag);
    assert!(f.walked.recorded.is_empty(), "the delay has no node");
    assert_eq!(reads_of(&f, Vertex::Let(1)), [("v".to_string(), false)]);
    // The reader is a delay (a node) that holds the failed one in its first
    // argument: what it reads after the failed delay is read a tick later, as `v` is.
    let f = walk_of(&flow("prev~(pick(prev~(v)) + x)"), "f");
    assert_eq!(f.code(), Some(onsa_diag::Code::E0816), "{:?}", f.walked.diag);
    assert_eq!(f.walked.recorded.len(), 1, "the outer delay only");
    assert_eq!(reads_of(&f, Vertex::Node(NodeId(0))), [("v".to_string(), true), ("x".to_string(), true)]);
}

/// R-644 (§11.3, §11.9). The note gives the instance's clock, even for a derived input.
#[test]
fn instance_clock_note_only_for_a_rebased_input() {
    let src = "use std.dsp.cut_down16
flow pass(v: F32 at sample) -> F32 at sample { v }
flow slow(v: F32 at (sample / 2)) -> F32 at sample { v at sample }
flow listen(v: F32 at event) -> F32 at sample { v at sample }
pub flow down_case(x: F32 at sample) -> F32 at sample { cut_down16~(x).down~(16) at sample }
pub flow up_case(y: F32 at sample) -> F32 at sample {
  let fast = pass~(y).up~(2)
  y
}
pub flow chain(z: F32 at sample) -> F32 at sample { slow~(z).down~(8).up~(2) at sample }
pub flow plain(w: F32 at sample) -> F32 at sample { slow~(w) }
pub flow unchanged(p: F32 at sample) -> F32 at sample { slow~(p).up~(2).down~(2) }
pub flow events(q: F32 at sample) -> F32 at sample { listen~(q).down~(2) at sample }";
    let a = check(src);
    let ds = &a.diagnostics;
    assert_eq!(ds.len(), 6, "{ds:?}");
    for (d, arg) in ds.iter().zip(["x", "y", "z", "w", "p", "q"]) {
        assert_eq!(d.code, onsa_diag::Code::E0815, "{d:?}");
        assert_eq!(d.span.text_in(src), arg);
    }
    for (d, (mods, name, clock)) in ds.iter().zip([
        (".down~(16)", "cut_down16", "sample / 16"),
        (".up~(2)", "pass", "sample * 2"),
        (".down~(8).up~(2)", "slow", "sample / 4"),
    ]) {
        let [note] = &d.notes[..] else { panic!("{d:?}") };
        assert_eq!(note.span.unwrap().text_in(src), mods);
        assert_eq!(note.message, format!("`{mods}` runs `{name}` at `{clock}` (§11.9)"));
    }
    assert!(ds[2].message.contains("is at `sample / 8`"));
    assert!(ds[3].notes.is_empty() && ds[4].notes.is_empty());
    assert!(matches!(&ds[5].notes[..], [rule] if rule.span.is_none()));
}

/// §11.5: one E0815 of a branch per call, the first of the rules 1, 2 and 3
/// in their order, decided at the end of its chain, not by the order of
/// diagnostics at one place: an event from outside before a slow port, the
/// first event received (an argument before a `.reset_if~`), a slow port
/// before the clock its events would give the branch.
#[test]
fn a_call_in_a_branch_has_one_e0815_of_the_first_rule_it_meets() {
    let head = "flow acc(e: U32 at event) -> U32 at sample {\n  let n = prev~(^n) + e\n  n\n}\n\
                flow hit(a: U32 at event, b: U32 at event) -> U32 at sample {\n  acc~(a).reset_if~(b != 0)\n}\n\
                flow slowdet(v: U32 at (sample / 4)) -> U32 at event {\n  if v != 0 { Some(v) } else { None }\n}\n";
    let flows = [
        (
            "if gate { acc~(m).down~(4) at sample } else { 0 }",
            "acc~(m).down~(4)",
            "from outside it, at the event clock of `m`",
        ),
        ("if gate { hit~(m, n) } else { 0 }", "hit~(m, n)", "at the event clock of `m`"),
        ("if gate { acc~(n).reset_if~(m != 0) } else { 0 }", "acc~(n).reset_if~(m != 0)", "at the event clock of `n`"),
        ("(if k { slowdet~(p) } else { 0 }) at sample", "slowdet~(p)", "at `sample / 4`"),
    ];
    for (body, at, says) in flows {
        let src = format!(
            "{head}pub flow f(gate: Bool at sample, k: Bool at param, p: U32 at param, m: U32 at event, n: U32 at event) -> U32 at sample {{\n  {body}\n}}\n"
        );
        let a = check(&src);
        let [d] = &a.diagnostics[..] else { panic!("one diagnostic expected: {:?}\n{src}", a.diagnostics) };
        assert_eq!((d.code, d.span.text_in(&src)), (onsa_diag::Code::E0815, at), "{body}");
        assert!(d.message.contains(says), "{body}: {}", d.message);
    }
}

/// §11.5: the clock of a binding of an arm read by a part in the arm is the
/// fastest of what chooses the arm and the branches around it, not the
/// branches in the arm; a part around the `match` reads the value of the
/// `match`. The note of its E0815 is at what made it faster. In a condition
/// of `.when~` too. Events alone have no fastest clock (S-1566).
#[test]
fn a_part_reads_a_binding_of_its_arm_at_the_fastest_clock_of_its_choice() {
    let head = "flow add(x: U32 at sample, g: U32 at param) -> U32 at sample {\n  let y = x + prev~(^y)\n  y + g\n}\n\
                flow lp(x: U32 at sample) -> U32 at sample {\n  let y = x + prev~(^y)\n  y\n}\n\
                flow count() -> U32 at sample {\n  let n = prev~(^n) + 1\n  n\n}\n";
    let flow = |body: &str| {
        format!(
            "{head}pub flow f(x: U32 at sample, gate: Bool at sample, o: Option[U32] at param, b: Bool at event, m: U32 at event) -> U32 at sample {{\n  {body}\n}}\n"
        )
    };
    let src = flow("if gate { match o { Some(v) => add~(x, v), None => x } } else { x }");
    let a = check(&src);
    let [d] = &a.diagnostics[..] else { panic!("{:?}", a.diagnostics) };
    assert_eq!((d.code, d.span.text_in(&src)), (onsa_diag::Code::E0815, "v"));
    let notes: Vec<&str> = d.notes.iter().filter_map(|n| Some(n.span?.text_in(&src))).collect();
    assert_eq!(notes, ["gate"]);
    assert!(reported(&flow("match o { Some(v) => if gate { add~(x, v) } else { x }, None => x }")).is_empty());
    assert!(reported(&flow("add~(x, match o { Some(v) => v, None => 0 })")).is_empty());
    let f = walk_of(&flow("if gate { match o { Some(v) => count~().when~(v != 0), None => 0 } } else { 0 }"), "f");
    assert_eq!((f.expr("v"), f.local("v")), (S, Clock::Param));
    let src = flow("match m { v if b => lp~(v), _ => 0 }");
    assert_eq!(reported(&src), [(onsa_diag::Code::E0815, "v".to_string())]);
}

/// R-679, S-1558 (§11.3): a `match` with no `~` joins its guards with its
/// scrutinee with no report: a guard of a name of another event passes, a
/// computed one is refused at the guard.
#[test]
fn a_guard_of_another_event_is_no_clash_of_the_match() {
    let flow = |body: &str| {
        format!(
            "flow acc(e: U32 at event) -> U32 at sample {{\n  let n = prev~(^n) + e\n  n\n}}\n\
             pub flow f(m: U32 at event, n: U32 at event, b: Bool at event) -> U32 at sample {{\n  let a = acc~(m)\n  {body}\n}}\n"
        )
    };
    assert!(reported(&flow("match m { 0 if b => a, _ => 0 }")).is_empty());
    assert_eq!(
        reported(&flow("match m { 0 if n != 0 => a, _ => 0 }")),
        [(onsa_diag::Code::E0815, "n != 0".to_string())]
    );
}

/// S-1556: the E0815 of an event computed in an argument of a part in a
/// branch has the rule of the two fixes, which both hold; none of a part in
/// no branch nor of a value that reads a binding of an arm. A part in a
/// branch is in a field whatever chooses it (§11.5): no E0815.
#[test]
fn the_rule_of_two_fixes_is_of_a_part_in_a_branch() {
    let head = "flow sm(x: U32 at sample) -> U32 at sample {\n  let y = prev~(^y) + x\n  y\n}\n\
                flow count() -> U32 at sample {\n  let n = prev~(^n) + 1\n  n\n}\n\
                flow det(x: U32 at sample) -> U32 at event {\n  if x != 0 { Some(x) } else { None }\n}\n";
    let flows = [
        ("if gate { count~().when~(m != 0) } else { 999 }", Some("m != 0"), true),
        ("sm~(if gate { m + 1 } else { 0 })", Some("m + 1"), false),
        ("match k { 0 => 0, n => if gate { sm~(m + n) } else { 0 } }", Some("m + n"), false),
        ("if k != 0 { det~(x) at sample } else { 0 }", None, false),
        ("let e = det~(x)\n  let v = if k != 0 { e } else { 0 }\n  v at sample", None, false),
        // R-681: of the output of a call, or of no name to write `at` on, none; the fix by `at` holds where it is given.
        ("if gate { sm~(det~(x) + 1) } else { 0 }", Some("det~(x) + 1"), false),
        ("if gate { count~().when~(det~(x) != 0) } else { 0 }", Some("det~(x) != 0"), false),
        ("if gate { sm~(sample_tick() at (sample / 4)) } else { 0 }", Some("sample_tick()"), false),
        ("let e = det~(x)\n  if gate { sm~(e + 1) } else { 0 }", Some("e + 1"), true),
        ("let e = det~(x)\n  if gate { sm~((e at sample) + 1) } else { 0 }", None, false),
        ("let e = det~(x)\n  if gate { sm~(e + (k at param)) } else { 0 }", Some("e + (k at param)"), false),
        ("if gate { count~().when~((m at sample) != 0) } else { 999 }", None, false),
    ];
    for (body, at, rule) in flows {
        let src = format!(
            "{head}pub flow f(x: U32 at sample, gate: Bool at sample, k: U32 at param, m: U32 at event) -> U32 at sample {{\n  {body}\n}}\n"
        );
        let a = check(&src);
        let e0815 = a.diagnostics.iter().find(|d| d.code == onsa_diag::Code::E0815);
        assert_eq!(e0815.map(|d| d.span.text_in(&src)), at, "{body}: {:?}", a.diagnostics);
        let rules = e0815.map_or(0, |d| d.notes.iter().filter(|n| n.message.contains("the two fixes differ")).count());
        assert_eq!(rules, usize::from(rule), "{body}");
    }
}

/// An E0815 of a branch at `Check` alone in a loop of `let`s (the event
/// received, of a stage-2 cut) puts the `let` in error with the diagnostic,
/// with no internal error of the two stages.
#[test]
fn an_e0815_of_a_branch_in_a_loop_is_no_internal_error() {
    let head = "flow acc(e: U32 at event) -> U32 at sample {\n  let n = prev~(^n) + e\n  n\n}\n\
                flow det(x: U32 at sample) -> U32 at event {\n  if x != 0 { Some(x) } else { None }\n}\n";
    for (body, at) in [
        ("let y = prev~(^y) + (if gate { acc~(m) } else { 0 })\n  y", "acc~(m)"),
        ("let y = prev~(^y) + ((if k { det~(x) } else { 0 }) at sample)\n  y", "det~(x)"),
    ] {
        let src = format!(
            "{head}pub flow f(x: U32 at sample, gate: Bool at sample, k: Bool at param, m: U32 at event) -> U32 at sample {{\n  {body}\n}}\n"
        );
        assert_eq!(reported(&src), [(onsa_diag::Code::E0815, at.to_string())], "{body}");
    }
}

/// The parts in a branch this version lowers (§11.5, M11-10 U5–U8): the
/// outermost branch around chosen at a periodic tick, a constant, `init`,
/// `param` or an event (a choice that folds a constant too, S-1555,
/// U6b1: through `&&`, `!`, a name of a `let`, a guard), or two events.
#[test]
fn the_parts_in_a_branch_this_version_lowers() {
    let head = "const NEVER: Bool = false\n\
                flow lp(x: F32 at sample) -> F32 at sample {\n  prev~(x) + x\n}\n\
                flow det(x: F32 at sample) -> F32 at event {\n  if x > 0.0 { Some(x) } else { None }\n}\n\
                flow cnt(e: F32 at event) -> F32 at sample {\n  let c: F32 = prev~(^c) + e\n  c\n}\n";
    let flows = [
        "if c { lp~(x) } else { x }",
        "match n { 0 => lp~(x), 1 if c => lp~(x * 2.0), _ => x }",
        "if c { if k { lp~(x) } else { x } } else { x }",
        "let g = c && k\n  if g { lp~(x) } else { x }",
        "if c && x > 0.5 { lp~(x) } else { x }",
        "if c { lp~(x).when~(k).reset_if~(c) } else { x }",
        "if c { (par i in 0 ..< 2 { lp~(x) })[0] } else { x }",
        "if k { if c { lp~(x) } else { x } } else { x }",
        "match k { true => lp~(x), false if c => x, _ => lp~(x * 2.0) }",
        "if NEVER { lp~(x) } else { lp~(x * 2.0) }",
        "if NEVER { if k { lp~(x) } else { x } } else { x }",
        "if k { if NEVER { lp~(x) } else { x } } else { x }",
        "let g = k && NEVER\n  if g { lp~(x) } else { x }",
        "let v = if m > 0.0 { lp~(x) } else { x }\n  v at sample",
        "if c && NEVER { lp~(x) } else { x }",
        "if c { if !NEVER { lp~(x) } else { x } } else { x }",
        "let g = c && NEVER\n  let h = g || k\n  if h { lp~(x) } else { x }",
        "match n { 1 if NEVER => lp~(x), _ => x }",
        "let v = if c { det~(x) } else { 0.0 }\n  v at sample",
        "if c { lp~(x).up~(2).down~(2) } else { x }",
        "if c { lp~(x).reset_if~(r) } else { x }",
        "let t = m > 0.0\n  if c { lp~(x).when~(t) } else { x }",
        "let t = m > 0.0\n  if c { if t { lp~(x) } else { x } } else { x }",
        "if (NEVER at sample) && x > 0.0 { lp~(x) } else { x }",
        "if c { cnt~(det~(x)) } else { x }",
        "if a { 0.0 } else if b { lp~(x) } else { 1.0 }",
        "match a { true => 0.0, _ if b => lp~(x), _ => 1.0 }",
    ];
    for body in flows {
        let src = format!(
            "{head}pub flow f(x: F32 at sample, c: Bool at sample, k: Bool at param, n: I32 at sample, m: F32 at event, r: Bool at (sample / 4), a: Bool at event, b: Bool at event) -> F32 at sample {{\n  {body}\n}}\n"
        );
        let got = reported(&src);
        assert!(got.is_empty(), "{body}: {got:?}");
    }
}

/// The branch counts its callee's slower stages, including those in its
/// callees, chains and replicas, whatever the order of the flows (§11.5).
#[test]
fn a_part_in_a_branch_sees_through_its_callees_in_either_order() {
    use crate::clock::ClockStage;
    use crate::flow::{FieldOf, NodeId, Op, Out, Part};
    let base = "flow acc(x: F32 at sample) -> F32 at sample {\n  let y = x + prev~(^y)\n  y\n}\n\
                flow sl(x: F32 at sample) -> F32 at sample {\n  let k = prev~(^k at (sample / 4)) + 1.0\n  x + (k at sample)\n}\n\
                flow det(x: F32 at sample) -> U32 at event {\n  if x > 1.0 { Some(1) } else { None }\n}\n\
                flow cnt(e: U32 at event) -> U32 at sample {\n  let c: U32 = prev~(^c) + e\n  c\n}\n\
                flow ev(x: F32 at sample) -> F32 at sample {\n  x + F32.from(cnt~(det~(x)))\n}\n";
    let callees = [
        ("acc~(x)", false),
        ("sl~(x)", true),
        ("acc~(x).up~(2).down~(2)", true),
        ("let k: F32 = prev~(^k at (sample / 4)) + 1.0\n  acc~(x).reset_if~(k > 2.0)", true),
        ("let e = det~(x)\n  x + F32.from(cnt~(e))", false),
        ("ev~(x)", false),
        ("let ys = par i in 0 ..< 2 { sl~(x) }\n  ys[0]", true),
    ];
    let g = "pub flow g(x: F32 at sample, a: Bool at sample) -> F32 at sample {\n  if a { ud~(x) } else { x }\n}\n";
    for (body, want) in callees {
        let ud = format!("flow ud(x: F32 at sample) -> F32 at sample {{\n  {body}\n}}\n");
        for src in [format!("{base}{ud}{g}"), format!("{g}{ud}{base}")] {
            let a = check(&src);
            assert!(a.diagnostics.is_empty(), "{src}: {:?}", a.diagnostics);
            let f = a.plan(crate::FlowId::decl(crate::tests::own_def(&a, "g"))).unwrap();
            let counted = f.field_at(FieldOf::Node(NodeId(0), Part::Count(0)));
            assert_eq!(counted.is_some(), want, "{src}");
            assert!(f.field_at(FieldOf::Node(NodeId(0), Part::Held(0))).is_none());
            if !want {
                assert_eq!(
                    f.nodes[0].entry(ClockStage::SAMPLE).unwrap().ops,
                    [Op::Run { body: ClockStage::SAMPLE, out: Out::Value }]
                );
            }
        }
    }
}

/// An unticked ring beside a part with slow stages is still E0815 (§11.11),
/// even with a specialized argument beside it.
#[test]
fn a_slow_callee_in_a_branch_does_not_hide_an_unticked_ring() {
    let src = "flow fwd(m: U32 at event) -> U32 at event { Some(m) }\n\
               flow sl(x: U32 at sample) -> U32 at sample {\n  let k = prev~(^k at (sample / 4)) + 1\n  x + (k at sample)\n}\n\
               flow add(x: U32 at sample, k: U32 at param) -> U32 at sample {\n  let y = x + k + prev~(^y)\n  y\n}\n\
               pub flow top(x: U32 at sample, c: Bool at sample) -> U32 at sample {\n  let a: U32 = fwd~(prev~(^a, 5))\n  let b = add~(x, 1)\n  let p = if c { sl~(x) } else { 0 }\n  (a at sample) + b + p\n}\n";
    assert_eq!(reported(src), [(onsa_diag::Code::E0815, "prev~(^a, 5)".to_string())]);
}

/// An argument a part in a branch chosen at `sample` reads at `init` or
/// `param` is under no condition of the branch (§11.5): its constant parts
/// are evaluated at compile time (the E0419 of `1 / ZERO`), of no condition;
/// a condition in the argument is kept, as one decided by then around the
/// branch would be (S-1546).
#[test]
fn an_argument_of_a_part_at_param_is_under_the_conditions_decided_by_then() {
    use crate::flow::Cond;
    let head = "const ZERO: I32 = 0\n\
                flow add(x: F32 at sample, g: I32 at param) -> F32 at sample {\n  let y = x + prev~(^y)\n  y + F32.from(g)\n}\n";
    let flows = [
        ("if c { add~(x, 1 / ZERO) } else { x }", Cond::None),
        ("if c { add~(x, if k { 1 / ZERO } else { 0 }) } else { x }", Cond::Param),
        ("if c { if k { add~(x, 1 / ZERO) } else { x } } else { x }", Cond::None),
        ("let y = if c { 1 / ZERO } else { 0 }\n  x + F32.from(y)", Cond::Late),
    ];
    for (body, want) in flows {
        let src = format!(
            "{head}pub flow f(x: F32 at sample, c: Bool at sample, k: Bool at param) -> F32 at sample {{\n  {body}\n}}\n"
        );
        let f = walk_of(&src, "f");
        assert!(f.complete, "{body}: {:?}", f.walked.diag);
        let konsts = &f.a.plan(crate::FlowId::decl(f.flow)).unwrap().konsts;
        let text = |e: onsa_syntax::ast::ExprId| {
            let s = f.ast.expr(e).span;
            &src[s.start as usize..s.end as usize]
        };
        let got: Vec<Cond> = konsts.iter().filter(|k| text(k.expr) == "1 / ZERO").map(|k| k.cond).collect();
        assert_eq!(got, [want], "{body}");
    }
}

type Visits = Vec<(super::Mode, onsa_syntax::ast::ExprId)>;

thread_local! {
    static VISITS: std::cell::RefCell<Option<Visits>> = const { std::cell::RefCell::new(None) };
}

pub(super) fn visit(mode: super::Mode, e: onsa_syntax::ast::ExprId) {
    VISITS.with_borrow_mut(|v| {
        if let Some(v) = v {
            v.push((mode, e));
        }
    });
}

mod nested {
    use super::super::*;
    use super::{VISITS, Visits};
    use crate::names::body::ModifierCall;
    use crate::tests::{check, own_def};
    use onsa_syntax::ast::ItemKind;

    const HEAD: &str = "pub flow f(x: U32 at sample, p: U32 at param, m: U32 at event) -> U32 at sample";

    /// Supply the locals of these single-name, no-shadowing trees directly:
    /// exercise the clock walk independently of name and type checking.
    fn nested(text: &str) -> (Walked, FlowInfo, Visits) {
        nested_at(HEAD, text)
    }

    fn nested_at(head: &str, text: &str) -> (Walked, FlowInfo, Visits) {
        let mut a = check(&format!("{head} {{ x +% p +% (m at sample) }}"));
        assert!(a.diagnostics.is_empty(), "{:?}", a.diagnostics);
        let id = own_def(&a, "f");
        let plan = a.plan(FlowId::decl(id)).unwrap();
        let mut body = BodyInfo { locals: plan.body.locals.clone(), ..Default::default() };
        let mut cx = FlowCx { inputs: plan.inputs.clone(), ..Default::default() };
        let src = format!("{head} {{\n{text}\n}}");
        let module = crate::tests::module(&src);
        let ast = &module.parsed.ast;
        let ItemKind::Flow(f) = &ast.item(ast.root[0]).kind else { panic!() };
        let ExprKind::Block(b) = &ast.expr(f.body).kind else { panic!() };
        let crate::def::DefKind::Flow(decl) = &mut a.defs[id.0 as usize].kind else { panic!() };
        decl.body = f.body;
        cx.register_lets(ast, f.body);
        cx.output = b.tail;
        let names = a.names.get_mut(&id).unwrap();
        let ty = body.locals[0].ty;
        let mut bind = |name: &str, origin: Origin| {
            let id = LocalId(body.locals.len() as u32);
            let mut local = body.locals[0].clone();
            local.name = name.to_owned();
            body.locals.push(local);
            let mut binding = names.bindings[0].clone();
            binding.origin = origin;
            binding.name = name.to_owned();
            names.bindings.push(binding);
            id
        };
        for (k, p) in cx.pending.iter_mut().enumerate() {
            if let Some(name) = &p.name {
                let l = bind(name, Origin::Let(p.stmt));
                cx.let_of_local.insert(l, k);
                body.pat_locals.insert(p.pat, l);
                p.locals.push(l);
            }
        }
        for (index, expr) in ast.exprs.iter().enumerate() {
            let e = ExprId(index as u32);
            body.expr_types.insert(e, ty);
            match &expr.kind {
                ExprKind::At { .. } => {
                    cx.at_clocks.insert(e, Clock::SAMPLE);
                }
                ExprKind::Par { var, .. } => {
                    let l = bind(&var.name, Origin::Par(e));
                    cx.pars.insert(e, (l, 0, 2, RangeEnd::Excluded));
                }
                ExprKind::Match { scrutinee, arms, .. } => {
                    let pat = arms[0].pat;
                    let PatKind::Bind(n) = &ast.pat(pat).kind else { panic!() };
                    let l = bind(&n.name, Origin::Arm { scrutinee: *scrutinee, arm: 0 });
                    body.pat_locals.insert(pat, l);
                }
                ExprKind::Call { callee, args, .. } if matches!(ast.expr(*callee).kind, ExprKind::Field { .. }) => {
                    let ExprKind::Field { base: head, ref name } = ast.expr(*callee).kind else { unreachable!() };
                    let modifier = crate::flow_names::Modifier::When;
                    let name = name.span;
                    names.modifiers.insert(e, ModifierCall { modifier, receiver: head, head, name });
                    let plan =
                        PlanModifier { modifier, ratio: None, cond: Some(args[0].expr), name, reset: None, port: None };
                    let mods = vec![ChainModifier { call: e, receiver: head, plan }];
                    cx.chains.insert(head, ModifierChain { ratio: Some(Ratio(0)), size: 0, mods });
                }
                ExprKind::Call { args, .. } => {
                    cx.calls.push(NodeCall {
                        expr: e,
                        kind: if args.len() == 3 { NodeKind::Instance(id) } else { NodeKind::Delay(Delay::Prev, None) },
                        args: args.iter().map(|a| a.expr).collect(),
                        init_expr: None,
                        ty,
                    });
                }
                _ => {}
            }
        }
        for (index, expr) in ast.exprs.iter().enumerate() {
            let name = match &expr.kind {
                ExprKind::Path(path) => &path.segments[0].name,
                ExprKind::Feedback(id) => &id.name,
                _ => continue,
            };
            if name != Delay::Prev.name() && name != "g" {
                let l = body.locals.iter().position(|l| l.name == *name).unwrap();
                body.targets.insert(ExprId(index as u32), Target::Local(LocalId(l as u32)));
            }
        }
        let error = a.types.error();
        VISITS.set(Some(Vec::new()));
        cx.uses = lets::Uses::new(ast, &body, names, &cx);
        let w = walk(&a, &[], (ast, &src), id, &body, &cx, error);
        let visits = VISITS.take().unwrap();
        if w.diag.is_none() {
            w.post_check(&cx, ast);
        }
        let mut info = FlowInfo {
            decl: Arc::new(FlowBody { body, scopes: cx.scopes, ..Default::default() }),
            clocks: w.info.clone(),
            ..Default::default()
        };
        info.set_lets(cx.pending.iter().zip(&w.checked).map(|(p, &clock)| FlowLet {
            block: p.block,
            stmt: p.stmt,
            parent: p.parent,
            pat: p.pat,
            locals: p.locals.clone(),
            name: p.name.clone(),
            ty,
            clock,
            stage: clock,
            init: p.init,
            span: p.span,
            state: false,
            mem: None,
        }));
        let inputs = special::Inputs {
            nodes: cx.calls.iter().map(|c| (c.expr, None)).collect(),
            sample_rate: HashSet::default(),
            sample_tick: HashSet::default(),
        };
        stages::of_walk(&mut info, ast, &inputs);
        (w, info, visits)
    }

    #[test]
    fn children_finish_before_their_parent_and_siblings_in_order() {
        let (w, info, _) = nested(
            "let a = {
  let b = p at sample
  let c = b
  let _ = x
  c
}
{
  let v = a
  v
}",
        );
        assert!(w.diag.is_none(), "{:?}", w.diag);
        let order = lets::value_order(info.all_lets().iter().map(|l| l.parent));
        assert_eq!(order, [1, 2, 3, 0, 4]);
        assert_eq!(w.lets, [Clock::SAMPLE; 5]);
        let stages: Vec<_> = info.all_lets().iter().map(|l| l.stage).collect();
        use Clock::Param;
        assert_eq!(stages, [Param, Param, Param, Clock::SAMPLE, Param]);
        let readers: Vec<_> = w.edges.iter().map(|e| e.to).collect();
        use Vertex::{Let, Output};
        assert_eq!(readers, [Let(1), Let(2), Let(3), Let(0), Let(4), Output]);
    }

    #[test]
    fn an_arm_reads_one_shared_scrutinee_and_the_index_is_constant() {
        let (w, _, visits) = nested(
            "let a = match p +% 1 {
  v => {
    let b = v +% v
    let c = v +% b
    c
  },
}
let d = par i in 0..<2 {
  let j = i
  let _ = x
  j
}
a +% d[0]",
        );
        assert!(w.diag.is_none(), "{:?}", w.diag);
        use Clock::{Const, Param};
        assert_eq!(w.lets, [Param, Param, Param, Const, Const, Clock::SAMPLE]);
        for mode in [Mode::Deps, Mode::Solve, Mode::Check] {
            let mut seen = HashSet::default();
            for &(m, e) in &visits {
                if m == mode {
                    assert!(seen.insert(e), "{mode:?} twice at {e:?}");
                }
            }
        }
    }

    #[test]
    fn a_default_with_statements_stays_at_the_event_default_diagnostic() {
        for value in [
            "{\nlet q = 1.0\nq\n}",
            "{\nlet q = 1.0 at sample\nq\n}",
            "if true {\nlet q = 1.0\nq\n} else { 0.0 }",
            "match true { _ => {\nlet q = 1.0\nq\n}, }",
        ] {
            let a =
                check(&format!("pub flow f(x: F32 at event) -> F32 at sample {{\nlet y default {value} = x\ny\n}}"));
            let [d] = &a.diagnostics[..] else { panic!("{:?}", a.diagnostics) };
            assert_eq!(d.code, Code::E0200);
        }
    }

    #[test]
    fn a_default_does_not_block_the_stages_of_later_statements() {
        let (w, _, _) = nested(
            "let a default {\nlet q = 1\nq\n} = m\nlet b = p at sample\nprev~(x +% (a at sample)).when~(b != 0)",
        );
        assert!(w.diag.is_none(), "{:?}", w.diag);
        assert!(w.nodes[0].ports.is_empty());
    }

    fn only_read(info: &FlowInfo, name: &str) -> ExprId {
        let b = &info.decl.body;
        let mut reads = b.targets.iter().filter_map(|(&e, t)| match t {
            Target::Local(l) if b.locals[l.0 as usize].name == name => Some(e),
            _ => None,
        });
        let e = reads.next().unwrap();
        assert!(reads.next().is_none());
        e
    }

    #[test]
    fn a_part_reads_the_arm_at_the_choice_clock_through_inner_lets() {
        let head = HEAD.replace("at event", "at param");
        for (text, clock) in [
            ("match p { v if x > 0 => g(v, p, m), }", Clock::SAMPLE),
            ("match p { v if x > 0 => g({\nlet t = v\nt\n}, p, m), }", Clock::SAMPLE),
            ("match p { v if x > 0 => {\nlet t = v\nlet u = t\ng(u, p, m)\n}, }", Clock::SAMPLE),
            ("match p { v if x > 0 => {\nlet t = v\ng(x, p, m).when~(t > 0)\n}, }", Clock::SAMPLE),
            ("if x > 0 { match p { v => g({\nlet t = v\nt\n}, p, m), } } else { x }", Clock::SAMPLE),
            // An unused statement is not part of the argument's value.
            ("match p { v if x > 0 => g({\nlet t = v\np\n}, p, m), }", Clock::Param),
            // An inner branch does not choose the outer arm.
            ("match p { v => if x > 0 { g({\nlet t = v\nt\n}, p, m) } else { x }, }", Clock::Param),
            // The argument is outside the arm, even when its value reads the binding.
            ("if x > 0 {\nlet t = match p { v => v, }\ng(x, t, m)\n} else { x }", Clock::Param),
            ("if x > 0 {\nlet t = match p { v if v > 0 => p, _ => p }\ng(x, t, m)\n} else { x }", Clock::Param),
        ] {
            let (w, info, _) = nested_at(&head, text);
            assert!(w.diag.is_none(), "{:?}", w.diag);
            assert_eq!(w.info.exprs[&only_read(&info, "v")], clock, "{text}");
            assert_eq!(w.lets, vec![clock; info.all_lets().len()], "{text}");
            assert_eq!(w.lets, w.checked);
        }
    }

    #[test]
    fn the_loop_recomputes_its_shared_scrutinee_once_after_solving() {
        let (w, info, visits) = nested("let a = prev~(match ^a +% p { v => {\nlet t = v\nt\n}, })\na");
        assert!(w.diag.is_none(), "{:?}", w.diag);
        assert_eq!(w.lets, [Clock::SAMPLE; 2]);
        // Only the scrutinee reads p. It is visited once in each pass.
        let p = only_read(&info, "p");
        let modes: Vec<_> = visits.iter().filter_map(|&(m, e)| (e == p).then_some(m)).collect();
        assert_eq!(modes, [Mode::Deps, Mode::Solve, Mode::Solve, Mode::Check]);
    }

    #[test]
    fn the_shared_scrutinee_keeps_the_bottom_read_for_the_delay() {
        // A delay in the arm is rejected at Check. At Solve its first
        // argument reads the cached Param plus bottom, so it cannot yet fail.
        let (w, _, _) = nested("let a = match ^a +% p { v => {\nlet t = prev~(v)\nt\n}, }\na");
        assert_eq!(w.diag.unwrap().code, Code::E0811);
        assert_eq!(w.lets, [Clock::SAMPLE; 2]);
    }

    #[test]
    fn a_cut_does_not_hide_the_source_of_a_nested_arm_binding() {
        let (w, _, _) = nested(
            "let a = (match p {
  u => match u {
    v => {
      let b = v
      b
    },
  },
}) at sample
a",
        );
        assert!(w.diag.is_none(), "{:?}", w.diag);
        assert_eq!(w.lets, [Clock::SAMPLE, Clock::Param]);
    }

    #[test]
    fn a_delay_keeps_lookback_across_statements_and_restores_its_reader() {
        let (w, _, _) = nested(
            "let y = prev~({
  let v = x
  v
})
y",
        );
        assert!(w.diag.is_none(), "{:?}", w.diag);
        let reads: Vec<_> = w.edges.iter().map(|e| (e.to, e.lookback)).collect();
        assert_eq!(reads, [(Vertex::Let(1), true), (Vertex::Node(NodeId(0)), true), (Vertex::Output, false)]);
    }

    #[test]
    fn a_branch_still_forbids_a_delay_and_mix_follows_a_child_through_its_parent() {
        let (w, _, _) = nested(
            "if true {
  let a = prev~(x)
  a
} else { x }",
        );
        assert_eq!(w.diag.unwrap().code, Code::E0811);
        let (w, _, _) = nested(
            "let a = {
  let b = m +% x
  b
}
prev~(a)",
        );
        assert_eq!(w.diag.unwrap().code, Code::E0815);
    }

    #[test]
    fn a_modifier_reads_the_completed_siblings_before_the_parent() {
        let (w, _, _) = nested(
            "let outer = {
  let a = p at sample
  let b = a
  let y = prev~(x).when~(b != 0)
  let z = prev~(x).when~(x != 0)
  y +% z
}
outer",
        );
        assert!(w.diag.is_none(), "{:?}", w.diag);
        assert!(w.nodes[0].ports.is_empty());
        assert_eq!(w.nodes[1].ports, [(0, Ratio(0))]);
        assert_eq!(w.recorded[0].owner, Owner::Let(3));
        assert_eq!(w.recorded[1].owner, Owner::Let(4));
    }

    #[test]
    fn visits_grow_linearly_with_nested_initializers() {
        onsa_diag::stack::run(|| {
            for depth in [1, 8, 32, 64] {
                let mut value = "p".to_owned();
                for k in 0..depth {
                    value = format!("{{\nlet n{k} = {value}\nn{k}\n}}");
                }
                let (w, _, visits) = nested(&format!("let y = {value}\ny"));
                assert!(w.diag.is_none(), "{:?}", w.diag);
                assert_eq!(w.lets, vec![Clock::Param; depth + 1]);
                for mode in [Mode::Deps, Mode::Solve, Mode::Check] {
                    let count = visits.iter().filter(|(m, _)| *m == mode).count();
                    assert_eq!(count, 2 * depth + 1 + usize::from(mode == Mode::Check), "{mode:?} at {depth}");
                }
            }
        });
    }
}

#[test]
fn event_loop_init_notes_explain_where_to_write_the_initial_value() {
    for (body, hint) in [
        ("let n default 0 = prev~(^n, 5) + e\nn", "remove the `init`"),
        ("let old = prev~(^a, 5)\nlet (a, b) = (old + e, e)\na + b", "before splitting"),
        ("let old = {\nlet k: U32 = 3\nprev~(^v, k)\n}\nlet v = old + e\nv", "visible at `let v`"),
        ("let old = prev~(^v, {\nlet k = 5\nk })\nlet v = old + e\nv", "annotate `let v`"),
        ("let old = prev~(^v, (1, 2))\nlet (p, q) = old\nlet v = (p + e, q)\nv.0", "annotate `let v`"),
    ] {
        let a = check(&format!("pub flow g(e: U32 at event default 0) -> U32 at sample {{\n{body}\n}}"));
        let [d] = &a.diagnostics[..] else { panic!("{:?}", a.diagnostics) };
        assert_eq!(d.code, onsa_diag::Code::E0020);
        assert!(d.fixes.is_empty(), "{d:?}");
        assert!(d.notes.iter().any(|n| n.message.contains(hint) && n.message.contains("`default`")), "{d:?}");
    }
}
