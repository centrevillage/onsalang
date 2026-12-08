//! The types stage of the mark `fn!` (S-1029, W8-21 U3): rule 4 of §8.1 in
//! [`Infer::fits`] and its order with rules 1 to 3 (S-1307), the type of an
//! anonymous function (§6.1), the join of `fn` and `fn!` at a type parameter
//! in both orders (§4.7), and the notes of the E0710 of rule 4 (§5.3).

use onsa_diag::{Code, Diagnostic, Stage};

use crate::Analysis;
use crate::infer::{Cause, Fit, Infer, Mismatch};
use crate::requirement::{KEEP_AS_FN, declare_capturing};
use crate::tests::{check, def};
use crate::ty::{Ty, TyId};

/// The types of the parameters of `f` declared in `src`, which has no error.
fn param_types(src: &str) -> (Analysis, Vec<TyId>) {
    let a = check(src);
    assert!(a.diagnostics.is_empty(), "{:?}", a.diagnostics);
    let ps = a.def(def(&a, "f")).as_fn().unwrap().params.iter().map(|p| p.ty).collect();
    (a, ps)
}

/// §8.1: `Directed`, a `fn` fits a `fn!` and a `fn!` a `fn` is rule 4
/// ([`Mismatch::Captures`]); `Equal` (inside another type) asks the same
/// mark; `Join` takes either. Rules 1, 2 and 3 are judged first, and a
/// value that breaks one of them and rule 4 is the E0401 alone; a
/// difference of the modes alone is judged before rule 4 (S-874, S-1307).
#[test]
fn rule_four_is_judged_last_of_the_function_types() {
    let src = "pub fn f(p0: fn(U32) -> U32, p1: fn!(U32) -> U32, p2: fn!(I32) -> U32, \
               p3: fn!(U32) -> U32 uses {Alloc}, p4: rt fn(U32) -> U32, p5: fn!(move U32) -> U32, \
               p6: rt fn!(U32) -> U32) {}\n";
    let (mut a, p) = param_types(src);
    let (t, mut inf) = (&mut a.types, Infer::default());
    let cause = Cause::At { span: onsa_diag::Span::new(onsa_diag::FileId(0), 0, 0), why: None };
    let (plain, bang) = (p[0], p[1]);
    let mut fit = |t: &mut crate::ty::Types, found, wanted, how| inf.fits(t, (found, wanted), how, &cause).err();
    let rows = [
        ("fn at fn!", plain, bang, Fit::Directed, None),
        ("fn! at fn!", bang, bang, Fit::Directed, None),
        ("fn! at fn", bang, plain, Fit::Directed, Some(Mismatch::Captures)),
        ("rt fn! at rt fn", p[6], p[4], Fit::Directed, Some(Mismatch::Captures)),
        ("rule 1 and 4", p[2], plain, Fit::Directed, Some(Mismatch::Types)),
        ("rule 2 and 4", p[3], plain, Fit::Directed, Some(Mismatch::Types)),
        ("rule 3 and 4", bang, p[4], Fit::Directed, Some(Mismatch::Types)),
        ("the modes and rule 4", p[5], plain, Fit::Directed, Some(Mismatch::Modes(vec![0]))),
        ("equal, fn and fn!", plain, bang, Fit::Equal, Some(Mismatch::Types)),
        ("equal, fn! and fn", bang, plain, Fit::Equal, Some(Mismatch::Types)),
        ("joined, fn! and fn", bang, plain, Fit::Join, None),
        ("joined, fn and fn!", plain, bang, Fit::Join, None),
    ];
    for (what, found, wanted, how, want) in rows {
        assert_eq!(fit(t, found, wanted, how), want, "{what}");
    }
    // Inside another type the marks are equal: a tuple of a `fn` is no tuple of a `fn!`.
    let (tp, tb) = (t.intern(Ty::Tuple(vec![plain])), t.intern(Ty::Tuple(vec![bang])));
    assert_eq!(fit(t, tp, tb, Fit::Directed), Some(Mismatch::Types));
    assert_eq!(fit(t, tb, tp, Fit::Directed), Some(Mismatch::Types));
}

/// Whether the type of the one anonymous function of the function
/// `subject` of `src` is `fn!`; none when its fit failed (not recorded).
fn closure_type(src: &str) -> (Analysis, Option<bool>) {
    let a = check(src);
    let body = &a.bodies[&def(&a, "subject")];
    let closures: Vec<_> = body.closure_rows.keys().copied().collect();
    let [closure] = closures[..] else { panic!("one closure: {src}") };
    let bang = body.expr_types.get(&closure).map(|&t| match a.types.get(t) {
        Ty::Fn(f) => f.may_capture,
        _ => panic!("a function type: {src}"),
    });
    (a, bang)
}

const TAKERS: &str = "pub fn take_fn(f: fn(U32) -> U32) -> U32 {\n  f.(1)\n}\n\
                      pub fn take_bang(f: fn!(U32) -> U32) -> U32 {\n  f.(1)\n}\n";

/// §6.1: an anonymous function takes the `fn` or `fn!` expected, and with
/// none expected (an `if` called at once, whose later branch takes no mark
/// of the earlier one, §4.7) it is `fn!` when it captures. One that
/// captures where a `fn` is expected is a `fn!` the fit rejects (rule 4).
#[test]
fn an_anonymous_function_is_marked_as_expected_or_by_its_captures() {
    let rows = [
        ("take_bang(fn(x: U32) -> U32 { x + 1 })", Some(true), None),
        ("take_bang(fn(x: U32) -> U32 { x + k })", Some(true), None),
        ("take_fn(fn(x: U32) -> U32 { x + 1 })", Some(false), None),
        ("take_fn(fn(x: U32) -> U32 { x + k })", None, Some(Code::E0710)),
        ("(fn(x: U32) -> U32 { x + k }).(1)", Some(true), None),
        ("(fn(x: U32) -> U32 { x + 1 }).(1)", Some(false), None),
        ("(if k > 0 { h } else { fn(x: U32) -> U32 { x + 1 } }).(1)", Some(false), None),
        ("(if k > 0 { fn(x: U32) -> U32 { x + 1 } } else { h }).(1)", Some(false), None),
        ("(if k > 0 { h } else { fn(x: U32) -> U32 { x + k } }).(1)", Some(true), None),
    ];
    for (call, bang, code) in rows {
        let src = format!("{TAKERS}pub fn subject(k: U32, h: fn!(U32) -> U32) -> U32 {{\n  {call}\n}}\n");
        let (a, found) = closure_type(&src);
        assert_eq!(found, bang, "{call}");
        let codes: Vec<(Code, Stage)> = a.diagnostics.iter().map(|d| (d.code, d.stage)).collect();
        assert_eq!(codes, code.map(|c| (c, Stage::Types)).into_iter().collect::<Vec<_>>(), "{call}");
    }
}

/// §4.7, §4.5: the join of a `fn` and a `fn!` passed to a type parameter is
/// `fn!` in either order, an E0710 of the types stage at the call (the
/// early return of [`Infer::join`] compares the marks too).
#[test]
fn the_join_at_a_type_parameter_is_bang_in_both_orders() {
    let head = "pub fn inc(x: U32) -> U32 {\n  x + 1\n}\npub fn id[T](x: T) -> T {\n  x\n}\n";
    for (first, second) in [("inc", "fn(x: U32) -> U32 { x + k }"), ("fn(x: U32) -> U32 { x + k }", "inc")] {
        for (a1, a2) in [(first, second), (second, first)] {
            let src = format!(
                "{head}pub fn subject(c: Bool, k: U32) -> U32 {{\n  let _ = id(if c {{ {a1} }} else {{ {a2} }})\n  1\n}}\n"
            );
            let a = check(&src);
            let found: Vec<(Code, Stage, u32)> =
                a.diagnostics.iter().map(|d| (d.code, d.stage, d.span.start)).collect();
            let at = src.find("id(").unwrap() as u32;
            assert_eq!(found, [(Code::E0710, Stage::Types, at)], "{a1} / {a2}");
        }
    }
    let src = format!(
        "{head}pub fn subject(c: Bool, g: fn!(U32) -> U32) -> U32 {{\n  let _ = id(if c {{ inc }} else {{ g }})\n  1\n}}\n"
    );
    assert_eq!(check(&src).diagnostics.iter().map(|d| d.code).collect::<Vec<_>>(), [Code::E0710]);
}

/// The one diagnostic of `call` in a function `subject` after `TAKERS` and
/// the declarations `more`.
fn one_error(more: &str, call: &str) -> (String, Diagnostic) {
    let src = format!(
        "{TAKERS}pub fn take_move(move f: fn(U32) -> U32) -> U32 {{\n  f.(1)\n}}\n{more}\
         pub fn subject(c: Bool, k: U32, g: fn!(U32) -> U32, h2: fn(fn(U32) -> U32) -> U32) -> U32 {{\n  {call}\n}}\n"
    );
    let a = check(&src);
    let [d] = &a.diagnostics[..] else { panic!("one diagnostic of {call}: {:?}", a.diagnostics) };
    assert_eq!((d.code, d.stage), (Code::E0710, Stage::Types), "{call}");
    (src, d.clone())
}

/// §5.3 (S-1029): the E0710 of rule 4 has the note that declares the
/// parameter `fn!(…)` when the parameter is declared a function type of the
/// default mode, at its declaration, through the tails of an `if` too;
/// of a function value called with `.(`, the words with no place; of a
/// type parameter (`pick`), of a `move` parameter and of a value in the
/// body of an anonymous function argument none of it, but of a
/// `fn!` value the note that a value kept is a `fn`, which an anonymous
/// function kept has not.
#[test]
fn the_note_of_rule_four_names_a_parameter_declared_a_function_type() {
    let pick = "pub fn inc(x: U32) -> U32 {\n  x + 1\n}\npub fn pick[T](a: T, b: T) -> T {\n  a\n}\n";
    let declare = declare_capturing(Some("f"), false);
    let declared_at = |src: &str| src.find("f: fn(U32)").unwrap() as u32;
    let tail = "take_fn(if c { g } else { fn(x: U32) -> U32 { x + 1 } })";
    for call in ["take_fn(fn(x: U32) -> U32 { x + k })", "take_fn(g)", tail] {
        let (src, d) = one_error("", call);
        let notes: Vec<(Option<u32>, &str)> =
            d.notes.iter().map(|n| (n.span.map(|s| s.start), &n.message[..])).collect();
        assert_eq!(notes, [(Some(declared_at(&src)), &declare[..])], "{call}");
    }
    let of_value = declare_capturing(None, false);
    let twice = "pub fn twice(h: fn() -> fn(U32) -> U32) -> U32 {\n  h.().(1)\n}\n";
    let rows: [(&str, &str, &[&str]); 7] = [
        ("", "h2.(fn(x: U32) -> U32 { x + k })", &[of_value.as_str()]),
        // In the body of an anonymous function argument, the expected type is not the argument's.
        (twice, "twice(fn() -> fn(U32) -> U32 { g })", &[KEEP_AS_FN]),
        ("", "h2.(g)", &[of_value.as_str()]),
        (pick, "take_fn(pick(inc, g))", &[KEEP_AS_FN]),
        ("", "take_move(fn(x: U32) -> U32 { x + k })", &[]),
        ("", "take_move(g)", &[KEEP_AS_FN]),
        ("", "{\n  let f: fn(U32) -> U32 = fn(x: U32) -> U32 { x + k }\n  f.(1)\n}", &[]),
    ];
    for (more, call, want) in rows {
        let (_, d) = one_error(more, call);
        let notes: Vec<&str> = d.notes.iter().map(|n| &n.message[..]).collect();
        assert_eq!(notes, want, "{call}");
        assert!(d.notes.iter().all(|n| n.span.is_none()), "{call}: a note with no place");
    }
}

/// The note of rule 4 writes the type the parameter is declared, `rt fn!(…)`
/// of an `rt fn` (§10), of an item and of a function value.
#[test]
fn the_note_of_rule_four_keeps_rt() {
    let take_rt = "pub fn take_rt(f: rt fn(U32) -> U32) -> U32 {\n  f.(1)\n}\n";
    let (src, d) = one_error(take_rt, "take_rt(fn(x: U32) -> U32 { x + k })");
    let at = src.find("f: rt fn").unwrap() as u32;
    let notes: Vec<(Option<u32>, &str)> = d.notes.iter().map(|n| (n.span.map(|s| s.start), &n.message[..])).collect();
    assert_eq!(notes, [(Some(at), &declare_capturing(Some("f"), true)[..])]);
    assert!(notes[0].1.contains("`rt fn!(…)`"), "{}", notes[0].1);
    let value = "{\n  let h: fn(rt fn(U32) -> U32) -> U32 = take_rt\n  h.(fn(x: U32) -> U32 { x + k })\n}";
    let (_, d) = one_error(take_rt, value);
    assert_eq!(d.notes.iter().map(|n| &n.message[..]).collect::<Vec<_>>(), [declare_capturing(None, true)]);
}

/// §4.1, §5.3: a `fn!` has no kind (as a `Span`), a `fn` is Copy; the
/// E0710 of a `fn!` written out of a default-mode argument has its own
/// words and the note that a value kept is a `fn`, and that of a type
/// argument decided a `fn!` does not show `?Escape` as a way out (S-1029).
#[test]
fn a_bang_has_no_kind_and_its_own_words() {
    use crate::kind::{Kind, kind_of};
    let (a, p) = param_types("pub fn f(a: fn!(U32) -> U32, b: fn(U32) -> U32) {}\n");
    assert_eq!([kind_of(&a, p[0]), kind_of(&a, p[1])], [None, Some(Kind::Copy)]);
    let kept = check("pub fn inc(x: U32) -> U32 {\n  x + 1\n}\npub fn f() -> fn!(U32) -> U32 {\n  inc\n}\n");
    let [d] = &kept.diagnostics[..] else { panic!("{:?}", kept.diagnostics) };
    assert!(d.code == Code::E0710 && d.message.contains("may capture"), "{}", d.message);
    assert_eq!(d.notes.iter().map(|n| &n.message[..]).collect::<Vec<_>>(), [KEEP_AS_FN]);
    let src = "pub fn id[T](x: T) -> T {\n  x\n}\npub fn f(g: fn!(U32) -> U32) -> U32 {\n  let _ = id(g)\n  1\n}\n";
    let inferred = check(src);
    let [d] = &inferred.diagnostics[..] else { panic!("{:?}", inferred.diagnostics) };
    let rule = d.notes.last().map_or("", |n| &n.message[..]);
    assert!(d.code == Code::E0710 && rule.contains("`fn!`") && rule.contains("`?Escape` or not"), "{rule}");
}

/// J4 of W8-21 (S-874, §8.1): where a `fn!` that differs in a mode alone is
/// expected, a variable of a plain `fn` is wrapped with `.(` (the wrapping
/// function captures it); one of a `fn!` or an `inout` parameter (which
/// cannot be captured, §5.3) and one where a `fn` is expected are named
/// alone, with no wrapping function.
#[test]
fn the_note_of_the_modes_wraps_a_variable_of_a_fn_where_a_bang_is_expected() {
    let head = "pub fn bang(f: fn!(move U32) -> U32) -> U32 {\n  f.(1)\n}\n\
                pub fn plain(f: fn(move U32) -> U32) -> U32 {\n  f.(1)\n}\n";
    let rows = [
        ("g: fn(U32) -> U32", "bang(g)", Some("fn(move x) { g.(x) }")),
        ("g: fn(U32) -> U32", "{\n  let l = g\n  bang(l)\n}", Some("fn(move x) { l.(x) }")),
        ("g: fn!(U32) -> U32", "bang(g)", None),
        ("inout g: fn(U32) -> U32", "bang(g)", None),
        ("g: fn(U32) -> U32", "plain(g)", None),
    ];
    for (param, call, wrap) in rows {
        let src = format!("{head}pub fn subject({param}) -> U32 {{\n  {call}\n}}\n");
        let a = check(&src);
        let [d] = &a.diagnostics[..] else { panic!("one diagnostic of {call}: {:?}", a.diagnostics) };
        assert_eq!(d.code, Code::E0401, "{call}");
        let note = d.notes.last().map_or("", |n| &n.message[..]);
        assert!(note.contains("the mode of the parameter 1 differs"), "{call}: {note}");
        match wrap {
            Some(w) => assert!(note.ends_with(&format!("; wrap it: `{w}`")), "{call}: {note}"),
            None => assert!(!note.contains("wrap"), "{call}: {note}"),
        }
    }
    // The wrapping function shown is taken where the `fn!` is expected.
    let fine = format!("{head}pub fn subject(g: fn(U32) -> U32) -> U32 {{\n  bang(fn(move x) {{ g.(x) }})\n}}\n");
    assert!(check(&fine).diagnostics.is_empty(), "{:?}", check(&fine).diagnostics);
}
