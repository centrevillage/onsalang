//! Unit tests for T3-13 (E0601) and of the effect rows (R-83 (2)).

use onsa_diag::{Bare, Code};

use crate::tests::{check, codes};

/// The text of `src` after the fix `k` of `d`.
fn fixed(src: &str, d: &onsa_diag::Diagnostic, k: usize) -> String {
    let edits: Vec<&onsa_diag::Edit> = d.fixes[k].edits().iter().collect();
    onsa_diag::apply_text(src, &edits).expect("the candidate applies")
}

/// S-82, S-783: the E0601 of a function that is not `rt` is at the first use
/// of `Alloc`, and its fix inserts the row into the signature.
#[test]
fn calling_an_alloc_fn_needs_alloc_in_the_row() {
    let src = "pub fn mk(n: U32) -> Buf[F32] uses {Alloc} { Buf.zeroed(n) }
pub fn bad() -> U32 {
  let n = 1
  mk(4).len() + n
}
";
    let a = check(src);
    assert_eq!(codes(&a), vec![Code::E0601]);
    let d = &a.diagnostics[0];
    assert_eq!(d.found.as_deref(), Some("mk(4)"));
    assert!(d.message.contains("calls `mk`") && d.message.contains("`bad`"), "{}", d.message);
    assert_eq!(d.fixes.len(), 1);
    assert!(fixed(src, d, 0).contains("pub fn bad() -> U32 uses {Alloc} {\n  let n"), "{}", fixed(src, d, 0));
}

#[test]
fn alloc_row_test_body_and_rt_are_fine_or_other_codes() {
    // With the row: fine.
    let a = check(
        "pub fn mk(n: U32) -> Buf[F32] uses {Alloc} { Buf.zeroed(n) }\npub fn ok() -> U32 uses {Alloc} { mk(4).len() }\n",
    );
    assert!(a.diagnostics.is_empty(), "{:?}", a.diagnostics);
    // A test body gets `Alloc` from the runner (D-08).
    let a =
        check("pub fn mk(n: U32) -> Buf[F32] uses {Alloc} { Buf.zeroed(n) }\ntest \"t\" { assert mk(4).len() == 4 }\n");
    assert!(a.diagnostics.is_empty(), "{:?}", a.diagnostics);
}

/// S-77, §10 rule 1: in an `rt` function, what needs `Alloc` is an E0601 at
/// the use, with no fix and a note of the rule: an owned local (before the
/// E0901 of `Buf.zeroed`, which is not `rt`) and an interpolation.
#[test]
fn an_rt_function_that_allocates_is_an_e0601_with_no_fix() {
    for (body, found) in
        [("let b: Buf[F32] = Buf.zeroed(n)\n  b.len()", "b"), ("let s = 1\n  \"{n}\".len()", "\"{n}\"")]
    {
        let a = check(&format!("pub rt fn r(n: U32) -> U32 {{\n  {body}\n}}\n"));
        let d = a
            .diagnostics
            .iter()
            .min_by(|x, y| x.unit_order(&Bare::default()).cmp(&y.unit_order(&Bare::default())))
            .expect("a diagnostic");
        assert_eq!(d.code, Code::E0601, "{body}");
        assert_eq!((d.found.as_deref(), d.fixes.len()), (Some(found), 0), "{body}");
        assert!(d.notes.iter().any(|n| n.message.contains("§10 rule 1")), "{:?}", d.notes);
    }
}

/// B3 (S-783), and the call of a function that is not `rt` whose value is
/// dropped (S-783, a supplement): one use is both an E0601 (§8.1) and an
/// E0901 (§10 rule 4); both are made at one place, and the order of the
/// diagnostics, which chooses the one of a unit (§18.1), puts the E0601 first.
#[test]
fn a_call_in_rt_that_needs_alloc_is_both_and_the_e0601_comes_first() {
    for callee in ["pub fn mk(n: U32) -> Str uses {Alloc} { \"a\" }", "pub fn mk(n: U32) -> Str { \"a\" }"] {
        let a = check(&format!("{callee}\npub rt fn r(n: U32) -> U32 {{\n  mk(n).len()\n}}\n"));
        let mut ds: Vec<_> = a.diagnostics.iter().filter(|d| d.found.as_deref() == Some("mk(n)")).collect();
        ds.sort_by(|x, y| x.unit_order(&Bare::default()).cmp(&y.unit_order(&Bare::default())));
        let got: Vec<_> = ds.iter().map(|d| d.code).collect();
        assert_eq!(got, [Code::E0601, Code::E0901], "{callee}: {:?}", a.diagnostics);
        assert_eq!(ds[0].span, ds[1].span);
    }
}

#[test]
fn zeroed_interpolation_and_drops() {
    let a = check("pub fn z() -> U32 { let b: Buf[F32] = Buf.zeroed(4)\n b.len() }\n");
    assert_eq!(codes(&a), vec![Code::E0601]);
    let a = check("pub fn owns(move b: Buf[F32]) -> U32 { b.len() }\n");
    assert_eq!(codes(&a), vec![Code::E0601]);
    // Moving the value on is not a drop.
    let a = check(
        "pub fn take(move b: Buf[F32]) -> U32 uses {Alloc} { b.len() }\npub fn pass(move b: Buf[F32]) -> U32 uses {Alloc} { take(move b) }\n",
    );
    assert!(a.diagnostics.is_empty(), "{:?}", a.diagnostics);
}

/// R-83 (2): an effect row is the set of the ids of the declarations of its
/// effects. `Alloc` is told by the lang item, written alone or with another
/// effect; a user's effect (an E0200) is kept by its declaration, a name that
/// is no effect (an E0308) by name, and a name not found is left out
/// (S-691). The row is shown in the order of the declarations, the names
/// that are no effect after them.
#[test]
fn an_effect_row_is_a_set_of_declarations() {
    let src = "pub effect Tick {}\npub fn a() -> U32 uses {Alloc} { 1 }\npub fn t() -> U32 uses {I32, Tick, Alloc, Tick} { 1 }\npub fn n() -> U32 uses {Nope} { 1 }\npub fn e() -> U32 { 1 }\n";
    let a = check(src);
    let row = |name: &str| a.def(crate::tests::def(&a, name)).as_fn().unwrap().effects.clone();
    let alloc = a.alloc().expect("std declares `Alloc`");
    let tick = crate::tests::def(&a, "Tick");
    let (ra, rt, rn, re) = (row("a"), row("t"), row("n"), row("e"));
    assert_eq!((ra.effects(), ra.not_effects.as_slice()), (&[alloc][..], &[][..]));
    assert_eq!((rt.effects(), rt.not_effects.as_slice()), (&[alloc, tick][..], &["I32".to_string()][..]));
    assert!(rn.is_empty() && re.is_empty());
    let uses: Vec<bool> = [&ra, &rt, &rn, &re].iter().map(|r| a.uses_alloc(r)).collect();
    assert_eq!(uses, vec![true, true, false, false]);
    let shown = rt.names(&|d| a.def(d).name.clone(), &|v| format!("<{v}>"));
    assert_eq!(shown, vec!["Alloc", "Tick", "I32"]);
    assert!(ra.within(&rt) && !rt.within(&ra) && re.within(&ra));
}

/// The set of a row: an effect is in it once, in the order of the ids
/// whatever the order of insertion, and the union of two rows keeps that
/// order and the names that are no effect once each (the join, §4.7).
#[test]
fn effect_rows_are_ordered_sets() {
    use crate::DefId;
    use crate::ty::EffectSet;
    let mut r = EffectSet::default();
    [DefId(7), DefId(3), DefId(7), DefId(5)].into_iter().for_each(|d| r.insert(d));
    assert_eq!(r.effects(), &[DefId(3), DefId(5), DefId(7)]);
    assert!(r.has(DefId(5)) && !r.has(DefId(4)));
    let mut s = EffectSet::default();
    (s.not_effects, s.vars) = (vec!["S".into()], vec![0]);
    s.insert(DefId(4));
    let mut u = r.clone();
    u.union(&s);
    u.union(&s);
    assert_eq!(
        (u.effects(), u.not_effects.as_slice()),
        (&[DefId(3), DefId(4), DefId(5), DefId(7)][..], &["S".to_string()][..])
    );
    // The union does not add the variables (they are not compared, R-27 (3)).
    assert!(u.vars.is_empty() && r.within(&u) && s.within(&u) && !u.within(&s) && s.is_open());
}

/// S-691, S-1062 (W6-03 U7a): a name not read in a row (an E0304, a name
/// not found) keeps in the type the effects of its last name it may have
/// meant, which the row admits where it is wanted but does not have nor show;
/// a name of no effect (`Aloc`) keeps none.
#[test]
fn a_name_not_read_keeps_what_it_may_have_meant() {
    let src = "pub enum Alloc { A }\npub fn r(g: fn() uses {Random}) -> U32 { 0 }\npub fn s(g: fn() uses {Aloc}) -> U32 { 0 }\npub fn t(g: fn() uses {Alloc}) -> U32 { 0 }\n";
    let a = check(src);
    assert_eq!(codes(&a), vec![Code::E0302, Code::E0302, Code::E0304]);
    let row = |name: &str| {
        let ty = a.def(crate::tests::def(&a, name)).as_fn().unwrap().params[0].ty;
        let crate::ty::Ty::Fn(f) = a.types.get(ty) else { panic!("{name}: no function type") };
        f.effects.clone()
    };
    let effect = |name: &str| {
        let is = |d: &crate::def::Def| d.name == name && matches!(d.kind, crate::def::DefKind::Effect { .. });
        crate::DefId(a.defs.read_all().position(is).expect("std declares it") as u32)
    };
    let (random, alloc) = (effect("Random"), a.alloc().expect("std declares `Alloc`"));
    let (rr, rs, rt) = (row("r"), row("s"), row("t"));
    assert!(rr.admits(random) && !rr.has(random) && rr.is_empty(), "{rr:?}");
    assert!(rt.admits(alloc) && !rt.has(alloc) && rt.is_empty(), "{rt:?}");
    assert_eq!(rs, crate::ty::EffectSet::default());
    let mut real = crate::ty::EffectSet::default();
    real.insert(alloc);
    // Of the row wanted only: an `Alloc` fits where `t`'s row is, not the other way.
    assert!(real.within(&rt) && rt.within(&crate::ty::EffectSet::default()) && !real.within(&rr));
}

/// The notes of the one E0601 of the function `f` (after helpers that have
/// `Alloc`), joined by lines.
fn copy_notes(f: &str) -> String {
    let src = format!(
        "pub fn sink(move s: Str) -> U32 uses {{Alloc}} {{ s.len() }}
pub fn sink_o(move o: Option[Str]) -> U32 uses {{Alloc}} {{ 0 }}
pub fn look(s: Str) -> U32 {{ s.len() }}
pub fn both(s: Str, move o: Option[Str]) -> U32 uses {{Alloc}} {{ 0 }}
{f}
"
    );
    let a = check(&src);
    assert_eq!(codes(&a), vec![Code::E0601], "{f}");
    a.diagnostics[0].notes.iter().map(|n| n.message.as_str()).collect::<Vec<_>>().join("\n")
}

/// R-466 F5, F4 (S-1035): the head that moves the value is shown where the
/// head's value is the binding through parentheses, not of an `if`; a use
/// by a borrow binding derived from the binding names it, in a call too.
#[test]
fn the_notes_of_a_copy_name_the_head_and_the_binding_written() {
    let notes = copy_notes("pub fn f(move o: Option[Str]) -> U32 {\n  match (o) { Some(s) => sink(s), None => 0 }\n}");
    assert!(notes.contains("`match move o` moves `o`"), "{notes}");
    let notes = copy_notes(
        "pub fn f(move xs: [Str; 2]) -> U32 {\n  var t: U32 = 0\n  for s in (xs) { t = t + sink(s) }\n  t\n}",
    );
    assert!(notes.contains("`for s in move xs` moves the elements of `xs`"), "{notes}");
    let notes = copy_notes(
        "pub fn f(move a: Option[Str], move b: Option[Str], c: Bool) -> U32 {\n  match if c { a } else { b } { Some(s) => sink(s), None => 0 }\n}",
    );
    assert!(notes.contains("it is a borrow of `a`") && !notes.contains("move a"), "{notes}");
    let notes = copy_notes(
        "pub fn f(move o: Option[Str]) -> U32 {\n  match o { Some(s) => sink_o(o) + look(s), None => 0 }\n}",
    );
    assert!(notes.contains("as `s` (a borrow of `o`) is used after"), "{notes}");
    let notes = copy_notes("pub fn f(move o: Option[Str]) -> U32 {\n  match o { Some(s) => both(s, o), None => 0 }\n}");
    assert!(notes.contains("another argument of the call borrows `s` (a borrow of `o`)"), "{notes}");
}

/// The places of the notes "dropped here" of the one E0601 of `src`, as byte
/// offsets of their starts.
fn dropped_at(src: &str) -> Vec<u32> {
    let a = check(src);
    assert_eq!(codes(&a), vec![Code::E0601], "{src}");
    let dropped = a.diagnostics[0].notes.iter().filter(|n| n.message == "dropped here");
    dropped.map(|n| n.span.expect("a drop point has a place").start).collect()
}

/// S-783 C1 (W8-06 U9b): a binding of a choice is dropped at the end of its
/// arm by each alternative, one place and one note; dropped at an early
/// exit of the arm too, two places, two notes.
#[test]
fn a_drop_point_of_a_choice_is_one_note() {
    let decl = "pub enum Q {\n  A(Buf[F32], U32),\n  B(U32, Buf[F32]),\n}\n";
    let choice = "pub fn f(move q: Q) -> U32 {\n  match move q {\n    Q.A(b, n) | Q.B(n, b) => n + b.len(),\n  }\n}";
    let src = format!("{decl}{choice}");
    let end = (src.find("b.len(),").expect("the arm") + "b.len()".len()) as u32;
    assert_eq!(dropped_at(&src), vec![end], "{src}");
    let exit = "pub fn f(move q: Q) -> U32 {\n  match move q {\n    Q.A(b, n) | Q.B(n, b) => {\n      if n == 0 {\n        return 0\n      }\n      n + b.len()\n    }\n  }\n}";
    let src = format!("{decl}{exit}");
    let mut at = dropped_at(&src);
    at.sort_unstable();
    let ret = src.find("return 0").expect("the exit") as u32;
    let end = (src.find("b.len()\n").expect("the arm") + "b.len()\n    }".len()) as u32;
    assert_eq!(at, vec![ret, end], "{src}");
}

/// The place of the one E0601 of `src` and its notes that have a place, as
/// (start offset, kind) in the order of the places and then of the kinds
/// (`call` < `drop` < `drop point`): the other use that is a call, a value
/// dropped where it is written, a point where a value is dropped.
fn note_places(src: &str) -> (u32, Vec<(u32, &'static str)>) {
    let a = check(src);
    assert_eq!(codes(&a), vec![Code::E0601], "{src}");
    let d = &a.diagnostics[0];
    let kind = |m: &str| match m {
        "dropped here" => "drop point",
        m if m.contains("calls") => "call",
        m if m.contains("dropped") => "drop",
        m => panic!("a note of another kind: {m}"),
    };
    let mut notes: Vec<(u32, &'static str)> =
        d.notes.iter().filter_map(|n| n.span.map(|s| (s.start, kind(&n.message)))).collect();
    notes.sort_unstable();
    (d.span.start, notes)
}

/// §8.1 (W8-06 U9g/t): the other uses of `Alloc` in the scope are notes, and
/// a value dropped elsewhere than where it is written has a note at each
/// point where it is dropped; two uses at different places are two notes and
/// two uses at one place (the call that makes a temporary and the drop of
/// the temporary, the make first) are two notes too. The one E0601 is at the
/// first use by place: the drop of `a`, written at its name.
#[test]
fn the_notes_of_one_e0601_keep_each_place_and_each_kind() {
    let src = "pub fn mk(n: U32) -> Buf[F32] uses {Alloc} { Buf.zeroed(n) }

pub fn f(k: U32) -> U32 {
  let a = mk(k)
  if k > 3 {
    return 1
  }
  a.len() + mk(k).len()
}
";
    let at = |s: &str| src.find(s).expect(s) as u32;
    let (made, temp, exit, end) =
        (at("mk(k)\n"), at("mk(k).len()"), at("return 1"), src.rfind('}').unwrap() as u32 + 1);
    let (found, notes) = note_places(src);
    assert_eq!(found, at("let a") + 4, "{src}");
    assert_eq!(
        notes,
        vec![(made, "call"), (exit, "drop point"), (temp, "call"), (temp, "drop"), (end, "drop point")],
        "{src}"
    );
}

/// §8.1, §12.2: the points where a value is dropped are the end of its scope
/// and each early exit, `break` and `continue` of a loop included: one note at
/// each, whatever the number of the exits; the call that makes the value is
/// a note of its own.
#[test]
fn a_value_dropped_at_each_exit_of_a_loop_has_a_note_at_each() {
    let src = "pub fn mk(n: U32) -> Buf[F32] uses {Alloc} { Buf.zeroed(n) }

pub fn g(n: U32) -> U32 {
  var s: U32 = 0
  for i in 0 ..< n {
    let a = mk(i)
    if i == 1 {
      continue
    }
    if i == 3 {
      break
    }
    s = s + a.len()
  }
  s
}
";
    let at = |s: &str| src.find(s).expect(s) as u32;
    let end = at("  }\n  s\n}") + 3;
    let (found, notes) = note_places(src);
    assert_eq!(found, at("let a") + 4, "{src}");
    assert_eq!(
        notes,
        vec![(at("mk(i)\n"), "call"), (at("continue"), "drop point"), (at("break"), "drop point"), (end, "drop point")],
        "{src}"
    );
}
