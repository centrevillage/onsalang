//! Copy bookkeeping (T4-9, spec §12.7): `Poly.new` builds every `voice.State`
//! in place (no copy of 48 bytes or more), while returning one of two locals
//! must copy; one copy a choice, at the places `walk` gives a value to
//! (W8-04 U9-2).

use std::path::Path;

use onsa_core::{Block, Expr, ExprKind, MoveKind, Stmt, StmtKind};

fn lower(mut loaded: onsa_driver::Loaded) -> onsa_core::Module {
    let analyzed = onsa_driver::analyze_loaded(&mut loaded).unwrap_or_else(|e| panic!("{}", e.render(&loaded.sources)));
    assert!(analyzed.diagnostics.is_empty(), "{}", onsa_diag::to_text(&loaded.sources, &analyzed.diagnostics));
    onsa_driver::lower_evaluated(&analyzed, onsa_driver::Purpose::Check)
        .unwrap_or_else(|e| panic!("{}", e.render(&loaded.sources)))
}

#[test]
fn poly_new_builds_states_in_place() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let module = lower(onsa_driver::load(Some(&root.join("tests/spec/examples/voice.onsa"))).unwrap());
    let big: Vec<_> = module
        .moves
        .iter()
        .filter(|m| module.fn_(m.fn_).name.ends_with("Poly.new") && onsa_core::size_align(&module, m.ty).0 >= 48)
        .collect();
    assert!(big.is_empty(), "unexpected copies in Poly.new: {big:?}");
}

fn source(text: &str) -> onsa_core::Module {
    lower(onsa_driver::Loaded::from_input(onsa_driver::PackageInput::single_file("t.onsa", text)).unwrap())
}

/// The kinds of the copies counted in the function named `name`, in order.
fn kinds(m: &onsa_core::Module, name: &str) -> Vec<MoveKind> {
    assert!(m.fns.iter().any(|f| f.name == name), "no {name}");
    m.moves.iter().filter(|s| m.fn_(s.fn_).name == name).map(|s| s.kind).collect()
}

#[test]
fn returning_one_of_two_locals_copies() {
    let input = onsa_driver::PackageInput {
        manifest: None,
        files: vec![onsa_driver::SourceFile {
            path: "pick.onsa".into(),
            text: r#"
pub flow v(x: F32 at sample) -> F32 at sample {
  delay~(x, 16)
}

pub fn pick(c: Bool) -> v.State {
  let a = v.init(48000.0)
  let b = v.init(48000.0)
  if c { a } else { b }
}

pub fn keep() -> v.State {
  let a = v.init(48000.0)
  a
}
"#
            .into(),
        }],
        ..Default::default()
    };
    let module = lower(onsa_driver::Loaded::from_input(input).unwrap());
    let pick: Vec<_> = module.moves.iter().filter(|m| module.fn_(m.fn_).name.ends_with("pick")).collect();
    assert_eq!(pick.len(), 1, "{pick:?}");
    assert_eq!(pick[0].kind, MoveKind::Branch);
    assert!(onsa_core::size_align(&module, pick[0].ty).0 >= 48, "{:?}", pick[0]);
    let keep: Vec<_> = module.moves.iter().filter(|m| module.fn_(m.fn_).name.ends_with("keep")).collect();
    assert!(keep.is_empty(), "NRVO: {keep:?}");
}

const TABLE_SRC: &str = r#"
pub flow v(x: F32 at sample) -> F32 at sample {
  delay~(x, 16)
}

pub struct P {
  a: F32,
  b: F32,
  c: F32,
  d: F32,
}

const TABLE: [F32; 32] = [0.5; 32]

pub fn mk(x: F32) -> P {
  P { a: x, b: x, c: x, d: x }
}

pub fn three(k: U32) -> v.State {
  let a = v.init(48000.0)
  let b = v.init(48000.0)
  let d = v.init(48000.0)
  if k == 0 { a } else if k == 1 { b } else { d }
}

flow m4(k: U32 at sample, x: F32 at sample) -> [F32; 8] at sample {
  let v0 = [prev~(x, 0.0); 8]
  let v1 = [prev~(x, 1.0); 8]
  let v2 = [prev~(x, 2.0); 8]
  let v3 = [prev~(x, 3.0); 8]
  match k {
    0 => v0,
    1 => v1,
    2 => v2,
    _ => v3,
  }
}

flow m5(k: U32 at sample, x: F32 at sample) -> [F32; 8] at sample {
  let v0 = [prev~(x, 0.0); 8]
  let v1 = [prev~(x, 1.0); 8]
  let v2 = [prev~(x, 2.0); 8]
  let v3 = [prev~(x, 3.0); 8]
  let v4 = [prev~(x, 4.0); 8]
  match k {
    0 => v0,
    1 => v1,
    2 => v2,
    3 => v3,
    _ => v4,
  }
}

pub fn early(c: Bool) -> v.State {
  let a = v.init(48000.0)
  if c { return v.init(44100.0) }
  a
}

pub fn early2(c: Bool) -> v.State {
  let b = v.init(48000.0)
  if c { return b }
  b
}

pub fn copy_let(x: P) -> F32 {
  let y = x
  y.a
}

pub fn eat(move s: v.State) -> F32 { 0.0 }

pub fn passmove() -> F32 {
  let a = v.init(48000.0)
  eat(move a)
}

pub fn let_table() -> F32 {
  let t = TABLE
  t[2]
}

pub fn take(s: Span[F32]) -> F32 { s[3] }

pub fn take_table() -> F32 {
  take(TABLE)
}

pub fn for_table() -> F32 {
  var s: F32 = 0.0
  for x in TABLE {
    s = s + x
  }
  s
}

pub fn eat_table(move t: [F32; 32]) -> F32 { t[0] }

pub fn eat_big() -> F32 {
  eat_table(TABLE)
}

pub fn tryit(o: Option[P]) -> Option[F32] {
  let w = o?
  Some(w.a)
}

pub fn arm_local(c: Bool, b: P) -> P {
  if c {
    let t = mk(1.0)
    t
  } else {
    b
  }
}

pub fn self_arm(c: Bool) -> F32 {
  var p = mk(0.0)
  p = if c { mk(1.0) } else { p }
  p.a
}

pub fn shown(x: F32) -> F32 {
  let a = [x, x, x, x]
  let b = [x, x, x, x]
  assert [a, b] == [b, a]
  x
}

pub fn mixed(c: Bool, a: P) -> P {
  if c { a } else { mk(1.0) }
}

pub fn self_mixed(c: Bool) -> F32 {
  let a = mk(2.0)
  var p = mk(0.0)
  p = if c { a } else { p }
  p.a
}

pub fn read_first(x: F32) -> P {
  var r = mk(x)
  let q = r
  r.a = q.b
  r
}

pub struct W {
  n: F32,
  p: P,
}

pub fn mkw(n: F32) -> W {
  W { n: n, p: mk(n) }
}

pub fn swap(p: P) -> P {
  P { a: p.b, b: p.a, c: p.c, d: p.d }
}

pub fn give(move s: v.State) -> v.State {
  s
}

pub fn by_value(x: F32) -> F32 {
  var p = mk(x)
  p = mk(p.a)
  var w = mkw(x)
  w = mkw(w.n)
  p.a + w.n
}

pub fn by_move() -> F32 {
  var b = v.init(48000.0)
  b = give(move b)
  0.0
}

pub fn swapped(x: F32) -> F32 {
  var p = mk(x)
  p = swap(p)
  p.a
}
"#;

/// One copy a choice put where it goes, whatever its tree (`if`/`else if`,
/// the arms of `match`), at the places `walk` gives a value to
/// (`Dest`) or to a `move` (`Consume`); of the tails, a read of a place, a
/// `Move`, a payload and a chain on a constant (W8-04 U9-2, §12.7).
#[test]
fn one_copy_a_choice_at_the_places_a_value_is_put() {
    use MoveKind::{Branch, Copy, MoveArg, Payload};
    let m = source(TABLE_SRC);
    let table: &[(&str, &[MoveKind])] = &[
        ("t.three", &[Branch]),
        ("t.m4.__tick", &[Branch]),
        ("t.m5.__tick", &[Branch]),
        // A `return` (of a call): the tail `a` is no NRVO, copied.
        ("t.early", &[Copy]),
        // R-80 (`tests/review-phase1/parent/r80/`): `return b` and the tail
        // `b` are the NRVO's, built in the result (W8-05 U4).
        ("t.early2", &[]),
        ("t.copy_let", &[]),
        ("t.passmove", &[MoveArg]),
        ("t.let_table", &[Copy]),
        // A view and the elements of a loop read the constant where it is.
        ("t.take_table", &[]),
        ("t.for_table", &[]),
        // A Copy aggregate taken by `move` is borrowed, copied at the head of the callee where it
        // is written; `t` is read only (R-664).
        ("t.eat_big", &[]),
        // `?`: one tail, a payload (the arm that returns gives none).
        ("t.tryit", &[Payload]),
        // The local arm is built in the result. The borrowed arm is `reuse`'s,
        // counted at a caller that gives two places (V-40): none here.
        ("t.arm_local", &[]),
        // The arm that reads the place assigned is not written (R-539).
        ("t.self_arm", &[]),
        // The elements of the two `__t` the compare reads; none of the values
        // the panic shows (`Eval::Observed`).
        ("t.shown", &[Copy, Copy, Copy, Copy]),
        // Two tails, one of them `reuse`'s (as `t.arm_local`).
        ("t.mixed", &[]),
        // Without the tail that reads the place assigned, one tail.
        ("t.self_mixed", &[Copy]),
        // `let q = r` copies; the tail `r` is the NRVO's.
        ("t.read_first", &[Copy]),
        // An argument passed by value is read before the call: made in the place
        // assigned (§12.7, S-1294); one passed by its address, in a `__t` first (W8-05 U3).
        ("t.by_value", &[]),
        ("t.by_move", &[MoveArg]),
        ("t.swapped", &[Copy]),
    ];
    for (name, want) in table {
        assert_eq!(kinds(&m, name), *want, "{name}\n{}", onsa_core::dump(&m));
    }
}

/// The value of a block of a statement (`If`, `While`, `ForRange`) goes
/// nowhere: no copy, and the statements of the block are counted once.
/// Lowering puts no value there (`drop_value`), so the Core is made here.
#[test]
fn a_block_of_a_statement_is_counted_once() {
    let mut m = source(TABLE_SRC);
    let f = m.fns.iter_mut().find(|f| f.name == "t.copy_let").expect("t.copy_let");
    f.homes.clear(); // Count the logical copies in the hand-built body.
    let body = f.body.as_mut().expect("a body");
    let StmtKind::Let(_, ref x) = body.stmts[0].kind else { panic!("{:?}", body.stmts[0]) };
    let (lets, span) = (body.stmts[0].clone(), body.stmts[0].span);
    let arm = || Block { stmts: vec![lets.clone()], value: Some(Box::new(x.clone())) };
    let flag = Expr::new(onsa_core::Types::BOOL, span, ExprKind::Lit(onsa_core::Lit::Bool(true)));
    let zero = Expr::new(onsa_core::Types::U32, span, ExprKind::Lit(onsa_core::Lit::Int(0)));
    let stmts = vec![
        StmtKind::If(flag.clone(), arm(), arm()),
        StmtKind::While(flag, arm()),
        StmtKind::for_excluded(onsa_core::LocalId(0), zero.clone(), zero, arm()),
    ];
    body.stmts = stmts.into_iter().map(|kind| Stmt { span, kind }).collect();
    m.moves = onsa_core::lower::moves::collect(&m);
    assert_eq!(kinds(&m, "t.copy_let"), [MoveKind::Copy; 4], "the `let` of each block once");
    let counts: Vec<_> = m.moves.iter().filter(|s| m.fn_(s.fn_).name == "t.copy_let").map(|s| s.count).collect();
    assert_eq!(counts, [Some(1), Some(1), None, Some(0)]);
}

/// W8-07: the array of `array.from_fn` is made where it goes (a `Build`),
/// none copied; the value of its body is put in each element, a tail of
/// it copied there once, as of an assignment of it (§12.7), an element made
/// (a literal, an `if` of literals) none.
#[test]
fn the_body_of_a_from_fn_is_put_in_each_element() {
    let m = source(
        r#"use std.array
pub fn rows(xs: [[F32; 4]; 2]) -> [[F32; 4]; 2] {
  array.from_fn(fn(i: U32) -> [F32; 4] { xs[1 - i] })
}
pub fn either(c: Bool, xs: [F32; 4], ys: [F32; 4]) -> [[F32; 4]; 3] {
  array.from_fn(fn(i: U32) -> [F32; 4] { if c { xs } else { ys } })
}
pub fn made(k: F32) -> [[F32; 4]; 2] {
  array.from_fn(fn(i: U32) -> [F32; 4] { if i == 0 { [k; 4] } else { [0.0; 4] } })
}
pub struct H { rs: [[F32; 4]; 2], n: U32 }
pub fn held(xs: [[F32; 4]; 2], n: U32) -> H {
  H { rs: array.from_fn(fn(i: U32) -> [F32; 4] { xs[i] }), n: n }
}
"#,
    );
    let rows = m.moves.iter().find(|s| m.fn_(s.fn_).name == "t.rows").unwrap();
    assert_eq!(rows.count, Some(2));
    let table: &[(&str, &[MoveKind])] = &[
        ("t.rows", &[MoveKind::Copy]),
        ("t.either", &[MoveKind::Branch]),
        ("t.made", &[]),
        ("t.held", &[MoveKind::Copy]),
    ];
    for (name, want) in table {
        assert_eq!(kinds(&m, name), *want, "{name}\n{}", onsa_core::dump(&m));
    }
}

/// §12.7, V-38. The elements of a returned literal already in their
/// fields are not copies. Two uses of a single local must stay apart.
#[test]
fn copies_in_returns() {
    let m = source(
        r#"
pub struct P { a: U32, b: U32 }
pub struct Pair { l: P, r: P }
pub fn mk(x: U32) -> P { P { a:x, b:x } }
pub fn twice(x: U32) -> Pair {
  let a = mk(x)
  Pair { l:a, r:a }
}
pub fn pair(x: U32) -> Pair {
  let a = mk(x)
  let b = mk(x + 1)
  Pair { l:a, r:b }
}
pub fn choose(x: U32) -> P {
  if x > 1 {
    let a = mk(x)
    let b = a
    b
  } else {
    let c = mk(4)
    c
  }
}
pub fn chain(x: U32) -> U32 {
  let a = mk(x)
  let b = a
  let c = b
  c.a + a.b
}
pub fn short(x: U32) -> P {
  let a = mk(x)
  let b = a
  b
}
pub fn result_chain(x: U32) -> P {
  let a = mk(x)
  let b = a
  let c = b
  c
}
pub fn result_pair(x: U32) -> Pair {
  let a = mk(x)
  let b = mk(x + 1)
  let c = Pair { l:a, r:b }
  c
}
"#,
    );
    assert_eq!(kinds(&m, "t.twice"), [MoveKind::Copy; 2]);
    for name in ["t.pair", "t.choose", "t.chain", "t.short", "t.result_chain", "t.result_pair"] {
        assert_eq!(kinds(&m, name), [], "{name}");
    }
}

#[test]
fn state_and_partial_writebacks() {
    let m = source(
        r#"
use std.array
pub struct P: Default { a: U32 }
rt fn mk(x: U32) -> P { P { a:x } }
rt fn step(p: P) -> P { mk(p.a + 1) }
pub flow twice(x: U32 at sample) -> U32 at sample {
  let p = prev~(^s)
  let s = step(step(p))
  s.a + x
}
pub flow once(x: U32 at sample) -> U32 at sample {
  let p = prev~(^s)
  let s = step(p)
  s.a + x
}
pub flow cycle(x: U32 at sample) -> U32 at sample {
  let p = prev~(^s)
  let (s, n) = if x > 0 { (mk(x), x) } else { (p, 1) }
  n
}
pub fn split(a: P, b: P) -> U32 {
  let t = (a, b)
  t.0.a + t.1.a
}
pub fn split_both(inout a: P, inout b: P, c: Bool) {
  let (x, y) = if c { (mk(1), mk(2)) } else { (mk(3), mk(4)) }
  a = x
  b = y
}
pub fn observe(c: Bool) -> U32 {
  var a = mk(10)
  var b = mk(20)
  split_both(inout a, inout b, c)
  split(a, b)
}
pub fn ranged(xs: [P; 2]) -> U32 {
  var n: U32 = 0
  for i in 0 ..< 2 {
    let p = xs[i]
    n = n + p.a
  }
  n
}
pub flow replicated(x: U32 at sample) -> U32 at sample {
  let ys: [P; 2] = par i in 0 ..< 2 { step(prev~(^ys[i])) }
  ys[0].a + x
}
pub flow parts(k: U32 at param) -> U32 at sample {
  twice~(1) + once~(k) + cycle~(k) + replicated~(1)
}
pub fn built(xs: [P; 2]) -> [U32; 2] {
  array.from_fn(fn(i: U32) -> U32 {
    let p = xs[i]
    p.a
  })
}
pub fn partial(inout p: P, c: Bool) {
  let t = mk(1)
  if c { p = t }
}
pub fn early(inout p: P, c: Bool) {
  let t = mk(1)
  if c { return }
  p = t
}
"#,
    );
    for (name, n) in [
        ("twice.__tick", 0),
        ("once.__tick", 1),
        ("cycle.__tick", 0),
        ("split", 0),
        ("split_both", 0),
        ("ranged", 0),
        // Build's own index in par permits a read. The separate save stays.
        ("replicated.__tick", 1),
        // The same flows as parts, made for the stage of the argument (S-1286).
        ("twice.__at_i.__tick", 0),
        ("once.__at_p.__tick", 1),
        ("cycle.__at_p.__tick", 0),
        ("replicated.__at_i.__tick", 1),
        // array.from_fn binds i with a Let, so it is not Build's variable (V-38).
        ("built", 1),
        ("partial", 1),
        ("early", 1),
    ] {
        assert_eq!(kinds(&m, &format!("t.{name}")).len(), n, "{name}\n{}", onsa_core::dump(&m));
    }
    let bound = onsa_interp::with_homes(&m);
    for module in [&m, &bound] {
        let it = onsa_interp::Interp::new(module);
        let id = it.fn_by_name("t.observe").unwrap();
        for (c, expect) in [(true, 3), (false, 7)] {
            let value = it.call(id, vec![onsa_interp::Value::Bool(c)]).unwrap();
            assert_eq!(value.to_i128(), Some(expect));
        }
    }
}

#[test]
fn old_scalar_reads_leave_no_sample_copy() {
    let m = source(
        r#"
struct Line: Default { buf: [U32; 8], w: U32 }
rt fn push(l: Line, x: U32) -> Line {
  var n = l
  n.buf[n.w] = x
  n.w = (n.w + 1) % 8
  n
}
rt fn put(a: [U32; 8], x: U32) -> [U32; 8] {
  var n = a
  n[0] = x
  n
}
pub flow field(x: U32 at sample) -> U32 at sample {
  let old = prev~(^line)
  let line = push(old, x)
  old.w
}
pub flow element(x: U32 at sample) -> U32 at sample {
  let old = prev~(^line)
  let line = push(old, x)
  old.buf[3]
}
pub flow two(x: U32 at sample) -> U32 at sample {
  let old = prev~(^line)
  let line = put(old, x)
  old[0] +% old[1]
}
"#,
    );
    for name in ["field", "element", "two"] {
        assert!(kinds(&m, &format!("t.{name}.__tick")).is_empty(), "{name}\n{}", onsa_core::dump(&m));
    }
}

/// The panic is a constant on the path until evaluation, which then lets the
/// call write `r` in place (M11-02 K2): one copy of `r` before it for the later
/// reads (4 before K2).
#[test]
fn no_split_before_a_panic_known_after_evaluation() {
    let m = source(
        r#"
struct Ring { data: [U32; 5], w: U32 }
const R0: Ring = Ring { data: [1, 2, 3, 4, 5], w: 0 }
rt fn push(r: Ring, v: U32) -> Ring {
  var o = r
  o.data[o.w] = v
  o.w = (o.w + 1) % 5
  o
}
pub flow ring(x: U32 at sample) -> U32 at sample {
  let r: Ring = prev~(^n, R0)
  let n = push(r, x)
  if x == 999 { panic("bad") } else { r.data[r.w] + n.data[n.w] }
}
"#,
    );
    assert_eq!(kinds(&m, "t.ring.__tick").len(), 1, "{}", onsa_core::dump(&m));
}

const PUT4: &str = r#"
rt fn put(m: [U32; 4], i: U32, x: U32) -> [U32; 4] {
  var n = m
  n[i] = x
  n
}
"#;

/// A writer that saves no copy (`b`, read whole after its writes) leaves the
/// rewrite of the others (`a`).
#[test]
fn a_writer_that_saves_nothing_leaves_the_others() {
    let m = source(&format!(
        "{PUT4}{}",
        r#"
rt fn total(m: [U32; 4]) -> U32 {
  var s = 0
  for i in 0 ..< 4 { s = s +% m[i] }
  s
}
pub flow with_other(x: U32 at sample) -> U32 at sample {
  let k = x % 16
  let a: [U32; 4] = prev~(^a1, [1, 2, 3, 4])
  let a1 = put(a, x % 4, x)
  let p = a[k]
  let q = a[k]
  let b: [U32; 4] = prev~(^b2, [1, 2, 3, 4])
  let b1 = put(b, x % 4, x)
  let b2 = put(b1, (x +% 1) % 4, x)
  let w = total(b)
  p +% q +% a1[x % 4] +% w +% b2[x % 4]
}
"#
    ));
    assert_eq!(kinds(&m, "t.with_other.__tick").len(), 1, "{}", onsa_core::dump(&m));
}

/// Rewritten once: a function of the module evaluated again after its
/// constants (`unrelated`) does not change the rewrite of another.
#[test]
fn the_rewrite_is_the_same_with_another_flow() {
    let chain = r#"
pub flow chaink(x: U32 at sample) -> U32 at sample {
  let old: [U32; 4] = prev~(^b, [1, 2, 3, 4])
  let k = x % 16
  let a = put(old, x % 4, x)
  let b = put(a, (x / 4) % 4, x +% 1)
  let y = old[k]
  let z = old[k]
  y *% 100 +% z +% b[x % 4]
}
"#;
    let other = r#"
pub flow unrelated(x: U32 at sample) -> U32 at sample {
  if x == 999999 { panic("bad") } else { x }
}
"#;
    let alone = source(&format!("{PUT4}{chain}"));
    let with = source(&format!("{PUT4}{chain}{other}"));
    let tick = onsa_core::dump_item(&alone, "t.chaink.__tick");
    assert!(tick.contains("__t"), "{tick}");
    assert_eq!(tick, onsa_core::dump_item(&with, "t.chaink.__tick"));
}

/// The read of one element is rewritten when no save of the homes reads it
/// first (an index defined after the write), and a function whose argument is
/// borrowed (no copy saved) is left as it is.
#[test]
fn the_rewrite_only_where_it_saves_a_copy() {
    let m = source(&format!(
        "{PUT4}{}",
        r#"
pub flow one_read(x: U32 at sample) -> U32 at sample {
  let old: [U32; 4] = prev~(^new, [1, 2, 3, 4])
  let new = put(old, x % 4, x)
  let k = x % 16
  let y = old[k]
  y +% new[x % 4]
}
rt fn inner(m: [U32; 4], i: U32, j: U32, k: U32) -> U32 {
  let a = put(m, i, 7)
  let y = m[k]
  let z = m[j]
  y *% 1000 +% z *% 100 +% a[i]
}
pub flow cin(x: U32 at sample) -> U32 at sample {
  let old: [U32; 4] = prev~(^new, [1, 2, 3, 4])
  let new = put(old, x % 4, x)
  inner(new, x % 4, x % 3, x % 4)
}
"#
    ));
    assert_eq!(kinds(&m, "t.one_read.__tick").len(), 1, "{}", onsa_core::dump(&m));
    let inner = m.fns.iter().find(|f| f.name == "t.inner").unwrap();
    assert!(inner.locals.iter().all(|l| l.name != "__t"), "{}", onsa_core::dump_item(&m, "t.inner"));
}

/// R-656: a choice whose every tail keeps the old state or writes it in place
/// copies none of it, but where the old value is read after the choice (1).
#[test]
fn arms_that_write_in_place() {
    let m = source(
        r#"
struct Line: Default { buf: [U32; 64], w: U32 }
enum K { Up, Down }
struct L2 { buf: [U32; 64], k: K }
enum E { A([U32; 4]), B }
struct S { e: E, buf: [U32; 64] }
rt fn push(l: Line, x: U32) -> Line {
  var n = l
  n.buf[n.w] = x
  n.w = (n.w + 1) % 64
  n
}
rt fn read(l: Line, d: U32) -> U32 { l.buf[(l.w + 64 - d) % 64] }
rt fn at3(l: Line) -> U32 { l.buf[3] }
rt fn width(l: Line) -> U32 { l.w }
rt fn push2(l: L2, x: U32) -> L2 {
  var n = l
  n.buf[0] = x
  n
}
rt fn upd(s: S, v: [U32; 4]) -> S {
  var n = s
  n.buf[0] = v[0]
  n
}
rt fn put(m: [U32; 4], i: U32, x: U32) -> [U32; 4] {
  var n = m
  n[i] = x
  n
}
pub flow swapped(x: U32 at sample) -> U32 at sample {
  let old = prev~(^line)
  let line = if x > 2 { push(old, x) } else { old }
  read(line, 3)
}
pub flow both(x: U32 at sample) -> U32 at sample {
  let old = prev~(^line)
  let line = if x > 2 { push(old, x) } else { push(old, 0) }
  read(line, 3)
}
pub flow nested(x: U32 at sample) -> U32 at sample {
  let old = prev~(^line)
  let line = if x > 2 { old } else if x > 1 { push(old, x) } else { push(old, 1) }
  read(line, 3)
}
pub flow int_match(x: U32 at sample) -> U32 at sample {
  let old = prev~(^line)
  let line = match x % 3 { 0 => old, 1 => push(old, x), _ => push(old, 1) }
  read(line, 3)
}
pub flow enum_match(x: U32 at sample) -> U32 at sample {
  let old: L2 = prev~(^line, L2 { buf: [0; 64], k: K.Up })
  let line = match old.k { K.Up => push2(old, x), K.Down => old }
  line.buf[3]
}
pub flow payload(x: U32 at sample) -> U32 at sample {
  let old: S = prev~(^line, S { e: E.B, buf: [0; 64] })
  let line = match old.e { E.A(v) => upd(old, v), E.B => old }
  line.buf[0] +% x
}
pub flow match_after(x: U32 at sample) -> U32 at sample {
  let old = prev~(^line)
  let line = push(old, x)
  let y = match x % 3 { 0 => 1, 1 => 2, _ => 3 }
  read(line, 3) +% y
}
pub flow mat(x: U32 at sample) -> U32 at sample {
  let old: [U32; 4] = prev~(^new, [0; 4])
  let k = x % 16
  let new = put(old, x % 4, x)
  let y = match old[k] { 1 => 5, 2 => 6, _ => 7 }
  y +% new[x % 4]
}
pub flow field_match(x: U32 at sample) -> U32 at sample {
  let old: Line = prev~(^line)
  let line: Line = match old.w { 0 => push(old, x), _ => old }
  read(line, 3)
}
pub flow arm_read(x: U32 at sample) -> U32 at sample {
  let old = prev~(^line)
  let line = if x > 2 { old } else { push(old, read(old, 3)) }
  read(line, 3)
}
pub flow cond_read(x: U32 at sample) -> U32 at sample {
  let old = prev~(^line)
  let line = if read(old, 7) > 2 { old } else { push(old, x) }
  read(line, 3)
}
pub flow read_after(x: U32 at sample) -> U32 at sample {
  let old = prev~(^line)
  let line = if x > 2 { old } else { push(old, x) }
  read(line, 3) +% read(old, 5)
}
pub flow write_after(x: U32 at sample) -> U32 at sample {
  let a1: [U32; 4] = prev~(^za1, [1, 2, 3, 4])
  let q3 = if x > 14 { put(a1, 1, x) } else { a1 }
  let b7 = put(a1, x % 4, x +% 1)
  let za1 = b7
  b7[x % 4] +% q3[2] +% a1[1]
}
pub flow arm_leaf_fn(x: U32 at sample) -> U32 at sample {
  let old = prev~(^line)
  let line = if x > 2 { old } else { push(old, x) }
  read(line, 3) +% at3(old)
}
pub flow both_leaf_fn(x: U32 at sample) -> U32 at sample {
  let old = prev~(^line)
  let line = if x > 2 { push(old, 0) } else { push(old, x) }
  read(line, 3) +% at3(old) +% width(old)
}
pub flow arm_leaf(x: U32 at sample) -> U32 at sample {
  let old = prev~(^line)
  let line = if x > 2 { old } else { push(old, x) }
  read(line, 3) +% old.buf[3] +% old.w
}
"#,
    );
    for (name, n) in [
        ("swapped", 0),
        ("both", 0),
        ("nested", 0),
        ("int_match", 0),
        ("enum_match", 0),
        ("payload", 0),
        ("match_after", 0),
        ("mat", 0),
        ("field_match", 0),
        ("arm_read", 0),
        ("cond_read", 0),
        ("read_after", 1),
        // A later direct writer is tried after the arm form saves nothing.
        ("write_after", 3),
        // The call of a function that reads stays a call (§12.5) after an arm that calls nothing.
        ("arm_leaf_fn", 1),
        ("both_leaf_fn", 0),
        ("arm_leaf", 0),
    ] {
        let kinds = kinds(&m, &format!("t.{name}.__tick"));
        let copies = kinds.iter().filter(|k| !matches!(k, MoveKind::Payload)).count();
        assert_eq!(copies, n, "{name}\n{}", onsa_core::dump(&m));
    }
}

/// M11-02 K2: the copies left by the forms of a write and its copy back, per
/// function (k: the copy back closes the window; b01, b02, b05: a read or a jump
/// in the closing statement; c01: a read home beside a chain of copies; a10,
/// b07: another element reads the source; m01: an arm makes a new value from it).
#[test]
fn copies_from_a_write_to_its_copy_back() {
    let m = source(K2_SRC);
    let got: Vec<_> = K2_COPIES
        .iter()
        .map(|&(name, _)| {
            let f = if K2_FLOWS.contains(&name) { format!("t.{name}.__tick") } else { format!("t.{name}") };
            (name, kinds(&m, &f).iter().filter(|k| !matches!(k, MoveKind::Payload)).count())
        })
        .collect();
    assert_eq!(got, K2_COPIES, "{}", onsa_core::dump(&m));
}

const K2_FLOWS: &[&str] = &["k21", "f03", "f06", "f07", "f08", "f10", "f11", "f12"];

const K2_COPIES: &[(&str, usize)] = &[
    ("k01", 0),
    ("k02", 0),
    ("k03", 0),
    ("k04", 0),
    ("k05", 0),
    ("k06", 2),
    ("k07", 3),
    ("k08", 3),
    ("k09", 2),
    ("k11", 0),
    ("k14", 3),
    ("k15", 0),
    ("k16", 0),
    ("k17", 1),
    ("k17_loop", 2),
    ("k18", 0),
    ("k19", 1),
    ("k21", 0),
    ("f03", 1),
    ("f06", 1),
    ("f07", 0),
    ("f08", 0),
    ("f10", 0),
    ("f11", 0),
    ("f12", 0),
    ("g02", 0),
    ("g03", 0),
    ("g09", 0),
    ("g19", 2),
    ("a10", 2),
    ("b01", 2),
    ("b02", 2),
    ("b03", 0),
    ("b05", 2),
    ("b06", 0),
    ("b07", 0),
    ("c01", 0),
    ("c03", 0),
    ("m01", 2),
];

const K2_SRC: &str = r#"
const N: U32 = 64
pub struct Line: Default { buf: [F32; N], w: U32 }
pub struct S: Default { l: Line, k: U32 }
rt fn push(l: Line, x: F32) -> Line {
  var n = l
  n.buf[n.w] = x
  n.w = (n.w + 1) % N
  n
}
rt fn read(l: Line, d: U32) -> F32 { l.buf[(l.w + N - d) % N] }
rt fn mix(a: Line, b: Line) -> F32 { a.buf[3] + b.buf[5] }
rt fn make(l: Line) -> Line {
  var n = Line.default()
  n.buf[1] = l.buf[0]
  n.w = l.w
  n
}
pub rt fn k01(inout l: Line, x: F32) -> F32 {
  let y = x + 1.0
  for _ in 0..<4 { l = push(l, y) }
  x
}
pub rt fn k02(inout l: Line, x: F32) -> F32 {
  let y = x + 1.0
  for _ in 0..<4 {
    let n = push(l, y)
    l = n
  }
  x
}
pub rt fn k03(inout l: Line, x: F32) -> F32 {
  let y = x + 1.0
  var n = l
  n = push(n, y)
  l = n
  x
}
pub rt fn k04(inout l: Line, x: F32) -> F32 {
  let y = x + 1.0
  let a = l
  let b = a
  let n = push(b, y)
  l = n
  x
}
pub rt fn k05(inout s: S, x: F32) -> F32 {
  let y = x + 1.0
  let a = s.l
  read(a, 3) + y
}
pub rt fn k06(inout l: Line, x: F32) -> F32 {
  let y = x + 1.0
  let old = l
  let n = push(old, y)
  if x > 3.0 { return 0.0 }
  l = n
  x
}
pub rt fn k07(inout l: Line, x: F32, c: Bool) -> F32 {
  let y = x + 1.0
  let n = push(l, y)
  var g = 0.0
  if c {
    l = n
    g = 1.0
  } else {
    g = read(n, 3)
    l = n
  }
  g
}
pub rt fn k08(inout l: Line, x: F32) -> F32 {
  let y = x + 1.0
  let n = push(l, y)
  if x > 3.0 {
    l = n
    return 0.0
  }
  l = n
  x
}
pub rt fn k09(inout ls: [Line; 2], x: F32) -> F32 {
  let y = x + 1.0
  for i in 0..<2 { ls[i] = push(ls[i], y) }
  x
}
pub rt fn k11(inout l: Line, x: F32) -> F32 {
  let y = x + 1.0
  var acc = 0.0
  for _ in 0..<4 {
    acc = acc + read(l, 3)
    l = push(l, y)
  }
  acc
}
pub rt fn k14(inout l: Line, x: F32) -> F32 {
  let y = x + 1.0
  var n = l
  var acc = 0.0
  for _ in 0..<4 {
    l = n
    acc = acc + read(l, 3)
    n = push(n, y)
  }
  l = n
  acc
}
pub rt fn k15(inout s: S, x: F32) -> F32 {
  let y = x + 1.0
  let mid = push(s.l, y)
  s.l = push(mid, y)
  x
}
pub rt fn k16(inout l: Line, x: F32) -> F32 {
  let y = x + 1.0
  l = if x > 2.0 { Line.default() } else { push(l, y) }
  x
}
pub rt fn k17(l: Line, x: F32) -> F32 {
  let y = x + 1.0
  let a = push(l, y)
  let n = push(a, x)
  read(n, 3)
}
pub rt fn k17_loop(l: Line, x: F32) -> F32 {
  let y = x + 1.0
  let a = push(l, y)
  var acc = 0.0
  for _ in 0..<4 {
    let n = push(a, x)
    acc = acc + read(n, 3)
  }
  acc
}
pub rt fn k18(inout l: Line, x: F32) -> F32 {
  let y = x + 1.0
  var n = l
  for _ in 0..<4 { n = push(n, y) }
  l = n
  x
}
pub rt fn k19(inout l: Line, x: F32) -> F32 {
  let y = x + 1.0
  let old = l
  let n = push(old, y)
  assert x < 100.0
  l = n
  read(old, 3)
}
pub flow k21(x: F32 at sample) -> F32 at sample {
  let old = prev~(^line)
  let mid = push(old, x)
  let line = if x > 2.0 { mid } else { push(mid, x) }
  read(line, 50)
}
pub flow f03(x: F32 at sample) -> F32 at sample {
  let old = prev~(^line)
  let line = push(old, x)
  mix(line, old)
}
pub flow f06(x: F32 at sample) -> F32 at sample {
  let old = prev~(^line)
  let line = if x > 2.0 { Line.default() } else { push(old, x) }
  read(line, 50)
}
pub flow f07(x: F32 at sample) -> F32 at sample {
  let old = prev~(^line)
  let line = push(push(old, x), x)
  read(line, 50)
}
pub flow f08(x: F32 at sample) -> F32 at sample {
  let old = prev~(^line)
  let mid = push(old, x)
  let line = push(mid, x)
  read(line, 50)
}
pub flow f10(x: F32 at sample) -> F32 at sample {
  let old = prev~(^line)
  let t = (push(old, x), 2.0)
  let line = t.0
  read(line, 50) * t.1
}
pub flow f11(x: F32 at sample) -> F32 at sample {
  let old = prev~(^line)
  let line = push(old, x)
  let g = if x > 2.0 { panic("too loud") } else { x }
  read(line, 50) * g
}
pub flow f12(x: F32 at sample) -> F32 at sample {
  let old = prev~(^line)
  let line = if x > 2.0 { panic("too loud") } else { push(old, x) }
  read(line, 50)
}
pub rt fn g02(inout l: Line, x: F32) -> F32 {
  let old = l
  let n = push(old, x)
  assert x < 100.0
  l = n
  x
}
pub rt fn g03(inout l: Line, x: F32) -> F32 {
  let old = l
  let n = push(old, x)
  if x > 100.0 { panic("loud") }
  l = n
  x
}
pub rt fn g09(inout s: S, x: F32) -> F32 {
  s.l = push(s.l, x)
  x
}
pub rt fn g19(inout s: S, x: F32) -> F32 {
  let old = s.l
  s.l = push(old, x)
  read(old, 7)
}
pub rt fn a10(inout l: Line, x: F32) -> F32 {
  let (n, g) = (push(l, x), read(l, 3))
  l = n
  g
}
pub rt fn b01(inout l: Line, x: F32) -> F32 {
  l = push(push(l, x), l.buf[0])
  x
}
pub rt fn b02(inout l: Line, x: F32) -> F32 {
  let t = push(l, x)
  l = if l.w > 3 { push(t, x) } else { t }
  x
}
pub rt fn b03(l: Line, x: F32) -> Line {
  let n = push(l, x)
  push(n, x)
}
pub rt fn b05(inout l: Line, x: F32) -> F32 {
  let t = push(l, x)
  l = if x > 3.0 { return 0.0 } else { push(t, x) }
  x
}
pub rt fn b06(inout l: Line, x: F32) -> F32 {
  let (n, g) = if x > 0.0 { (push(l, x), x) } else { (l, 0.0) }
  l = n
  g
}
pub rt fn b07(inout l: Line, x: F32) -> F32 {
  let (n, g) = if read(l, 1) > 0.0 { (push(l, x), x) } else { (l, 0.0) }
  l = n
  g
}
pub rt fn c01(inout l: Line, x: F32) -> F32 {
  let c = l
  let a = l
  let k = read(c, 3)
  let n = push(a, x)
  l = n
  k
}
pub rt fn c03(inout l: Line, x: F32) -> F32 {
  let a = push(l, x)
  var b = a
  b = push(b, x)
  l = b
  x
}
pub rt fn m01(inout l: Line, x: F32, c: Bool) -> F32 {
  let a = l
  let n = if c { make(a) } else { push(a, x) }
  l = n
  x
}
"#;

/// M11-02 K2f: the copies of `go1`, run by a flow through `step1`, of the forms the break side of
/// K2 found: a read home of the destination live at the Let of a writer that copies a place (`f1`,
/// in a block too), and one form for each guard the other cases miss (`mut_*`: the write of the
/// place of an assignment, the locals an arm of a tuple defines, a source used after a chain, the
/// write of a chain with no copy back), each an internal error of the verifier without it.
#[test]
fn copies_of_the_forms_of_the_break_of_k2() {
    let got: Vec<_> = K2_BREAK
        .iter()
        .map(|&(name, _, body)| {
            let m = source(&K2_BREAK_SRC.replace("BODY", body.trim_matches('\n')));
            (name, kinds(&m, "t.go1").iter().filter(|k| !matches!(k, MoveKind::Payload)).count())
        })
        .collect();
    let want: Vec<_> = K2_BREAK.iter().map(|&(name, n, _)| (name, n)).collect();
    assert_eq!(got, want);
}

const K2_BREAK: &[(&str, usize, &str)] = &[
    (
        "f1",
        2,
        r#"
  let v1 = s
  let v2 = t
  s = push2(v2, push(v1, x))
  s[0]
"#,
    ),
    (
        "f1_block",
        2,
        r#"
  s = {
    let v1 = s
    let v2 = t
    push2(v2, push(v1, x))
  }
  s[0]
"#,
    ),
    (
        "mut_b_assign",
        2,
        r#"
  var n = s
  n[0] = x
  s = if x > 2.0 {
    s[1] = 9.0
    push(n, x)
  } else {
    push(n, 1.0)
  }
  s[1]
"#,
    ),
    (
        "mut_c_defs",
        3,
        r#"
  let (n, r) = if x > 2.0 {
    let o = s
    (push(s, x), o[0])
  } else {
    (push(s, 1.0), 2.0)
  }
  s = n
  s[0] * 3.0 + r
"#,
    ),
    (
        "mut_d_last",
        0,
        r#"
  var a = mk(x)
  let n = push(a, 1.0)
  a[0] + n[0] * 3.0
"#,
    ),
    (
        "mut_d_reg",
        1,
        r#"
  var a = mk(x)
  let c = a
  let n = push(a, 1.0)
  c[0] + n[0] * 3.0
"#,
    ),
];

const K2_BREAK_SRC: &str = r#"
const N: U32 = 4

pub rt fn push(l: [F32; N], x: F32) -> [F32; N] {
  var n = l
  let k = (U32.trunc(n[0]) % 3) + 1
  n[k] = n[k] + x
  n[0] = n[0] + 1.0
  n
}

pub rt fn push2(l: [F32; N], o: [F32; N]) -> [F32; N] {
  var n = l
  n[3] = n[3] + o[0]
  n[1] = n[1] + o[3]
  n
}

pub rt fn mk(x: F32) -> [F32; N] {
  [x, x + 1.0, x + 2.0, x + 3.0]
}

pub rt fn code(l: [F32; N]) -> F32 {
  l[0] + 3.0 * l[1] + 7.0 * l[2] + 11.0 * l[3]
}

rt fn go1(inout s: [F32; N], inout t: [F32; N], x: F32) -> F32 {
BODY
}

rt fn step1(a: [F32; N], b: [F32; N], x: F32) -> ([F32; N], [F32; N], F32) {
  var s = a
  var t = b
  let r = go1(inout s, inout t, x)
  (s, t, r)
}

pub flow f1(x: F32 at sample) -> F32 at sample {
  let a0: [F32; N] = prev~(^next)
  let b0: [F32; N] = prev~(^next2)
  let (next, next2, r) = step1(a0, b0, x)
  r + code(next) * 17.0 + code(next2) * 131.0
}
"#;

/// M11-02 K3: the copies of one run of each root (a flow's `__tick`, or a
/// function) and of the functions it calls, by the upper bounds of the calls
/// (a call of an unknown count, or back into the path, once), for the forms of
/// a callee whose result may be built where its argument is (arms, early
/// returns, chains, reads of the old value, `var`, a pick of two, recursion,
/// a function used as a value).
#[test]
fn copies_of_callees_that_reuse() {
    for (src, want) in
        [(K3_FORMS, K3_FORMS_COPIES), (K3_VALUE, K3_VALUE_COPIES), (K3_G1, K3_G1_COPIES), (K3_G2, K3_G2_COPIES)]
    {
        let m = source(src);
        let got: Vec<_> = want.iter().map(|&(name, _)| (name, run_copies(&m, name))).collect();
        assert_eq!(got, want, "{}", onsa_core::dump(&m));
    }
}

/// The copies of one run of the root `name` (a flow's `__tick`, or a function) and of the
/// functions it calls, by the upper bounds of the calls (a call of an unknown count, or back
/// into the path, once).
fn run_copies(m: &onsa_core::Module, name: &str) -> usize {
    fn under(m: &onsa_core::Module, f: usize, times: u32, on: &mut Vec<bool>, calls: &mut Vec<u32>) {
        calls[f] += times;
        on[f] = true;
        for &(a, g, n) in &m.move_calls {
            if a.0 as usize == f && !on[g.0 as usize] {
                under(m, g.0 as usize, times * n.unwrap_or(1), on, calls);
            }
        }
        on[f] = false;
    }
    let names = [format!("t.{name}.__tick"), format!("t.{name}")];
    let root = m.fns.iter().position(|f| names.contains(&f.name)).unwrap_or_else(|| panic!("no {name}"));
    let (mut on, mut calls) = (vec![false; m.fns.len()], vec![0; m.fns.len()]);
    under(m, root, 1, &mut on, &mut calls);
    let sites = m.moves.iter().filter(|s| !matches!(s.kind, MoveKind::Payload));
    sites.map(|s| calls[s.fn_.0 as usize] as usize).sum()
}

/// M11-02 K3f: a copy of a field that a writer closes, which nothing writes, keeps its read home on
/// the field (`s26_step`): the writer copies on the paths that read it only, where a home at the
/// result is copied before the call.
#[test]
fn a_copy_closed_by_a_writer_keeps_its_read_home() {
    let m = source(K3_FORMS);
    let f = m.fns.iter().find(|f| f.name == "t.s26_step").unwrap();
    let cur = f.locals.iter().position(|l| l.name == "cur").unwrap();
    let homes = f.homes_of(onsa_core::LocalId(cur as u32));
    assert!(homes.len() == 1 && homes[0].at.root() == f.params[0].local, "{}", onsa_core::dump_item(&m, "t.s26_step"));
}

const K3_FORMS_COPIES: &[(&str, usize)] = &[
    ("r21", 1),
    ("r22", 2),
    ("k01", 0),
    ("k02", 0),
    ("k03", 0),
    ("k04", 0),
    ("k05", 0),
    ("k06", 0),
    ("k07", 0),
    ("k08", 0),
    ("k09", 3),
    ("k10", 0),
    ("k11", 0),
    ("k12", 0),
    ("k13", 2),
    ("k14", 0),
    ("k15", 0),
    ("k16", 0),
    ("k17", 0),
    ("k18", 3),
    ("k20", 2),
    ("k31_keep_old", 1),
    ("c01_inout", 0),
    ("c02_field", 0),
    ("c03_both", 2),
    ("k23", 0),
    ("k24", 2),
    ("k25", 2),
    ("k26", 3),
    ("k27", 3),
    ("k28", 3),
    ("c04_copy_back", 0),
];

const K3_VALUE_COPIES: &[(&str, usize)] = &[("k01", 1), ("k19", 2)];

const K3_G1_COPIES: &[(&str, usize)] = &[
    ("j01_pick_a", 1),
    ("j02_pick_else", 4),
    ("j03", 0),
    ("j04", 2),
    ("j05_same", 2),
    ("j05_keep", 2),
    ("j06", 0),
    ("j07", 0),
    ("j08_same", 3),
    ("j08_keep", 3),
];

const K3_G2_COPIES: &[(&str, usize)] = &[("j01", 0), ("j02", 2), ("j03", 3), ("j04", 3)];

const K3_FORMS: &str = r#"
const N: U32 = 64

pub struct Line: Default {
  buf: [F32; N],
  w: U32,
}

rt fn push(l: Line, x: F32) -> Line {
  var n = l
  n.buf[n.w] = x
  n.w = (n.w + 1) % N
  n
}

rt fn read(l: Line, d: U32) -> F32 {
  l.buf[(l.w + N - d) % N]
}

rt fn s01_arm(l: Line, x: F32, c: Bool) -> Line {
  if c { l } else { push(l, x) }
}

rt fn s02_match(l: Line, x: F32, m: U32) -> Line {
  match m {
    0 => l,
    1 => push(l, x),
    _ => push(l, 0.0),
  }
}

rt fn s03_nested(l: Line, x: F32, c: Bool, d: Bool) -> Line {
  if c { l } else { if d { push(l, x) } else { l } }
}

rt fn s04_return(l: Line, x: F32, c: Bool) -> Line {
  if c { return l }
  push(l, x)
}

rt fn s05_read_then_write(l: Line, x: F32, c: Bool) -> Line {
  if c { l } else {
    let y = read(l, 7)
    push(l, x + y)
  }
}

rt fn s06_read_in_arg(l: Line, x: F32, c: Bool) -> Line {
  if c { l } else { push(l, read(l, 7)) }
}

rt fn s07_chain(l: Line, x: F32, c: Bool) -> Line {
  if c { l } else { push(push(l, x), x) }
}

rt fn s08_reset(l: Line, x: F32, c: Bool) -> Line {
  if c { Line.default() } else { push(l, x) }
}

rt fn s09_read_after(l: Line, x: F32, c: Bool) -> Line {
  if c { l } else {
    var n = push(l, x)
    n.w = l.w
    n
  }
}

rt fn s10_wrapper(l: Line, x: F32) -> Line {
  push(l, x)
}

rt fn s11_let_wrapper(l: Line, x: F32) -> Line {
  let n = push(l, x)
  n
}

rt fn s12_var(l: Line, x: F32, c: Bool) -> Line {
  var n = l
  if !c { n = push(n, x) }
  n
}

rt fn s13_old_after(l: Line, x: F32, c: Bool) -> Line {
  if c { l } else {
    let n = push(l, x)
    if read(l, 7) > 0.0 { n } else { l }
  }
}

rt fn s14_nested_call(l: Line, x: F32, c: Bool) -> Line {
  if c { l } else { s01_arm(l, x, x > 1.0) }
}

rt fn s15_return_push(l: Line, x: F32, c: Bool) -> Line {
  if c { return push(l, x) }
  l
}

rt fn s16_assert(l: Line, x: F32) -> Line {
  assert x < 100.0
  if x > 1.0 { l } else { push(l, x) }
}

rt fn s17_panic_arm(l: Line, x: F32) -> Line {
  if x > 100.0 { panic("loud") } else { push(l, x) }
}

rt fn s18_two(a: Line, b: Line, c: Bool) -> Line {
  if c { a } else { b }
}

rt fn s20_let_copy(l: Line, x: F32, c: Bool) -> Line {
  let n = l
  if c { n } else { push(n, x) }
}

fn s21_rec(l: Line, x: F32, k: U32) -> Line {
  if k == 0 { l } else { s21_rec(push(l, x), x, k - 1) }
}

fn s22_even(l: Line, x: F32, k: U32) -> Line {
  if k == 0 { l } else { s22_odd(l, x, k - 1) }
}

fn s22_odd(l: Line, x: F32, k: U32) -> Line {
  if k == 0 { push(l, x) } else { s22_even(l, x, k - 1) }
}

pub fn r21(l: Line, x: F32) -> F32 {
  read(s21_rec(l, x, 3), 1)
}

pub fn r22(l: Line, x: F32) -> F32 {
  read(s22_even(l, x, 3), 1)
}

pub flow k01(x: F32 at sample) -> F32 at sample {
  let old = prev~(^line)
  let line = s01_arm(old, x, x > 2.0)
  read(line, 1000)
}

pub flow k02(x: F32 at sample) -> F32 at sample {
  let old = prev~(^line)
  let line = s02_match(old, x, U32.trunc_sat(x))
  read(line, 1000)
}

pub flow k03(x: F32 at sample) -> F32 at sample {
  let old = prev~(^line)
  let line = s03_nested(old, x, x > 2.0, x > 3.0)
  read(line, 1000)
}

pub flow k04(x: F32 at sample) -> F32 at sample {
  let old = prev~(^line)
  let line = s04_return(old, x, x > 2.0)
  read(line, 1000)
}

pub flow k05(x: F32 at sample) -> F32 at sample {
  let old = prev~(^line)
  let line = s05_read_then_write(old, x, x > 2.0)
  read(line, 1000)
}

pub flow k06(x: F32 at sample) -> F32 at sample {
  let old = prev~(^line)
  let line = s06_read_in_arg(old, x, x > 2.0)
  read(line, 1000)
}

pub flow k07(x: F32 at sample) -> F32 at sample {
  let old = prev~(^line)
  let line = s07_chain(old, x, x > 2.0)
  read(line, 1000)
}

pub flow k08(x: F32 at sample) -> F32 at sample {
  let old = prev~(^line)
  let line = s08_reset(old, x, x > 2.0)
  read(line, 1000)
}

pub flow k09(x: F32 at sample) -> F32 at sample {
  let old = prev~(^line)
  let line = s09_read_after(old, x, x > 2.0)
  read(line, 1000)
}

pub flow k10(x: F32 at sample) -> F32 at sample {
  let old = prev~(^line)
  let line = s10_wrapper(old, x)
  read(line, 1000)
}

pub flow k11(x: F32 at sample) -> F32 at sample {
  let old = prev~(^line)
  let line = s11_let_wrapper(old, x)
  read(line, 1000)
}

pub flow k12(x: F32 at sample) -> F32 at sample {
  let old = prev~(^line)
  let line = s12_var(old, x, x > 2.0)
  read(line, 1000)
}

pub flow k13(x: F32 at sample) -> F32 at sample {
  let old = prev~(^line)
  let line = s13_old_after(old, x, x > 2.0)
  read(line, 1000)
}

pub flow k14(x: F32 at sample) -> F32 at sample {
  let old = prev~(^line)
  let line = s14_nested_call(old, x, x > 2.0)
  read(line, 1000)
}

pub flow k15(x: F32 at sample) -> F32 at sample {
  let old = prev~(^line)
  let line = s15_return_push(old, x, x > 2.0)
  read(line, 1000)
}

pub flow k16(x: F32 at sample) -> F32 at sample {
  let old = prev~(^line)
  let line = s16_assert(old, x)
  read(line, 1000)
}

pub flow k17(x: F32 at sample) -> F32 at sample {
  let old = prev~(^line)
  let line = s17_panic_arm(old, x)
  read(line, 1000)
}

pub flow k18(x: F32 at sample) -> F32 at sample {
  let old = prev~(^line)
  let line = s18_two(old, old, x > 2.0)
  read(line, 1000)
}

pub flow k20(x: F32 at sample) -> F32 at sample {
  let old = prev~(^line)
  let line = s20_let_copy(old, x, x > 2.0)
  read(line, 1000)
}

pub flow k31_keep_old(x: F32 at sample) -> F32 at sample {
  let old = prev~(^line)
  let line = s01_arm(old, x, x > 2.0)
  read(line, 1000) + read(old, 7)
}

pub rt fn c01_inout(inout l: Line, x: F32) -> F32 {
  l = s01_arm(l, x, x > 2.0)
  x
}

pub rt fn c02_field(inout s: S, x: F32) -> F32 {
  s.line = s01_arm(s.line, x, x > 2.0)
  x
}

pub struct S: Default {
  line: Line,
  i: U32,
}

pub rt fn c03_both(l: Line, x: F32) -> F32 {
  let a = s01_arm(l, x, x > 2.0)
  let b = s01_arm(l, x, x > 3.0)
  read(a, 1) + read(b, 2)
}

rt fn s23_let_if(l: Line, x: F32, c: Bool) -> Line {
  let n = if c { l } else { push(l, x) }
  n
}

pub flow k23(x: F32 at sample) -> F32 at sample {
  let old = prev~(^line)
  let line = s23_let_if(old, x, x > 2.0)
  read(line, 1000)
}
rt fn push_sp(l: Line, s: Span[F32]) -> Line {
  var n = l
  n.buf[0] = s[1]
  n.buf[1] = s[0]
  n
}

rt fn rev(l: Line) -> Line {
  var n = Line.default()
  for i in 0 ..< 8 {
    n.buf[i] = l.buf[7 - i]
  }
  n.w = l.w
  n
}

rt fn s24_view(l: Line, k: U32) -> Line {
  let s = l.buf.slice(0, 4)
  if k == 0 { l } else { push_sp(l, s) }
}

rt fn s25_return_copy(l: Line, k: U32) -> Line {
  let o = l
  if k == 0 {
    return rev(o)
  }
  l
}

pub flow k24(x: F32 at sample) -> F32 at sample {
  let old = prev~(^line)
  let line = s24_view(old, U32.trunc_sat(x) % 3)
  read(line, 1000)
}

pub flow k25(x: F32 at sample) -> F32 at sample {
  let old = prev~(^line)
  let line = s25_return_copy(old, U32.trunc_sat(x) % 3)
  read(line, 1000)
}

pub struct Voice: Default {
  line: Line,
  g: F32,
}

rt fn clear(l: Line, c: Bool) -> Line {
  if c { Line.default() } else { l }
}

rt fn s26_step(v: Voice, c: Bool) -> Line {
  let cur = v.line
  clear(cur, c)
}

rt fn s27_written(v: Voice, c: Bool) -> Line {
  var cur = v.line
  cur.buf[1] = 1.0
  clear(cur, c)
}

rt fn s28_indexed(a: [Line; 2], c: Bool) -> Line {
  let cur = a[1]
  clear(cur, c)
}

pub flow k26(x: F32 at sample) -> F32 at sample {
  let old: Voice = prev~(^nv)
  let line = s26_step(old, x > 2.0)
  let nv = Voice { line: line, g: old.g + x }
  read(line, 1000) + nv.g
}

pub flow k27(x: F32 at sample) -> F32 at sample {
  let old: Voice = prev~(^nv)
  let line = s27_written(old, x > 2.0)
  let nv = Voice { line: line, g: old.g + x }
  read(line, 1000) + nv.g
}

pub flow k28(x: F32 at sample) -> F32 at sample {
  let old = prev~(^line)
  let line = s28_indexed([old, old], x > 2.0)
  read(line, 1000)
}

pub rt fn c04_copy_back(inout l: Line, c: Bool) -> F32 {
  let cur = l
  l = clear(cur, c)
  1.0
}
"#;

const K3_VALUE: &str = r#"
const N: U32 = 64

pub struct Line: Default {
  buf: [F32; N],
  w: U32,
}

rt fn push(l: Line, x: F32) -> Line {
  var n = l
  n.buf[n.w] = x
  n.w = (n.w + 1) % N
  n
}

rt fn read(l: Line, d: U32) -> F32 {
  l.buf[(l.w + N - d) % N]
}

rt fn s01_arm(l: Line, x: F32, c: Bool) -> Line {
  if c { l } else { push(l, x) }
}

rt fn s19_apply(g: rt fn(Line, F32, Bool) -> Line, l: Line, x: F32, c: Bool) -> Line {
  g.(l, x, c)
}

rt fn v19(l: Line, x: F32) -> Line {
  s19_apply(s01_arm, l, x, x > 2.0)
}

pub flow k01(x: F32 at sample) -> F32 at sample {
  let old = prev~(^line)
  let line = s01_arm(old, x, x > 2.0)
  read(line, 1000)
}

pub flow k19(x: F32 at sample) -> F32 at sample {
  let old = prev~(^line)
  let line = v19(old, x)
  read(line, 1000)
}
"#;

const K3_G1: &str = r#"
const N: U32 = 64

pub struct Line: Default {
  buf: [F32; N],
  w: U32,
}

rt fn push(l: Line, x: F32) -> Line {
  var n = l
  n.buf[n.w] = x
  n.w = (n.w + 1) % N
  n
}

rt fn read(l: Line, d: U32) -> F32 {
  l.buf[(l.w + N - d) % N]
}

rt fn t01_pick(a: Line, b: Line, c: Bool) -> Line {
  if c { a } else { b }
}

rt fn t03_rev_chain(l: Line, x: F32, c: Bool) -> Line {
  if c { push(push(l, x), x) } else { l }
}

rt fn t04_copy_then_arm(l: Line, x: F32, c: Bool) -> Line {
  let n = l
  if c { l } else { push(n, x) }
}

rt fn t05_fresh_reads(l: Line, x: F32, c: Bool) -> Line {
  if c {
    var t = Line.default()
    t.w = l.w
    t
  } else { push(l, x) }
}

rt fn t06_ret_chain(l: Line, x: F32, c: Bool) -> Line {
  if c { return push(push(l, x), x) }
  l
}

rt fn t07_var(l: Line, x: F32) -> Line {
  var n = push(l, x)
  n.w = 0
  n
}

rt fn t08_mid_read(l: Line, x: F32, c: Bool) -> Line {
  if c { l } else {
    let t = push(l, x)
    let y = read(l, 7)
    push(t, y)
  }
}

pub flow j01_pick_a(x: F32 at sample) -> F32 at sample {
  let a = prev~(^na)
  let b = prev~(^nb)
  let na = t01_pick(a, b, x > 2.0)
  let nb = push(b, x)
  read(na, 1000) + read(nb, 3)
}

pub flow j02_pick_else(x: F32 at sample) -> F32 at sample {
  let a = prev~(^na)
  let b = prev~(^nb)
  let na = push(a, x)
  let nb = push(b, x)
  let z = t01_pick(a, b, x > 2.0)
  read(na, 1000) + read(nb, 3) + read(z, 5)
}

pub flow j03(x: F32 at sample) -> F32 at sample {
  let old = prev~(^line)
  let line = t03_rev_chain(old, x, x > 2.0)
  read(line, 1000)
}

pub flow j04(x: F32 at sample) -> F32 at sample {
  let old = prev~(^line)
  let line = t04_copy_then_arm(old, x, x > 2.0)
  read(line, 1000)
}

pub flow j05_same(x: F32 at sample) -> F32 at sample {
  let old = prev~(^line)
  let line = t05_fresh_reads(old, x, x > 2.0)
  read(line, 1000)
}

pub flow j05_keep(x: F32 at sample) -> F32 at sample {
  let old = prev~(^line)
  let line = push(old, x)
  let z = t05_fresh_reads(old, x, x > 2.0)
  read(line, 1000) + read(z, 7)
}

pub flow j06(x: F32 at sample) -> F32 at sample {
  let old = prev~(^line)
  let line = t06_ret_chain(old, x, x > 2.0)
  read(line, 1000)
}

pub flow j07(x: F32 at sample) -> F32 at sample {
  let old = prev~(^line)
  let line = t07_var(old, x)
  read(line, 1000)
}

pub flow j08_same(x: F32 at sample) -> F32 at sample {
  let old = prev~(^line)
  let line = t08_mid_read(old, x, x > 2.0)
  read(line, 1000)
}

pub flow j08_keep(x: F32 at sample) -> F32 at sample {
  let old = prev~(^line)
  let line = push(old, x)
  let z = t08_mid_read(old, x, x > 2.0)
  read(line, 1000) + read(z, 7)
}
"#;

const K3_G2: &str = r#"
const N: U32 = 64

pub struct Line: Default {
  buf: [F32; N],
  w: U32,
}

rt fn push(l: Line, x: F32) -> Line {
  var n = l
  n.buf[n.w] = x
  n.w = (n.w + 1) % N
  n
}

rt fn read(l: Line, d: U32) -> F32 {
  l.buf[(l.w + N - d) % N]
}

rt fn u01_push2(l: Line, x: F32, y: F32) -> Line {
  push(push(l, x), y)
}

rt fn u02_copy_then_arm(l: Line, x: F32, c: Bool) -> Line {
  let n = l
  if c { l } else { push(n, x) }
}

rt fn u03_mid_read(l: Line, x: F32, c: Bool) -> Line {
  if c { l } else {
    let t = push(l, x)
    let y = read(l, 7)
    push(t, y)
  }
}

rt fn u04_two_step(l: Line, x: F32, c: Bool) -> Line {
  if c { l } else {
    let t = push(l, x)
    let y = read(l, 7)
    let u = push(t, y)
    push(u, x)
  }
}

pub flow j01(x: F32 at sample) -> F32 at sample {
  let old = prev~(^line)
  let line = u01_push2(old, x, x)
  read(line, 1000)
}

pub flow j02(x: F32 at sample) -> F32 at sample {
  let old = prev~(^line)
  let line = u02_copy_then_arm(old, x, x > 2.0)
  read(line, 1000)
}

pub flow j03(x: F32 at sample) -> F32 at sample {
  let old = prev~(^line)
  let line = u03_mid_read(old, x, x > 2.0)
  read(line, 1000)
}

pub flow j04(x: F32 at sample) -> F32 at sample {
  let old = prev~(^line)
  let line = u04_two_step(old, x, x > 2.0)
  read(line, 1000)
}
"#;

/// X-33. Count sites under the sample root, including those inside helpers.
#[test]
fn remaining_sample_copies() {
    let issues = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../issues/R");
    for (case, expected) in [
        ("R-656/let_order", &[("good", 0), ("bad", 0)][..]),
        ("R-656/branch", &[("two_taps", 0), ("two_taps_if", 0)]),
        ("R-664", &[("lent", 0), ("taken", 0)]),
        ("R-667", &[("both2", 1)]),
    ] {
        let m = lower(onsa_driver::load(Some(&issues.join(case))).unwrap());
        let runs = onsa_core::lower::moves::runs(&m);
        for &(name, n) in expected {
            let tick = format!(".{name}.__tick");
            assert!(m.fns.iter().any(|f| f.name.ends_with(&tick)));
            let sites = runs.iter().flatten().filter(|(root, ..)| m.fn_(*root).name.ends_with(&tick));
            let counts: Vec<_> = sites.map(|&(_, stage, count)| (stage, count)).collect();
            assert_eq!(counts, vec![(Some(onsa_sema::clock::ClockStage::SAMPLE), Some(1)); n], "{name}");
        }
    }
}

#[test]
fn copies_by_stage_and_call_path() {
    use onsa_sema::clock::ClockStage::{self, Init, Param};
    let mut input = onsa_driver::PackageInput::single_file(
        "t.onsa",
        r#"
const ROW: [U32; 8] = [1; 8]
rt fn read(x: U32) -> U32 {
  let a = ROW
  a[x % 8]
}
rt fn step(x: U32) -> U32 { read(x) }
flow child(x: U32 at sample) -> U32 at sample { step(prev~(x)) }
flow mid(x: U32 at sample, g: U32 at param) -> U32 at sample {
  let slow = child~(g).down~(4)
  x + (slow at sample)
}
pub flow top(x: U32 at sample, g: U32 at param) -> U32 at sample {
  mid~(x, g).when~(x > 0)
}
pub flow both(x: U32 at sample, g: U32 at param) -> U32 at sample {
  read(x) + read(g)
}
pub flow seed(x: U32 at sample) -> U32 at sample {
  let a = prev~([x; 8], ROW)
  a[0]
}
pub struct Pair: Default { a: U32, b: U32 }
pub flow events(e: Pair at event) -> U32 at sample { e.a }
pub flow choose(x: U32 at sample) -> U32 at sample {
  (match x {
    0 => read(x),
    1 => read(x) + read(x),
    _ => read(x),
  }) + step(x)
}
pub flow guarded(x: U32 at sample) -> U32 at sample {
  match x {
    n if read(n) > 0 => read(n),
    n if read(n) > 1 => read(n),
    _ => read(x),
  }
}
@export
pub fn nested(x: U32) -> U32 {
  var s: U32 = 0
  for i in 2 ..= 3 {
    for j in 0 ..< 3 {
      let a = [ROW; 4]
      s = s + read(x) + a[i][j]
    }
  }
  s
}
fn apply(f: fn(U32) -> U32, x: U32) -> U32 { f.(x) }
@export
pub fn indirect(x: U32) -> U32 { apply(read, x) }
const F: fn(U32) -> U32 = read
pub struct T { f: fn(U32) -> U32 }
const S: T = T { f: read }
@export
pub fn by_const(x: U32) -> U32 { F.(x) }
@export
pub fn by_field(x: U32) -> U32 {
  let t = S
  t.f.(x)
}
const M: U32 = 8
@export
pub fn cbound(x: U32) -> U32 {
  var s: U32 = 0
  for i in 0 ..< M {
    let a = ROW
    s = s + a[i] + read(x)
  }
  s
}
"#,
    );
    input.manifest = Some(onsa_driver::ManifestSource {
        path: "onsa.toml".into(),
        text: "[package]\nname = 't'\nedition = '2026'\n[export]\nprefix = 't_'\n".into(),
        form: onsa_driver::ManifestForm::File,
    });
    let m = &lower(onsa_driver::Loaded::from_input(input).unwrap());
    let runs = onsa_core::lower::moves::runs(m);
    let sites =
        |name: &str| m.moves.iter().zip(&runs).filter(move |(s, _)| m.fn_(s.fn_).name == name).collect::<Vec<_>>();
    let read = sites("t.read");
    assert_eq!(read.len(), 1);
    let from = |name: &str| {
        read[0]
            .1
            .iter()
            .filter(|(f, ..)| m.fn_(*f).name.starts_with(name))
            .map(|&(_, stage, n)| (stage.unwrap(), n))
            .collect::<Vec<_>>()
    };
    assert_eq!(from("t.both."), [(Param, Some(1)), (ClockStage::SAMPLE, Some(1))]);
    assert_eq!(from("t.mid."), [(ClockStage::Tick(onsa_sema::clock::Ratio(-2)), Some(1))]);
    assert_eq!(from("t.top."), [(ClockStage::SAMPLE, Some(1))]);
    assert_eq!(from("t.choose."), [(ClockStage::SAMPLE, Some(3))]);
    assert_eq!(from("t.guarded."), [(ClockStage::SAMPLE, Some(3))]);
    for name in ["t.seed.init", "t.seed.reset"] {
        let seed = sites(name);
        assert_eq!(seed.len(), 1);
        assert_eq!(seed[0].1.len(), 1);
        assert_eq!(seed[0].1[0], (seed[0].0.fn_, Some(Init), Some(1)));
    }
    let event = sites("t.events.__process_body");
    assert_eq!(event.len(), 1);
    assert_eq!(event[0].0.count, None);
    assert!(event[0].1.is_empty());
    assert_eq!(sites("t.nested")[0].0.count, Some(24));
    assert_eq!(sites("t.cbound")[0].0.count, Some(8));
    for (name, count) in
        [("t.indirect", None), ("t.nested", Some(6)), ("t.by_const", None), ("t.by_field", None), ("t.cbound", Some(8))]
    {
        let root = m.exports.fns.iter().find(|e| m.fn_(e.1).name == name).unwrap().1;
        assert!(m.move_calls.contains(&(root, read[0].0.fn_, count)));
        assert!(read[0].1.contains(&(root, None, count)));
    }
}

#[test]
fn repeated_aggregates_and_render() {
    let text = r#"
pub struct S { x: U32 }
rt fn mk(x: U32) -> S { S { x: x } }
pub flow copies(x: U32 at sample) -> U32 at sample {
  let a = [mk(x); 16]
  let b = [S { x: x }; 3]
  let e = mk(x)
  let c = [[e; 4]; 8]
  a[0].x + b[0].x + c[0][0].x
}
pub flow frame(x: [F32; 64] at sample) -> [F32; 64] at sample { x }
"#;
    let m = source(text);
    let copies: Vec<_> = m
        .moves
        .iter()
        .filter(|s| m.fn_(s.fn_).name == "t.copies.__tick")
        .map(|s| (&text[s.span.start as usize..s.span.end as usize], onsa_core::size_align(&m, s.ty).0, s.count))
        .collect();
    assert_eq!(
        copies,
        [
            ("[mk(x); 16]", 4, Some(16)),
            ("[S { x: x }; 3]", 4, Some(3)),
            ("[[e; 4]; 8]", 16, Some(8)),
            ("[e; 4]", 4, Some(4)),
        ]
    );
    assert_eq!(kinds(&m, "t.frame.render"), []);
    assert_eq!(kinds(&m, "t.frame.process"), []);
}

#[test]
fn reused_result_of_a_function_value() {
    let m = source(
        r#"
pub struct H { x: [U32; 64], k: U32 }
rt fn bump(h: H) -> H {
  var o = h
  o.k = o.k + 1
  o
}
rt fn apply(g: rt fn(H) -> H, h: H) -> H { g.(h) }
rt fn step(h: H) -> U32 { apply(bump, h).k + bump(h).k + h.k }
pub flow top(x: U32 at sample) -> U32 at sample { step(H { x: [x; 64], k: x }) }
fn with_env(g: fn!(H) -> H, h: H) -> H { g.(h) }
pub fn captured(h: H, n: U32) -> H {
  with_env(fn(b: H) -> H {
    var r = b
    r.k = r.k + n
    r
  }, h)
}
fn direct(h: H) -> H {
  var r = h
  r.k = r.k + 1
  r
}
pub fn separate(h: H) -> U32 { direct(h).k + h.k }
"#,
    );
    assert_eq!(kinds(&m, "t.direct"), []);
    assert_eq!(kinds(&m, "t.separate"), [MoveKind::Copy]);
    assert_eq!(kinds(&m, "t.captured.__fn_0"), [MoveKind::Copy]);
    assert_eq!(kinds(&m, "t.step"), []);
    assert_eq!(kinds(&m, "t.bump"), [MoveKind::Copy]);
    let s = m.moves.iter().position(|s| m.fn_(s.fn_).name == "t.bump").unwrap();
    let tick = m.flows.iter().find(|f| m.fn_(f.fns.tick).name == "t.top.__tick").unwrap().fns.tick;
    assert_eq!(onsa_core::lower::moves::runs(&m)[s], [(tick, Some(onsa_sema::clock::ClockStage::SAMPLE), None)]);
}

const NOTES_SRC: &str = r#"const ROW: [F32; 512] = [1.0; 512]
const LOW: [F32; 255] = [1.0; 255]
rt fn read(x: U32) -> F32 {
  let a = ROW
  a[x % 512]
}
rt fn low(x: U32) -> F32 {
  let a = LOW
  a[x % 255]
}
@export
pub flow both(x: U32 at sample, @param(min: 0.0, max: 100.0, default: 0.0) g: F32 at param) -> F32 at sample {
  read(x) + read(U32.trunc_sat(g)) + low(x)
}
flow child(x: U32 at sample) -> F32 at sample { read(prev~(x)) }
@export
pub flow slow(@param(min: 0.0, max: 100.0, default: 0.0) g: F32 at param) -> F32 at sample {
  let s = child~(U32.trunc_sat(g)).down~(4)
  s at sample
}
@export
pub flow ev(e: U32 at event) -> F32 at sample {
  let v = read(e)
  v at sample
}
@export
pub flow frame(x: [F32; 150] at sample, y: [F32; 150] at sample) -> [F32; 150] at sample { y }
@export
pub flow seed(x: F32 at sample) -> F32 at sample {
  let a = prev~([x; 512], ROW)
  a[0]
}
"#;

/// S-1520: `build` notes the copies of 1 KiB or more (`ROW`, 2,048 bytes;
/// not `LOW`, 1,020) by place and stage, one line per stage of a place
/// (`read` of four stages), a copy in `process` with no stage, none of
/// `init` and `reset` (`seed`), after the note of `kind = "source"` and
/// the same of a `wasm-worklet` target.
#[test]
fn build_notes_the_large_copies_by_stage() {
    use onsa_sema::clock::{ClockStage, EventSrc, Ratio};
    let mut input = onsa_driver::PackageInput::single_file("t.onsa", NOTES_SRC);
    input.manifest = Some(onsa_driver::ManifestSource {
        path: "onsa.toml".into(),
        text: "[package]\nname = 't'\nedition = '2026'\n[export]\nprefix = 't_'\n\
               [targets.src]\nkind = 'source'\nlang = 'c'\nplatform = 'aarch64-unknown-linux-gnu'\n\
               [targets.w]\nkind = 'wasm-worklet'\n"
            .into(),
        form: onsa_driver::ManifestForm::File,
    });
    let mut loaded = onsa_driver::Loaded::from_input(input).unwrap();
    let analyzed = onsa_driver::analyze_loaded(&mut loaded).unwrap_or_else(|e| panic!("{}", e.render(&loaded.sources)));
    let built = onsa_driver::build::build_analyzed(&loaded, &analyzed, "src").unwrap_or_else(|e| panic!("{e:?}"));
    let noted = onsa_driver::copies::noted_copies(&built.module, &loaded.sources);
    let got: Vec<_> = noted
        .iter()
        .map(|c| {
            (c.file.as_str(), c.line, c.col, c.bytes, c.stage, c.flows.iter().map(String::as_str).collect::<Vec<_>>())
        })
        .collect();
    assert_eq!(
        got,
        [
            ("t.onsa", 4, 11, 2048, Some(ClockStage::Param), vec!["t.both"]),
            ("t.onsa", 4, 11, 2048, Some(ClockStage::Event(EventSrc::input(0))), vec!["t.ev"]),
            ("t.onsa", 4, 11, 2048, Some(ClockStage::Tick(Ratio(-2))), vec!["t.slow"]),
            ("t.onsa", 4, 11, 2048, Some(ClockStage::SAMPLE), vec!["t.both"]),
            ("t.onsa", 26, 1, 2400, None, vec!["t.frame"]),
        ]
    );
    let lines: Vec<String> = noted.iter().map(onsa_driver::copies::NotedCopy::shown).collect();
    let mut note = |target: &str| {
        let (_, _, note) =
            onsa_driver::build::web(&mut loaded, target.into(), false).unwrap_or_else(|e| panic!("{e:?}"));
        // S-1537: ROW shares its four copy lines. The two locals of frame have
        // the same span and size, so neither can be paired with the copy line.
        let note = note.unwrap();
        let (copies, stack): (Vec<_>, Vec<_>) = note.lines().partition(|s| !s.ends_with("(§12.5)"));
        assert_eq!(stack.len(), 2, "{note}");
        for name in ["`x`", "`y`"] {
            assert!(stack.iter().any(|s| s.contains(name) && s.contains("`t.frame`")), "{note}");
        }
        assert_eq!(note.matches("is copied and may use the stack").count(), 4, "{note}");
        copies.into_iter().map(|s| s.replace("is copied and may use the stack", "is copied")).collect::<Vec<_>>()
    };
    let src = note("src");
    assert_eq!(src[1..], lines, "{src:?}");
    assert!(src[0].contains("kind = \"source\""), "{src:?}");
    // The copy in `process` is of the spans of the inputs, as wide as a pointer of the target.
    let (frame, rest) = lines.split_last().unwrap();
    assert_eq!(frame, "t.onsa:26:1: the value here (2.3 KiB) is copied in flow `t.frame`, in `process` (§12.7)");
    let wasm = note("w");
    let (last, wasm) = wasm.split_last().unwrap();
    assert_eq!(last, "t.onsa:26:1: the value here (1.2 KiB) is copied in flow `t.frame`, in `process` (§12.7)");
    assert!(wasm.ends_with(rest), "{wasm:?}");
    // R-667: `prev~(^line)` of 256 KiB, copied every sample.
    let issue = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../issues/R/R-667");
    let mut loaded = onsa_driver::load(Some(&issue)).unwrap();
    let analyzed = onsa_driver::analyze_loaded(&mut loaded).unwrap_or_else(|e| panic!("{}", e.render(&loaded.sources)));
    let built = onsa_driver::build::build_analyzed(&loaded, &analyzed, "host").unwrap_or_else(|e| panic!("{e:?}"));
    let noted = onsa_driver::copies::noted_copies(&built.module, &loaded.sources);
    let got: Vec<_> = noted.iter().map(|c| (c.line, c.col, c.bytes >= 256 * 1024, c.stage, c.why.clone())).collect();
    let why = written("m.onsa:24:14", Some("m.onsa:25:14"));
    assert_eq!(got, [(23, 13, true, Some(ClockStage::SAMPLE), why)], "{noted:?}");
}

fn written(write: &str, read: Option<&str>) -> Option<onsa_core::CopyWhy<String>> {
    Some(onsa_core::CopyWhy::Written { write: write.into(), read: read.map(str::to_owned) })
}

/// M11-02 U4d-1 (S-1520 (4)): the reason of a copy, of a home refused (a write of its place while
/// it is read, a local written) and of a choice (its arm); none of a value put in two places of the
/// state (W03). Two copies of one place and stage are two lines by their reasons (S-1520 D2): of
/// the two `prev~` of `two` at the head of the flow, an early return (`trace`) and a loop (`spread`).
#[test]
fn build_notes_the_reason_of_a_copy() {
    use onsa_core::CopyWhy;
    use onsa_sema::clock::{ClockStage, EventSrc};
    let mut input = onsa_driver::PackageInput::single_file("m.onsa", REASON_NOTES_SRC);
    input.manifest = Some(onsa_driver::ManifestSource {
        path: "onsa.toml".into(),
        text: "[package]\nname = 'm'\nedition = '2026'\n[export]\nprefix = 'm_'\n\
               [targets.src]\nkind = 'source'\nlang = 'c'\nplatform = 'aarch64-unknown-linux-gnu'\n"
            .into(),
        form: onsa_driver::ManifestForm::File,
    });
    let mut loaded = onsa_driver::Loaded::from_input(input).unwrap();
    let analyzed = onsa_driver::analyze_loaded(&mut loaded).unwrap_or_else(|e| panic!("{}", e.render(&loaded.sources)));
    let built = onsa_driver::build::build_analyzed(&loaded, &analyzed, "src").unwrap_or_else(|e| panic!("{e:?}"));
    let noted = onsa_driver::copies::noted_copies(&built.module, &loaded.sources);
    let got: Vec<_> = noted.iter().map(|c| (c.line, c.col, c.bytes / 1024, c.stage, c.why.clone())).collect();
    let sample = Some(ClockStage::SAMPLE);
    assert_eq!(
        got,
        [
            // `reuse` refused: a read home lasts past where the result starts; the parameter is read after the Let.
            (23, 12, 4, sample, written("m.onsa:23:12", Some("m.onsa:28:3"))),
            (25, 11, 4, sample, written("m.onsa:23:12", Some("m.onsa:28:3"))),
            (33, 11, 8, sample, written("m.onsa:35:5", Some("m.onsa:37:10"))),
            (46, 1, 4, sample, written("m.onsa:48:11", Some("m.onsa:48:17"))),
            (46, 1, 8, sample, written("m.onsa:49:11", Some("m.onsa:49:18"))),
            (53, 1, 4, sample, written("m.onsa:55:11", Some("m.onsa:55:17"))),
            (61, 19, 4, sample, written("m.onsa:63:14", Some("m.onsa:64:3"))),
            (76, 13, 4, sample, written("m.onsa:77:14", Some("m.onsa:78:3"))),
            (97, 14, 4, sample, Some(CopyWhy::Chosen("m.onsa:100:18".into()))),
            (119, 3, 2, Some(ClockStage::Event(EventSrc::input(0))), None),
        ],
        "{noted:?}"
    );
}

const REASON_NOTES_SRC: &str = r#"const N: U32 = 1024

struct Line: Default {
  buf: [F32; N],
  w: U32,
}

struct Wide: Default {
  buf: [F32; 2048],
  w: U32,
}

rt fn push(l: Line, x: F32) -> Line {
  var n = l
  n.buf[n.w] = x
  n.w = (n.w + 1) % N
  n
}

// no reuse: an early return before the copy
rt fn trace(s: Line, x: F32, run: Bool) -> Line {
  if !run {
    return s
  }
  var n = s
  n.buf[s.w] = x
  n.w = (s.w + 1) % N
  n
}

// no reuse: the parameter is read in a loop after the copy
rt fn spread(b: Wide, x: F32) -> Wide {
  var n = b
  for k in 0..<4 {
    n.buf[k] = x + b.buf[(k + 1) % 4]
  }
  n.w = (b.w + 1) % 2048
  n
}

// a fresh value from the parameter: no copy in the callee
rt fn fresh(l: Line, x: F32) -> Line {
  Line { buf: [x; N], w: l.w }
}

@export
pub flow two(x: F32 at sample, @param(default: true) run: Bool at param) -> F32 at sample {
  let a = trace(prev~(^a), x, run)
  let b = spread(prev~(^b), x)
  a.buf[0] + b.buf[0]
}

@export
pub flow three(x: F32 at sample) -> F32 at sample {
  let a = fresh(prev~(^a), x)
  a.buf[0]
}

@export
pub flow four(x: F32 at sample) -> F32 at sample {
  let old: Line = prev~(^line)
  let w = old.w
  let line = push(old, x)
  old.buf[w] + line.buf[0]
}

rt fn record(l: Line, x: F32) -> Line {
  var n = l
  n.buf[l.w] = x
  n.w = (l.w + 1) % N
  n
}

@export
pub flow direct(x: F32 at sample) -> F32 at sample {
  let old = prev~(^line)
  let line = record(old, x)
  old.buf[old.w]
}

pub enum Cmd {
  Rec,
  Hold,
  Clear,
}

rt fn advance(l: Line) -> Line {
  var n = l
  n.w = (l.w + 1) % N
  n
}

@export
pub flow chosen(x: F32 at sample, @param(min: 0.0, max: 2.0, default: 0.0) m: F32 at param) -> F32 at sample {
  let cmd = if m < 1.0 { Cmd.Rec } else if m < 2.0 { Cmd.Hold } else { Cmd.Clear }
  let old = prev~(^line)
  let line = match cmd {
    Cmd.Rec => record(old, x),
    Cmd.Hold => advance(old),
    Cmd.Clear => Line.default(),
  }
  line.buf[line.w]
}

struct Box: Default {
  v: [U32; 512],
  n: U32,
}

rt fn put(b: Box, e: U32) -> Box {
  var o = b
  o.v[o.n % 512] = e
  o.n = o.n + 1
  o
}

@export
pub flow inbox(e: U32 at event) -> U32 at sample {
  let b = put(prev~(^b), e)
  let s = b at sample
  s.n
}
"#;

/// M11-02 U4df (S-1538 8): a reason only of a write logged before the read, of `reuse` refused (the
/// parameter read before the result is first written, `f_early`; a read home read in the condition of
/// the result, `f_cond`; the read home returned, `f_ret`); a read in the Let that writes, in either order
/// (the heads of the flows, `f_back`); no choice where every arm copies (`f_cond`, `f_same`, then the
/// reason of the home) and one of two arms (`f_two`); none of a field of a tuple (`f_pair`). As `build` shows them.
#[test]
fn build_notes_a_reason_of_a_write_before_the_read() {
    let mut input = onsa_driver::PackageInput::single_file("m.onsa", WRITE_BEFORE_READ_SRC);
    input.manifest = Some(onsa_driver::ManifestSource {
        path: "onsa.toml".into(),
        text: "[package]\nname = 'm'\nedition = '2026'\n[export]\nprefix = 'm_'\n\
               [targets.src]\nkind = 'source'\nlang = 'c'\nplatform = 'aarch64-unknown-linux-gnu'\n"
            .into(),
        form: onsa_driver::ManifestForm::File,
    });
    let mut loaded = onsa_driver::Loaded::from_input(input).unwrap();
    let analyzed = onsa_driver::analyze_loaded(&mut loaded).unwrap_or_else(|e| panic!("{}", e.render(&loaded.sources)));
    let built = onsa_driver::build::build_analyzed(&loaded, &analyzed, "src").unwrap_or_else(|e| panic!("{e:?}"));
    let noted = onsa_driver::copies::noted_copies(&built.module, &loaded.sources);
    let shown: Vec<String> = noted.iter().map(onsa_driver::copies::NotedCopy::shown).collect();
    let got: Vec<_> =
        noted.iter().zip(&shown).map(|(c, s)| (c.line, c.col, s.split("every sample").nth(1).unwrap())).collect();
    let both =
        |w: &str, r: &str| format!("; its place is written at m.onsa:{w} while it is read at m.onsa:{r} (§12.7)");
    let (none, two) = (" (§12.7)", "; the arm at m.onsa:97:49 takes the value from another place (§12.7)");
    let back = "; the copy is written at m.onsa:109:5 (§12.7)";
    let want = [
        (21, 11, none),
        (27, 1, &*both("29:11", "29:17")),
        (37, 12, none),
        (39, 3, none),
        (42, 1, &both("44:11", "44:16")),
        (51, 13, none),
        (55, 3, none),
        (58, 1, &both("60:11", "60:21")),
        (66, 11, &both("67:3", "68:14")),
        (72, 1, &both("74:11", "74:16")),
        (80, 16, none),
        (80, 17, none),
        (80, 20, none),
        (87, 1, &both("89:11", "89:16")),
        (97, 14, two),
        (108, 13, back),
        (111, 14, &both("108:13", "110:14")),
        (116, 21, none),
    ];
    assert_eq!(got, want, "{shown:#?}");
}

const WRITE_BEFORE_READ_SRC: &str = r#"const N: U32 = 1024

struct Line: Default {
  buf: [F32; N],
  w: U32,
}

rt fn total(l: Line) -> F32 {
  l.buf[l.w]
}

rt fn push(l: Line, x: F32) -> Line {
  var n = l
  n.buf[n.w] = x
  n.w = (n.w + 1) % N
  n
}

// reuse refused, the parameter read before the result is first written
rt fn early(s: Line, x: F32) -> Line {
  var n = s
  let k = total(s)
  n.buf[0] = x + k
  n
}

@export
pub flow f_early(x: F32 at sample) -> F32 at sample {
  let a = early(prev~(^a), x)
  a.buf[0]
}

// reuse refused, a read home read in the condition of the result
rt fn cond(s: Line, x: F32) -> Line {
  let t = s
  if x > 0.0 {
    return if t.w > 0 { push(s, x) } else { s }
  }
  s
}

@export
pub flow f_cond(x: F32 at sample) -> F32 at sample {
  let a = cond(prev~(^a), x)
  a.buf[0]
}

// reuse refused, the read home returned
rt fn early_ret(s: Line, x: F32) -> Line {
  if x > 0.0 {
    var n = s
    n.buf[0] = x
    return n
  }
  s
}

@export
pub flow f_ret(x: F32 at sample) -> F32 at sample {
  let a = early_ret(prev~(^a), x)
  a.buf[0]
}

// every arm copies
rt fn same(s: Line, x: F32) -> Line {
  var n = if x > 0.0 { s } else { s }
  n.buf[0] = x
  n.buf[1] = s.buf[0]
  n
}

@export
pub flow f_same(x: F32 at sample) -> F32 at sample {
  let a = same(prev~(^a), x)
  a.buf[0]
}

// a field of a tuple refused
rt fn pair(s: Line, x: F32) -> Line {
  let (a, b) = (s, s)
  var n = a
  n.buf[0] = x
  n.buf[1] = b.buf[0]
  n
}

@export
pub flow f_pair(x: F32 at sample) -> F32 at sample {
  let a = pair(prev~(^a), x)
  a.buf[0]
}

// two arms, one copies
@export
pub flow f_two(x: F32 at sample, @param(min: 0.0, max: 2.0, default: 0.0) m: F32 at param) -> F32 at sample {
  let old = prev~(^line)
  let line = if m < 1.0 { push(old, x) } else { Line.default() }
  line.buf[line.w]
}

struct Host: Default {
  l: Line,
  k: F32,
}

impl Host {
  rt fn put(inout self, x: F32) {
    var n = self.l
    n.buf[0] = x
    self.k = self.l.buf[1]
    self.l = n
  }
}

rt fn use_back(l: Line, x: F32) -> F32 {
  var h = Host { l: l, k: 0.0 }
  h.put!(x)
  h.k
}

@export
pub flow f_back(x: F32 at sample) -> F32 at sample {
  let a = push(prev~(^a), x)
  use_back(a, x)
}
"#;

/// M11-02 U3f: the copy at the head of a body of a Copy aggregate taken by `move` (R-664) is noted
/// at the name of its parameter, quoting it: of a function, of `self` and of an anonymous function.
#[test]
fn build_notes_a_move_parameter_at_its_name() {
    let mut input = onsa_driver::PackageInput::single_file("t.onsa", MOVE_PARAM_NOTES_SRC);
    input.manifest = Some(onsa_driver::ManifestSource {
        path: "onsa.toml".into(),
        text: "[package]\nname = 't'\nedition = '2026'\n[export]\nprefix = 't_'\n\
               [targets.src]\nkind = 'source'\nlang = 'c'\nplatform = 'aarch64-unknown-linux-gnu'\n"
            .into(),
        form: onsa_driver::ManifestForm::File,
    });
    let mut loaded = onsa_driver::Loaded::from_input(input).unwrap();
    let analyzed = onsa_driver::analyze_loaded(&mut loaded).unwrap_or_else(|e| panic!("{}", e.render(&loaded.sources)));
    let built = onsa_driver::build::build_analyzed(&loaded, &analyzed, "src").unwrap_or_else(|e| panic!("{e:?}"));
    let noted = onsa_driver::copies::noted_copies(&built.module, &loaded.sources);
    let lines: Vec<String> = noted.iter().map(onsa_driver::copies::NotedCopy::shown).collect();
    let every = "(2 KiB) is copied in flow `t.f`, in the stage that runs every sample";
    assert_eq!(
        lines,
        [
            format!("t.onsa:5:24: `self` {every}; the copy is written at t.onsa:6:5 (§12.7)"),
            format!("t.onsa:10:15: `h` {every}; the copy is written at t.onsa:11:3 (§12.7)"),
            format!("t.onsa:18:20: `k` {every}; the copy is written at t.onsa:19:5 (§12.7)"),
        ]
    );
    let why: Vec<_> = noted.iter().map(|c| c.why.clone()).collect();
    assert_eq!(why, [written("t.onsa:6:5", None), written("t.onsa:11:3", None), written("t.onsa:19:5", None)]);
}

const MOVE_PARAM_NOTES_SRC: &str = r#"pub struct Big: Default {
  v: [F32; 512],
}
impl Big {
  pub rt fn first(move self, x: F32) -> F32 {
    self.v[0] = x
    self.v[0]
  }
}
rt fn rd(move h: Big, x: F32) -> F32 {
  h.v[1] = x
  h.v[1]
}
rt fn apply(b: Big, g: rt fn!(move Big) -> F32) -> F32 {
  g.(b)
}
rt fn via(b: Big, x: F32) -> F32 {
  apply(b, fn(move k: Big) -> F32 {
    k.v[2] = x
    k.v[2]
  })
}
@export
pub flow f(x: F32 at sample) -> F32 at sample {
  let b: Big = Big.default()
  rd(b, x) + b.first(x) + via(b, x)
}
"#;

/// M11-02 K4: the copies of one run of each root, of the forms whose old value a writer's call
/// may read first (the old reads, of a caller and of a callee), each in a module of its own
/// source as the design measured it: below the body or in nested blocks (a loop, an arm, the
/// variable of a `for`, a `let` index in a `while`), indices proved by a condition or an `assert`
/// only, an index written later, constant indices out of range (alone, and in a module that
/// waits for another), the budget of the saved reads, and the reads of a callee's argument
/// (fields, a `Char`, nine of them, an element, a function, a checked index, a wrapper). K4f: reads
/// in a loop that runs no time (of a caller and of a callee), two indices, and a `Char` element.
#[test]
fn copies_of_the_reads_of_an_old_value() {
    let (budget, mut got, mut all) = (budget_src(30), vec![], vec![]);
    for (src, want) in [
        (K4_P1, K4_P1_COPIES),
        (K4_P4, K4_P4_COPIES),
        (K4_X7, K4_X7_COPIES),
        (K4_ADV, K4_ADV_COPIES),
        (K4_CALLEE, K4_CALLEE_COPIES),
        (K4_MISS, K4_MISS_COPIES),
        (K4_MISS_PAIR, K4_MISS_PAIR_COPIES),
        (K4F, K4F_COPIES),
        (&budget, &[("run", 0)]),
    ] {
        let m = source(src);
        got.extend(want.iter().map(|&(name, _)| (name, run_copies(&m, name))));
        all.extend_from_slice(want);
    }
    assert_eq!(got, all);
}

/// `n` writers of arrays of their own first, then a read of each old value.
fn budget_src(n: usize) -> String {
    let mut s = String::from("rt fn put(a: [U32; 6], p: U32) -> [U32; 6] {\n var o = a\n o[p] = 9\n o\n}\n");
    s += "@export\npub fn run(p: U32) -> U32 {\n";
    for k in 0..n {
        s += &format!(" var r{k} = [1; 6]\n let o{k} = r{k}\n let b{k} = put(o{k}, p)\n");
    }
    (0..n).for_each(|k| s += &format!(" let y{k} = o{k}[p]\n"));
    s += " var t: U32 = 0\n";
    (0..n).for_each(|k| s += &format!(" r{k} = b{k}\n t = t + y{k} + r{k}[0]\n"));
    s + " t\n}\n"
}

const K4_P1_COPIES: &[(&str, usize)] = &[
    ("f_top", 0),
    ("h_known", 0),
    ("h_const", 0),
    ("f_loop", 0),
    ("f_arm", 0),
    ("f_for", 0),
    ("e_loop", 0),
    ("e_arm", 0),
    ("e_for", 0),
    ("h_var", 1),
];

const K4_P1: &str = r#"
const LEN: U32 = 64
rt fn put(b: [F32; 64], p: U32, x: F32) -> [F32; 64] {
  var o = b
  o[p] = x
  o
}
@export
pub flow h_known(x: F32 at sample) -> F32 at sample {
 let p0: U32 = prev~(^p, 0)
 let p = if p0 == 63 { 0 } else { p0 + 1 }
 let old: [F32; 64] = prev~(^b)
 let b = put(old, p, x)
 old[0]
}
@export
pub flow h_const(x: F32 at sample) -> F32 at sample {
 let p0: U32 = prev~(^p, 0)
 let p = if p0 == 63 { 0 } else { p0 + 1 }
 let old: [F32; 64] = prev~(^b)
 let b = put(old, p, x)
 old[LEN - 1]
}
@export
pub fn f_top(x: F32, p: U32) -> F32 {
 var b = [1.0; 64]
 let old = b
 let next = put(old, p, x)
 let y = old[p]
 b = next
 y + b[0]
}
@export
pub fn f_loop(x: F32, p: U32) -> F32 {
 var b = [1.0; 64]
 var t = 0.0
 for _ in 0 ..< 4 {
  let old = b
  let next = put(old, p, x)
  let y = old[p]
  b = next
  t = t + y
 }
 t + b[0]
}
@export
pub fn e_loop(x: F32, p: U32) -> F32 {
 var b = [1.0; 64]
 var t = 0.0
 for _ in 0 ..< 4 {
  let old = b
  let next = put(old, p, x)
  let y = old[p]
  let z = old[0]
  b = next
  t = t + y + z
 }
 t + b[0]
}
@export
pub fn f_arm(x: F32, p: U32) -> F32 {
 var b = [1.0; 64]
 var t = 0.0
 if x > 0.0 {
  let old = b
  let next = put(old, p, x)
  let y = old[p]
  b = next
  t = y
 }
 t + b[0]
}
@export
pub fn e_arm(x: F32, p: U32) -> F32 {
 var b = [1.0; 64]
 var t = 0.0
 if x > 0.0 {
  let old = b
  let next = put(old, p, x)
  let y = old[p]
  let z = old[0]
  b = next
  t = y + z
 }
 t + b[0]
}
@export
pub fn f_for(x: F32) -> F32 {
 var b = [1.0; 64]
 var t = 0.0
 for i in 0 ..< 4 {
  let old = b
  let next = put(old, i, x)
  let y = old[i]
  b = next
  t = t + y
 }
 t + b[0]
}
@export
pub fn e_for(x: F32) -> F32 {
 var b = [1.0; 64]
 var t = 0.0
 for i in 0 ..< 4 {
  let old = b
  let next = put(old, i, x)
  let y = old[i]
  let z = old[0]
  b = next
  t = t + y + z
 }
 t + b[0]
}
@export
pub fn h_var(x: F32, p: U32) -> F32 {
 var b = [1.0; 64]
 var j = p
 let old = b
 let next = put(old, p, x)
 let y = old[j]
 j = 0
 b = next
 y + b[j]
}
"#;

const K4_P4_COPIES: &[(&str, usize)] = &[("h_guard", 0), ("h_cond", 0), ("e_guard", 0), ("h_panic", 0)];

const K4_P4: &str = r#"
rt fn put(b: [F32; 64], p: U32, x: F32) -> [F32; 64] {
  var o = b
  o[p] = x
  o
}
@export
pub fn h_guard(x: F32, p: U32) -> F32 {
 var b = [1.0; 64]
 if p >= 64 { return 0.0 }
 let old = b
 let next = put(old, p, x)
 let y = old[p]
 b = next
 y + b[0]
}
@export
pub fn e_guard(x: F32, p: U32) -> F32 {
 var b = [1.0; 64]
 if p >= 64 { return 0.0 }
 let old = b
 let next = put(old, p, x)
 let y = old[p]
 let z = old[0]
 b = next
 y + z + b[0]
}
@export
pub fn h_cond(x: F32, p: U32) -> F32 {
 var b = [1.0; 64]
 var t = 0.0
 if p < 64 {
  let old = b
  let next = put(old, p, x)
  let y = old[p]
  b = next
  t = y
 }
 t + b[0]
}
@export
pub fn h_panic(x: F32, p: U32) -> F32 {
 var b = [1.0; 64]
 let old = b
 let next = put(old, p, x)
 if p >= 64 { panic("no") }
 let y = old[p]
 b = next
 y + b[0]
}
"#;

const K4_X7_COPIES: &[(&str, usize)] = &[("t2", 0), ("t3", 2), ("t4", 1), ("t5", 0), ("t6", 0), ("e6", 0)];

const K4_X7: &str = r#"
rt fn put(b: [F32; 64], p: U32, x: F32) -> [F32; 64] {
  var o = b
  o[p] = x
  o
}
pub fn t2(inout s: [F32; 64], p: U32, i: U32, x: F32) -> F32 {
 let old = s
 let next = put(old, p, x)
 let y = old[i]
 s = next
 y
}
@export
pub fn t3(x: F32, p: U32) -> F32 {
 var b = [1.0; 64]
 var t = 0.0
 let old = b
 if x > 0.0 {
  let next = put(old, p, x)
  let y = old[p]
  b = next
  t = y
 }
 t + b[0]
}
pub fn t4(inout i: U32, x: F32, p: U32) -> F32 {
 var b = [1.0; 64]
 let old = b
 let next = put(old, p, x)
 let y = old[i]
 b = next
 i = i + 1
 y + b[0]
}
@export
pub fn t5(x: F32, p: U32) -> F32 {
 var b = [1.0; 64]
 var t = 0.0
 if x > 0.0 {
  let k = p % 64
  let old = b
  let next = put(old, p, x)
  let y = old[k]
  b = next
  t = y
 }
 t + b[0]
}
@export
pub fn t6(x: F32, p: U32) -> F32 {
 var b = [1.0; 64]
 var t = 0.0
 var j: U32 = 0
 while j < 8 {
  let k = j
  let old = b
  let next = put(old, p, x)
  let y = old[k]
  b = next
  t = t + y
  j = j + 1
 }
 t + b[0]
}
@export
pub fn e6(x: F32, p: U32) -> F32 {
 var b = [1.0; 64]
 var t = 0.0
 var j: U32 = 0
 while j < 8 {
  let k = j
  let old = b
  let next = put(old, p, x)
  let y = old[k]
  let z = old[0]
  b = next
  t = t + y + z
  j = j + 1
 }
 t + b[0]
}
@export
pub fn use_t(x: F32, p: U32) -> F32 {
 var s = [1.0; 64]
 var i: U32 = 1
 t2(inout s, p, 1, x) + t4(inout i, x, p)
}
"#;

const K4_ADV_COPIES: &[(&str, usize)] = &[("s8", 0), ("g1", 0), ("g2", 0), ("g3", 0), ("h3", 0), ("h5", 1), ("h6", 1)];

const K4_ADV: &str = r#"
const N: U32 = 4096
rt fn put(a: [F32; N], p: U32, x: F32) -> [F32; N] {
  var o = a
  o[p] = x
  o
}
@export
pub fn s8(p: U32, i: U32, j: U32, x: F32, c: Bool) -> F32 {
  var a = [1.0; N]
  var t: F32 = 0.0
  if c {
    let old = a
    let b = put(old, p, x)
    let y = old[i]
    let z = old[j]
    a = b
    t = y + z
  }
  t + a[0]
}
@export
pub fn g1(p: U32, i: U32, x: F32) -> F32 {
  var a = [1.0; N]
  let old = a
  let b = put(old, p, x)
  assert(i < N)
  let y = old[i]
  a = b
  y + a[0]
}
@export
pub fn g2(p: U32, i: U32, x: F32) -> F32 {
  var a = [1.0; N]
  let old = a
  let b = put(old, p, x)
  assert(i < N)
  let y = old[i]
  let z = old[i]
  a = b
  y + z + a[0]
}
@export
pub fn g3(p: U32, i: U32, x: F32) -> F32 {
  var a = [1.0; N]
  let old = a
  let b = put(old, p, x)
  let y = if i < N { old[i] } else { 0.0 }
  let z = if i < N { old[i] } else { 1.0 }
  a = b
  y + z + a[0]
}
@export
pub fn h3(p: U32, i: U32, x: F32) -> F32 {
  var a = [1.0; N]
  assert(i < N)
  let old = a
  let b = put(old, p, x)
  let y = old[i]
  let z = old[i]
  a = b
  y + z + a[0]
}
@export
pub fn h5(p: U32, x: F32) -> F32 {
  var a = [1.0; N]
  var j: U32 = 0
  j = p + 1
  let old = a
  let b = put(old, p, x)
  let y = old[j]
  a = b
  j = j + 1
  y + a[0] + a[j]
}
@export
pub fn h6(p: U32, x: F32) -> F32 {
  var a = [1.0; N]
  var j: U32 = 0
  var t: F32 = 0.0
  while j < 8 {
    let old = a
    let b = put(old, p, x)
    let y = old[j]
    a = b
    t = t + y
    j = j + 1
  }
  t + a[0]
}
"#;

const K4_CALLEE_COPIES: &[(&str, usize)] = &[
    ("f_push_b", 0),
    ("f_push_n", 0),
    ("f_eight", 0),
    ("run_pc", 0),
    ("f_nine", 0),
    ("d4", 0),
    ("f_push_g", 2),
    ("f_push_i", 2),
    ("fa", 2),
];

const K4_CALLEE: &str = r#"
pub struct Pos: Default { w: U32 }
pub struct Ring: Default { buf: [F32; 4], w: U32, pos: Pos }
rt fn push_b(r: Ring, x: F32) -> Ring {
  var o = r
  o.buf[r.w] = x
  o.w = (r.w + 1) % 4
  o
}
rt fn next(i: U32) -> U32 { (i + 1) % 4 }
rt fn push_n(r: Ring, x: F32) -> Ring {
  var o = r
  o.pos.w = next(r.pos.w)
  if x != 0.0 { o.buf[r.pos.w] = x }
  o
}
rt fn get_w(r: Ring) -> U32 { r.w }
rt fn push_g(r: Ring, x: F32) -> Ring {
  var o = r
  o.buf[0] = x
  o.w = get_w(r)
  o
}
rt fn push_i(r: Ring, x: F32, p: U32) -> Ring {
  var o = r
  o.buf[0] = x
  o.w = U32.trunc_sat(r.buf[p])
  o
}
pub struct Many: Default { a: U32, b: U32, c: U32, d: U32, e: U32, f: U32, g: U32, h: U32, i: U32 }
rt fn eight(r: Many) -> Many {
 var o = r
 o.a = r.a + r.b + r.c + r.d + r.e + r.f + r.g + r.h
 o
}
rt fn nine(r: Many) -> Many {
 var o = r
 o.a = r.a + r.b + r.c + r.d + r.e + r.f + r.g + r.h + r.i
 o
}
@export
pub flow f_push_b(x: F32 at sample) -> F32 at sample {
  let r = push_b(prev~(^r), x)
  r.buf[(r.w + 3) % 4]
}
@export
pub flow f_push_n(x: F32 at sample) -> F32 at sample {
  let r = push_n(prev~(^r), x)
  r.buf[(r.w + 3) % 4]
}
@export
pub flow f_push_g(x: F32 at sample) -> F32 at sample {
  let r = push_g(prev~(^r), x)
  r.buf[(r.w + 3) % 4]
}
@export
pub flow f_push_i(x: F32 at sample) -> F32 at sample {
  let r = push_i(prev~(^r), x, 1)
  r.buf[(r.w + 3) % 4]
}
@export
pub flow f_eight(x: F32 at sample) -> U32 at sample {
  let r = eight(prev~(^r))
  r.a
}
@export
pub flow f_nine(x: F32 at sample) -> U32 at sample {
  let r = nine(prev~(^r))
  r.a
}
pub struct R2 { buf: [F32; 4], n: U32, c: Char }
rt fn pc(r: R2, x: F32) -> R2 {
  var o = r
  o.buf[0] = x
  o.c = r.c
  o.n = r.n + 1
  o
}
@export
pub fn run_pc(x: F32) -> U32 {
  let r = R2 { buf: [0.0; 4], n: 1, c: 'a' }
  let s = pc(r, x)
  s.n
}
pub struct Line: Default { buf: [F32; 4096], w: U32, g: F32 }
rt fn push_el(l: Line, x: F32) -> Line {
  var n = l
  n.buf[n.w] = x + l.buf[0]
  n.w = (n.w + 1) % 4096
  n
}
@export
pub flow d4(x: F32 at sample) -> F32 at sample {
  let old = prev~(^line)
  let line = push_el(old, x)
  line.g
}
pub struct Line64: Default { buf: [F32; 64], w: U32 }
rt fn push64(l: Line64, x: F32) -> Line64 {
  var n = l
  n.buf[n.w] = x
  n.w = (n.w + 1) % 64
  n
}
rt fn setw(l: Line64, k: U32) -> Line64 {
  var n = l
  n.w = k
  n
}
rt fn wrap_after(l: Line64, x: F32) -> Line64 {
  let n = push64(l, x)
  let k = l.w
  setw(n, k)
}
@export
pub flow fa(x: F32 at sample) -> F32 at sample {
  let line = wrap_after(prev~(^line), x)
  line.buf[0]
}
"#;

const K4_MISS_COPIES: &[(&str, usize)] = &[("miss2", 0), ("rare2", 0)];

/// Constant indices out of range alone in their module: nothing else waits for evaluation.
const K4_MISS: &str = r#"
rt fn put(a: [U32; 64], p: U32) -> [U32; 64] {
 var o = a
 o[p] = 9
 o
}
const BAD: U32 = 64
@export
pub fn miss2(p: U32) -> U32 {
 var a = [1; 64]
 let old = a
 let b = put(old, p)
 let y = old[BAD]
 let z = old[0]
 a = b
 y + z + a[p]
}
@export
pub fn rare2(p: U32, c: Bool) -> U32 {
 var a = [1; 64]
 var d = [2; 64]
 let old = a
 let b = put(old, p)
 let y = if c { old[BAD] } else { old[1] }
 let z = old[0]
 a = b
 let o2 = d
 let b2 = put(o2, p)
 let y2 = o2[1] + o2[2]
 d = b2
 y + z + a[p] + y2 + d[p]
}
"#;

const K4_MISS_PAIR_COPIES: &[(&str, usize)] = &[("hit1", 0), ("miss1", 0), ("miss2", 0), ("rare2", 0)];

/// The same with a saved read of one element that waits for its constant (`hit1`, `miss1`).
const K4_MISS_PAIR: &str = r#"
rt fn put(a: [U32; 64], p: U32) -> [U32; 64] {
 var o = a
 o[p] = 9
 o
}
const K: U32 = 5
const BAD: U32 = 64
@export
pub fn hit1(p: U32) -> U32 {
 var a = [1; 64]
 let old = a
 let b = put(old, p)
 let y = old[K]
 a = b
 y + a[p]
}
@export
pub fn miss1(p: U32) -> U32 {
 var a = [1; 64]
 let old = a
 let b = put(old, p)
 let y = old[BAD]
 a = b
 y + a[p]
}
@export
pub fn miss2(p: U32) -> U32 {
 var a = [1; 64]
 let old = a
 let b = put(old, p)
 let y = old[BAD]
 let z = old[0]
 a = b
 y + z + a[p]
}
@export
pub fn rare2(p: U32, c: Bool) -> U32 {
 var a = [1; 64]
 var d = [2; 64]
 let old = a
 let b = put(old, p)
 let y = if c { old[BAD] } else { old[1] }
 let z = old[0]
 a = b
 let o2 = d
 let b2 = put(o2, p)
 let y2 = o2[1] + o2[2]
 d = b2
 y + z + a[p] + y2 + d[p]
}
"#;

const K4F_COPIES: &[(&str, usize)] =
    &[("e_sum", 1), ("e_let", 0), ("e_const", 0), ("e_callee", 2), ("two", 0), ("rd", 1)];

/// M11-02 K4f: a site that runs no time proves any index, not one read before the write.
const K4F: &str = r#"
const N: U32 = 8
rt fn put(m: [F32; N], i: U32, x: F32) -> [F32; N] {
  var n = m
  n[i] = x
  n
}
@export
pub fn e_sum(i: U32, k: U32) -> F32 {
  var s = [2.0; N]
  let old = s
  let new = put(old, i, 1.0)
  var y: F32 = 5.0
  let n: U32 = 1
  for j in 1 ..< n {
    y = y + old[k] + F32.from(j)
  }
  s = new
  y * 10.0 + s[i]
}
@export
pub fn e_let(i: U32, k: U32) -> F32 {
  var s = [2.0; N]
  let old = s
  let new = put(old, i, 1.0)
  var y: F32 = 5.0
  let a: U32 = 0
  for _ in a ..< k % 1 {
    let v = old[k]
    y = y + v
  }
  s = new
  y * 10.0 + s[i]
}
@export
pub fn e_const(i: U32, k: U32) -> F32 {
  var s = [2.0; N]
  let old = s
  let new = put(old, i, 1.0)
  var y: F32 = 5.0
  let a: U32 = 8
  for _ in a ..< k % 4 {
    let v = old[64]
    y = y + v
  }
  s = new
  y * 10.0 + s[i]
}
rt fn clear_at(b: [F32; N], k: U32, z: U32) -> [F32; N] {
  var r = b
  var y: F32 = 0.0
  let a: U32 = 0
  for _ in a ..< z % 1 {
    y = y + b[k]
  }
  r[0] = y
  r
}
@export
pub fn e_callee(k: U32, z: U32) -> F32 {
  var s = [2.0; N]
  s = clear_at(s, k, z)
  s[0] + s[1]
}
@export
pub fn two(i: U32, j: U32, k: U32) -> F32 {
  var s = [1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0, 8.0]
  let old = s
  let new = put(old, i, 100.0)
  let a = old[j]
  let b = old[k]
  s = new
  a * 10.0 + b + s[i]
}
pub struct L { c: [Char; 4], w: U32 }
rt fn put_w(l: L, x: U32) -> L {
  var n = l
  n.w = x
  n
}
@export
pub fn rd(k: U32) -> U32 {
  var s = L { c: ['a', 'b', 'c', 'd'], w: 0 }
  let old = s
  let new = put_w(old, 1)
  let a = old.c[k]
  s = new
  if s.w == 1 && a == 'c' { 1 } else { 0 }
}
"#;

/// M11-02 U3: the copies of one run of each root for the forms of a Copy aggregate taken by
/// `move` (R-664): returned written, returned in an arm or a literal, in a tuple or a field,
/// two `move`s, a wrapper, a chain of `move self`, a function value, `map_err`, `unwrap`, a
/// `Buf` in a struct (Affine), the ways a writer avoids a copy, and the same forms borrowed.
#[test]
fn copies_of_copy_aggregates_taken_by_move() {
    let (mut got, mut all) = (vec![], vec![]);
    for (src, want) in [
        (U3_NOW, U3_NOW_COPIES),
        (U3_FV, U3_FV_COPIES),
        (U3_S127, U3_S127_COPIES),
        (U3_WK, U3_WK_COPIES),
        (U3_S1, U3_S1_COPIES),
        (U3_S1_SKIP, U3_S1_SKIP_COPIES),
        (U3_MEMO_A, U3_MEMO_A_COPIES),
        (U3_MEMO_C, U3_MEMO_C_COPIES),
        (U3_MEMO_E, U3_MEMO_E_COPIES),
    ] {
        let m = source(src);
        got.extend(want.iter().map(|&(name, _)| (name, run_copies(&m, name))));
        all.extend_from_slice(want);
    }
    assert_eq!(got, all);
}

const U3_NOW_COPIES: &[(&str, usize)] = &[
    ("g_ret", 0),
    ("g_tup", 2),
    ("g_pair", 2),
    ("g_two", 1),
    ("g_cond", 0),
    ("g_arm", 0),
    ("g_lit", 0),
    ("g_id", 0),
    ("g_wrap", 2),
    ("g_arm2", 2),
    ("g_opt", 1),
    ("c_ret", 0),
    ("c_lit", 0),
    ("c_arm", 0),
    ("c_pair", 2),
    ("c_pair2", 1),
    ("c_cond", 0),
    ("c_rec", 3),
    ("c_two", 1),
    ("c_two2", 3),
    ("c_id", 0),
    ("c_wrap", 2),
    ("c_narm", 2),
    ("c_arm2", 2),
    ("c_nlit", 0),
    ("c_npair", 2),
    ("c_other", 1),
    ("c_lit_o", 1),
    ("c_tup", 2),
];

const U3_NOW: &str = r#"
const N: U32 = 8192

pub struct T {
  x: [F32; N],
  pos: U32,
}

pub struct Pair {
  h: T,
  k: F32,
}

impl T {
  rt fn new() -> T { T { x: [0.0; N], pos: 0 } }

  rt fn push(inout self, v: F32) {
    self.x[self.pos] = v
    self.pos = (self.pos + 1) % N
  }
}

pub struct Host {
  h: T,
  p: Pair,
  k: U32,
}

// writers
rt fn w_ret(move h: T, v: F32) -> T {
  h.push!(v)
  h
}

rt fn w_lit(move h: T, v: F32) -> T {
  h.push!(v)
  T { x: h.x, pos: 0 }
}

rt fn w_arm(move h: T, v: F32, c: Bool) -> T {
  h.push!(v)
  if c { h } else { T.new() }
}

rt fn w_tup(move h: T, v: F32) -> (T, F32) {
  h.push!(v)
  (h, v)
}

rt fn w_pair(move h: T, v: F32) -> Pair {
  h.push!(v)
  Pair { h: h, k: v }
}

fn w_rec(move h: T, n: U32) -> T {
  if n == 0 { return h }
  h.push!(1.0)
  w_rec(h, n - 1)
}

rt fn w_two(move a: T, move b: T, v: F32) -> T {
  a.push!(b.x[0])
  b.pos = 0
  a.push!(b.x[b.pos] + v)
  a
}

rt fn w_cond(move h: T, v: F32, c: Bool) -> T {
  if c { h.push!(v) }
  h
}

// non-writers
rt fn n_id(move h: T) -> T { h }

rt fn n_wrap(move h: T, v: F32) -> T { w_ret(h, v) }

rt fn n_arm(move a: T, move b: T, c: Bool) -> T { if c { a } else { b } }

rt fn n_arm2(move h: T, v: F32, c: Bool) -> T { if c { h } else { w_ret(h, v) } }

rt fn n_lit(move h: T) -> T { T { x: h.x, pos: h.pos + 1 } }

rt fn n_pair(move h: T, v: F32) -> Pair { Pair { h: h, k: v } }

rt fn n_opt(move o: Option[T]) -> T {
  match o {
    Some(t) => t,
    None => T.new(),
  }
}

// callers: flow, from prev~
@export
pub flow g_ret(x: F32 at sample) -> F32 at sample {
  let h = w_ret(prev~(^h, T.new()), x)
  h.x[h.pos]
}

@export
pub flow g_tup(x: F32 at sample) -> F32 at sample {
  let (h, y) = w_tup(prev~(^h, T.new()), x)
  h.x[h.pos] + y
}

@export
pub flow g_pair(x: F32 at sample) -> F32 at sample {
  let p = w_pair(prev~(^p, Pair { h: T.new(), k: 0.0 }).h, x)
  p.k
}

@export
pub flow g_two(x: F32 at sample) -> F32 at sample {
  let h = w_two(prev~(^h, T.new()), T.new(), x)
  h.x[h.pos]
}

@export
pub flow g_cond(x: F32 at sample) -> F32 at sample {
  let h = w_cond(prev~(^h, T.new()), x, x > 0.5)
  h.x[h.pos]
}

@export
pub flow g_arm(x: F32 at sample) -> F32 at sample {
  let h = w_arm(prev~(^h, T.new()), x, x > 0.5)
  h.x[h.pos]
}

@export
pub flow g_lit(x: F32 at sample) -> F32 at sample {
  let h = w_lit(prev~(^h, T.new()), x)
  h.x[h.pos]
}

@export
pub flow g_id(x: F32 at sample) -> F32 at sample {
  let h = n_id(prev~(^h, T.new()))
  h.x[h.pos] + x
}

@export
pub flow g_wrap(x: F32 at sample) -> F32 at sample {
  let h = n_wrap(prev~(^h, T.new()), x)
  h.x[h.pos]
}

@export
pub flow g_arm2(x: F32 at sample) -> F32 at sample {
  let h = n_arm2(prev~(^h, T.new()), x, x > 0.5)
  h.x[h.pos]
}

@export
pub flow g_opt(x: F32 at sample) -> F32 at sample {
  let h = n_opt(Some(prev~(^h, T.new())))
  h.x[h.pos] + x
}

// callers: places
pub rt fn c_ret(inout s: Host, v: F32) { s.h = w_ret(s.h, v) }
pub rt fn c_lit(inout s: Host, v: F32) { s.h = w_lit(s.h, v) }
pub rt fn c_arm(inout s: Host, v: F32, c: Bool) { s.h = w_arm(s.h, v, c) }
pub rt fn c_pair(inout s: Host, v: F32) { s.p = w_pair(s.p.h, v) }
pub rt fn c_pair2(inout s: Host, v: F32) { s.p = w_pair(s.h, v) }
pub rt fn c_cond(inout s: Host, v: F32, c: Bool) { s.h = w_cond(s.h, v, c) }
pub fn c_rec(inout s: Host) { s.h = w_rec(s.h, 3) }
pub rt fn c_two(inout s: Host, o: T, v: F32) { s.h = w_two(s.h, o, v) }
pub rt fn c_two2(inout s: Host, v: F32) { s.h = w_two(s.h, s.h, v) }
pub rt fn c_id(inout s: Host) { s.h = n_id(s.h) }
pub rt fn c_wrap(inout s: Host, v: F32) { s.h = n_wrap(s.h, v) }
pub rt fn c_narm(inout s: Host, o: T, c: Bool) { s.h = n_arm(s.h, o, c) }
pub rt fn c_arm2(inout s: Host, v: F32, c: Bool) { s.h = n_arm2(s.h, v, c) }
pub rt fn c_nlit(inout s: Host) { s.h = n_lit(s.h) }
pub rt fn c_npair(inout s: Host, v: F32) { s.p = n_pair(s.p.h, v) }
pub rt fn c_other(inout s: Host, v: F32) { s.p.h = w_ret(s.h, v) }
pub rt fn c_lit_o(inout s: Host, v: F32) { s.p.h = w_lit(s.h, v) }
pub rt fn c_tup(inout s: Host, v: F32) -> F32 {
  let (h, y) = w_tup(s.h, v)
  s.h = h
  y
}
"#;

const U3_FV_COPIES: &[(&str, usize)] =
    &[("fv_ret", 3), ("fv_other", 2), ("chain", 2), ("merr", 1), ("un", 0), ("un2", 0)];

const U3_FV: &str = r#"
const N: U32 = 8192

pub struct T {
  x: [F32; N],
  pos: U32,
}

pub struct E {
  x: [F32; N],
  code: U32,
}

impl T {
  rt fn new() -> T { T { x: [0.0; N], pos: 0 } }

  rt fn push(inout self, v: F32) {
    self.x[self.pos] = v
    self.pos = (self.pos + 1) % N
  }

  rt fn with_pos(move self, p: U32) -> T {
    self.pos = p % N
    self
  }

  rt fn with_head(move self, v: F32) -> T {
    self.x[0] = v
    self
  }

  rt fn both(move self, v: F32) -> T { self.with_pos(3).with_head(v) }
}

pub struct Host {
  h: T,
  k: U32,
}

rt fn w_ret(move h: T, v: F32) -> T {
  h.push!(v)
  h
}

rt fn w_lit(move h: T, v: F32) -> T {
  h.push!(v)
  T { x: h.x, pos: 0 }
}

pub rt fn fv_ret(inout s: Host, v: F32, c: Bool) {
  let f = if c { w_ret } else { w_lit }
  s.h = f.(s.h, v)
}

pub rt fn fv_other(inout s: Host, o: T, v: F32, c: Bool) {
  let f = if c { w_ret } else { w_lit }
  s.h = f.(o, v)
}

pub rt fn chain(inout s: Host, v: F32) { s.h = s.h.both(v) }

pub fn merr(r: Result[U32, E]) -> Result[U32, E] {
  r.map_err(fn(move e: E) -> E {
    e.code = e.code + 1
    e
  })
}

pub rt fn un(o: Option[T]) -> F32 {
  let t = o.unwrap()
  t.x[0]
}

pub rt fn un2(inout s: Host, o: Option[T]) { s.h = o.unwrap() }
"#;

const U3_S127_COPIES: &[(&str, usize)] = &[("a1", 0), ("a2", 0), ("a3", 2)];

const U3_S127: &str = r#"
const N: U32 = 8192

pub struct P {
  x: [F32; N],
  n: U32,
}

pub struct Q {
  b: Buf[F32],
  x: [F32; N],
  n: U32,
}

rt fn eat(move p: P) -> P { P { x: p.x, n: p.n + 1 } }

rt fn eatw(move p: P) -> P {
  p.n = p.n + 1
  P { x: p.x, n: p.n }
}

fn eatq(move q: Q) -> Q {
  q.n = q.n + 1
  q
}

pub rt fn a1(inout p: P) { p = eat(p) }
pub rt fn a2(inout p: P) { p = eatw(p) }
pub fn a3(move q: Q) -> U32 uses {Alloc} {
  q = eatq(move q)
  q.n
}
"#;

const U3_WK_COPIES: &[(&str, usize)] = &[
    ("r_lit", 0),
    ("r_arm", 0),
    ("a_mlit", 0),
    ("a_marm", 0),
    ("a_ilit", 0),
    ("a_iarm", 0),
    ("a_blit", 0),
    ("a_barm", 0),
    ("r_wrap", 2),
    ("a_wrap", 0),
    ("r_pick", 2),
    ("a_pick", 1),
    ("r_eat", 0),
    ("a_eat", 0),
    ("f_lit", 0),
    ("f_mlit", 0),
    ("f_arm", 0),
    ("f_marm", 0),
    ("f_barm", 0),
    ("f_mix", 0),
];

const U3_WK: &str = r#"
const N: U32 = 8192

pub struct T {
  x: [F32; N],
  pos: U32,
}

impl T {
  rt fn new() -> T { T { x: [0.0; N], pos: 0 } }

  rt fn push(inout self, v: F32) {
    self.x[self.pos] = v
    self.pos = (self.pos + 1) % N
  }
}

pub struct Host {
  h: T,
  k: U32,
}

// the forms that regress: a writer with no reuse
rt fn w_lit(move h: T, v: F32) -> T {
  h.push!(v)
  T { x: h.x, pos: 0 }
}

rt fn w_arm(move h: T, v: F32, c: Bool) -> T {
  h.push!(v)
  if c { h } else { T.new() }
}

// way 1: the same by `move`, the result written in the parameter and returned
rt fn m_lit(move h: T, v: F32) -> T {
  h.push!(v)
  h.pos = 0
  h
}

rt fn m_arm(move h: T, v: F32, c: Bool) -> T {
  h.push!(v)
  if !c { h = T.new() }
  h
}

// way 2: by `inout`
rt fn i_lit(inout h: T, v: F32) {
  h.push!(v)
  h.pos = 0
}

rt fn i_arm(inout h: T, v: F32, c: Bool) {
  h.push!(v)
  if !c { h = T.new() }
}

// way 3: the default mode and `var o = h`
rt fn b_lit(h: T, v: F32) -> T {
  var o = h
  o.push!(v)
  o.pos = 0
  o
}

rt fn b_arm(h: T, v: F32, c: Bool) -> T {
  var o = h
  o.push!(v)
  if !c { o = T.new() }
  o
}

// the wrapper and the arms that read only
rt fn w_ret(move h: T, v: F32) -> T {
  h.push!(v)
  h
}
rt fn wrap_m(move h: T, v: F32) -> T { w_ret(h, v) }
rt fn wrap_b(h: T, v: F32) -> T { w_ret(h, v) }
rt fn pick_m(move a: T, move b: T, c: Bool) -> T { if c { a } else { b } }
rt fn pick_b(a: T, b: T, c: Bool) -> T { if c { a } else { b } }
rt fn eat_m(move h: T) -> T { T { x: h.x, pos: h.pos + 1 } }
rt fn eat_i(inout h: T) { h.pos = h.pos + 1 }

pub rt fn r_lit(inout s: Host, v: F32) { s.h = w_lit(s.h, v) }
pub rt fn r_arm(inout s: Host, v: F32, c: Bool) { s.h = w_arm(s.h, v, c) }
pub rt fn a_mlit(inout s: Host, v: F32) { s.h = m_lit(s.h, v) }
pub rt fn a_marm(inout s: Host, v: F32, c: Bool) { s.h = m_arm(s.h, v, c) }
pub rt fn a_ilit(inout s: Host, v: F32) { i_lit(inout s.h, v) }
pub rt fn a_iarm(inout s: Host, v: F32, c: Bool) { i_arm(inout s.h, v, c) }
pub rt fn a_blit(inout s: Host, v: F32) { s.h = b_lit(s.h, v) }
pub rt fn a_barm(inout s: Host, v: F32, c: Bool) { s.h = b_arm(s.h, v, c) }
pub rt fn r_wrap(inout s: Host, v: F32) { s.h = wrap_m(s.h, v) }
pub rt fn a_wrap(inout s: Host, v: F32) { s.h = wrap_b(s.h, v) }
pub rt fn r_pick(inout s: Host, o: T, c: Bool) { s.h = pick_m(s.h, o, c) }
pub rt fn a_pick(inout s: Host, o: T, c: Bool) { s.h = pick_b(s.h, o, c) }
pub rt fn r_eat(inout s: Host) { s.h = eat_m(s.h) }
pub rt fn a_eat(inout s: Host) { eat_i(inout s.h) }

// from prev~
@export
pub flow f_lit(x: F32 at sample) -> F32 at sample {
  let h = w_lit(prev~(^h, T.new()), x)
  h.x[h.pos]
}
@export
pub flow f_mlit(x: F32 at sample) -> F32 at sample {
  let h = m_lit(prev~(^h, T.new()), x)
  h.x[h.pos]
}
@export
pub flow f_arm(x: F32 at sample) -> F32 at sample {
  let h = w_arm(prev~(^h, T.new()), x, x > 0.5)
  h.x[h.pos]
}
@export
pub flow f_marm(x: F32 at sample) -> F32 at sample {
  let h = m_arm(prev~(^h, T.new()), x, x > 0.5)
  h.x[h.pos]
}
@export
pub flow f_barm(x: F32 at sample) -> F32 at sample {
  let h = b_arm(prev~(^h, T.new()), x, x > 0.5)
  h.x[h.pos]
}
// the regressing form under a flow, for the notes of `build`
rt fn mix(p: Host, x: F32) -> Host {
  var q = p
  r_lit(inout q, x)
  q
}
@export
pub flow f_mix(x: F32 at sample) -> F32 at sample {
  let p = mix(prev~(^p, Host { h: T.new(), k: 0 }), x)
  p.h.x[0]
}
"#;

const U3_S1_COPIES: &[(&str, usize)] = &[
    ("g01", 0),
    ("g02", 0),
    ("g03", 1),
    ("g06", 0),
    ("g07", 0),
    ("g11", 2),
    ("g16", 0),
    ("g19", 0),
    ("g10", 0),
    ("c04", 1),
    ("c05", 0),
    ("c06", 0),
    ("c07", 0),
    ("c08", 0),
    ("c09", 0),
    ("c16", 0),
    ("c18", 0),
    ("c20", 2),
    ("c21", 1),
    ("c22", 0),
    ("c23", 2),
    ("c24", 1),
    ("c25", 1),
    ("c26", 2),
    ("c27", 2),
    ("c28", 0),
    ("c29", 0),
];

const U3_S1: &str = r#"
const N: U32 = 8192

pub struct T {
  x: [F32; N],
  pos: U32,
}

impl T {
  rt fn new() -> T { T { x: [0.0; N], pos: 0 } }

  rt fn push(inout self, v: F32) {
    self.x[self.pos] = v
    self.pos = (self.pos + 1) % N
  }

  rt fn with_pos(move self, p: U32) -> T {
    self.pos = p % N
    self
  }

  rt fn with_head(move self, v: F32) -> T {
    self.x[0] = v
    self
  }
}

pub struct Host {
  h: T,
  k: U32,
}

rt fn f01(move h: T, v: F32) -> T {
  h.push!(v)
  h
}

rt fn f02(move h: T) -> F32 { h.x[3] }

rt fn f03(move h: T, v: F32) -> F32 {
  h.push!(v)
  h.x[0]
}

rt fn f06(move h: T, v: F32) -> T {
  h.push!(v)
  T { x: h.x, pos: 0 }
}

rt fn f07(move h: T, v: F32, c: Bool) -> T {
  h.push!(v)
  if c { h } else { T.new() }
}

rt fn f11(move h: T, v: F32) -> T { f01(h, v) }

rt fn f16(move h: T, v: F32) -> T {
  T { x: h.x, pos: h.pos + 1 }
}

rt fn f19(move h: T, v: F32, c: Bool) -> T {
  if c { return h }
  h.push!(v)
  h
}

rt fn f20(move a: T, move b: T, c: Bool) -> T {
  if c { a } else { b }
}

@export
pub flow g01(x: F32 at sample) -> F32 at sample {
  let h = f01(prev~(^h, T.new()), x)
  h.x[h.pos]
}

@export
pub flow g02(x: F32 at sample) -> F32 at sample {
  let h = prev~(^h2, T.new())
  let h2 = f01(h, x)
  f02(h2) + x
}

@export
pub flow g03(x: F32 at sample) -> F32 at sample {
  let h = f01(prev~(^h, T.new()), x)
  f03(h, x)
}

@export
pub flow g06(x: F32 at sample) -> F32 at sample {
  let h = f06(prev~(^h, T.new()), x)
  h.x[h.pos]
}

@export
pub flow g07(x: F32 at sample) -> F32 at sample {
  let h = f07(prev~(^h, T.new()), x, x > 0.5)
  h.x[h.pos]
}

@export
pub flow g11(x: F32 at sample) -> F32 at sample {
  let h = f11(prev~(^h, T.new()), x)
  h.x[h.pos]
}

@export
pub flow g16(x: F32 at sample) -> F32 at sample {
  let h = f16(prev~(^h, T.new()), x)
  h.x[h.pos]
}

@export
pub flow g19(x: F32 at sample) -> F32 at sample {
  let h = f19(prev~(^h, T.new()), x, x > 0.5)
  h.x[h.pos]
}

@export
pub flow g10(x: F32 at sample) -> F32 at sample {
  let h = prev~(^h, T.new()).with_pos(3).with_head(x)
  h.x[h.pos]
}

pub rt fn c04(x: T, v: F32) -> F32 {
  let y = f01(x, v)
  x.x[0] + y.x[0]
}

pub rt fn c05(v: F32) -> F32 {
  var x = T.new()
  x = f01(x, v)
  x = f01(x, v)
  x.x[0]
}

pub rt fn c06(v: F32) -> F32 {
  var x = T.new()
  x = f06(x, v)
  x.x[0]
}

pub rt fn c07(v: F32, c: Bool) -> F32 {
  var x = T.new()
  x = f07(x, v, c)
  x.x[0]
}

pub rt fn c08(v: F32) -> F32 {
  let y = f01(T.new(), v)
  y.x[0]
}

pub rt fn c09(inout s: Host, v: F32) {
  s.h = f01(s.h, v)
}

pub rt fn c16(v: F32) -> F32 {
  var x = T.new()
  x = f16(x, v)
  x.x[0]
}

pub rt fn c18(v: F32, n: U32) -> F32 {
  var x = T.new()
  for _ in 0..<n {
    x = f01(x, v)
  }
  x.x[0]
}

pub rt fn c20(inout s: Host, o: T, c: Bool) {
  s.h = f20(s.h, o, c)
}

pub rt fn c21(inout s: Host, v: F32) -> F32 {
  f03(s.h, v)
}

pub rt fn c22(inout s: Host) -> F32 {
  f02(s.h)
}

pub struct Bank {
  hs: [T; 4],
  k: U32,
}

const K: T = T { x: [0.0; N], pos: 0 }

pub rt fn c23(inout s: Bank, i: U32, v: F32) {
  s.hs[i] = f01(s.hs[i], v)
}

pub rt fn c24(inout s: Bank, c: Bool, v: F32) -> F32 {
  let y = f01(if c { s.hs[0] } else { s.hs[1] }, v)
  y.x[0]
}

pub rt fn c25(v: F32) -> F32 {
  let y = f01(K, v)
  y.x[0]
}

pub rt fn c26(inout s: Bank, v: F32) {
  for i in 0..<4 {
    s.hs[i] = f01(s.hs[i], v)
  }
}

pub rt fn c27(inout s: Host, v: F32) {
  let old = s.h
  s.h = f01(old, v)
  s.k = old.pos
}

pub rt fn c28(inout s: Host, v: F32) {
  s.h = s.h.with_pos(3).with_head(v)
}

pub rt fn c29(inout s: Host, v: F32, c: Bool) {
  if c { s.h = f01(s.h, v) }
}
"#;

const U3_S1_SKIP_COPIES: &[(&str, usize)] = &[
    ("g01", 0),
    ("g02", 0),
    ("g03", 1),
    ("g06", 0),
    ("g07", 0),
    ("g11", 0),
    ("g16", 2),
    ("g19", 0),
    ("g10", 0),
    ("c04", 1),
    ("c05", 0),
    ("c06", 0),
    ("c07", 0),
    ("c08", 0),
    ("c09", 0),
    ("c16", 2),
    ("c18", 0),
    ("c20", 1),
    ("c21", 1),
    ("c22", 0),
    ("c23", 2),
    ("c24", 1),
    ("c25", 1),
    ("c26", 2),
    ("c27", 2),
    ("c28", 0),
    ("c29", 0),
];

const U3_S1_SKIP: &str = r#"
const N: U32 = 8192

pub struct T {
  x: [F32; N],
  pos: U32,
}

impl T {
  rt fn new() -> T { T { x: [0.0; N], pos: 0 } }

  rt fn push(inout self, v: F32) {
    self.x[self.pos] = v
    self.pos = (self.pos + 1) % N
  }

  rt fn with_pos(self, p: U32) -> T {
    var me = self
    me.pos = p % N
    me
  }

  rt fn with_head(self, v: F32) -> T {
    var me = self
    me.x[0] = v
    me
  }
}

pub struct Host {
  h: T,
  k: U32,
}

rt fn f01(h0: T, v: F32) -> T {
  var h = h0
  h.push!(v)
  h
}

rt fn f02(h: T) -> F32 { h.x[3] }

rt fn f03(h0: T, v: F32) -> F32 {
  var h = h0
  h.push!(v)
  h.x[0]
}

rt fn f06(h0: T, v: F32) -> T {
  var h = h0
  h.push!(v)
  T { x: h.x, pos: 0 }
}

rt fn f07(h0: T, v: F32, c: Bool) -> T {
  var h = h0
  h.push!(v)
  if c { h } else { T.new() }
}

rt fn f11(h: T, v: F32) -> T { f01(h, v) }

rt fn f16(h: T, v: F32) -> T {
  T { x: h.x, pos: h.pos + 1 }
}

rt fn f19(h0: T, v: F32, c: Bool) -> T {
  var h = h0
  if c { return h }
  h.push!(v)
  h
}

rt fn f20(a: T, b: T, c: Bool) -> T {
  if c { a } else { b }
}

@export
pub flow g01(x: F32 at sample) -> F32 at sample {
  let h = f01(prev~(^h, T.new()), x)
  h.x[h.pos]
}

@export
pub flow g02(x: F32 at sample) -> F32 at sample {
  let h = prev~(^h2, T.new())
  let h2 = f01(h, x)
  f02(h2) + x
}

@export
pub flow g03(x: F32 at sample) -> F32 at sample {
  let h = f01(prev~(^h, T.new()), x)
  f03(h, x)
}

@export
pub flow g06(x: F32 at sample) -> F32 at sample {
  let h = f06(prev~(^h, T.new()), x)
  h.x[h.pos]
}

@export
pub flow g07(x: F32 at sample) -> F32 at sample {
  let h = f07(prev~(^h, T.new()), x, x > 0.5)
  h.x[h.pos]
}

@export
pub flow g11(x: F32 at sample) -> F32 at sample {
  let h = f11(prev~(^h, T.new()), x)
  h.x[h.pos]
}

@export
pub flow g16(x: F32 at sample) -> F32 at sample {
  let h = f16(prev~(^h, T.new()), x)
  h.x[h.pos]
}

@export
pub flow g19(x: F32 at sample) -> F32 at sample {
  let h = f19(prev~(^h, T.new()), x, x > 0.5)
  h.x[h.pos]
}

@export
pub flow g10(x: F32 at sample) -> F32 at sample {
  let h = prev~(^h, T.new()).with_pos(3).with_head(x)
  h.x[h.pos]
}

pub rt fn c04(x: T, v: F32) -> F32 {
  let y = f01(x, v)
  x.x[0] + y.x[0]
}

pub rt fn c05(v: F32) -> F32 {
  var x = T.new()
  x = f01(x, v)
  x = f01(x, v)
  x.x[0]
}

pub rt fn c06(v: F32) -> F32 {
  var x = T.new()
  x = f06(x, v)
  x.x[0]
}

pub rt fn c07(v: F32, c: Bool) -> F32 {
  var x = T.new()
  x = f07(x, v, c)
  x.x[0]
}

pub rt fn c08(v: F32) -> F32 {
  let y = f01(T.new(), v)
  y.x[0]
}

pub rt fn c09(inout s: Host, v: F32) {
  s.h = f01(s.h, v)
}

pub rt fn c16(v: F32) -> F32 {
  var x = T.new()
  x = f16(x, v)
  x.x[0]
}

pub rt fn c18(v: F32, n: U32) -> F32 {
  var x = T.new()
  for _ in 0..<n {
    x = f01(x, v)
  }
  x.x[0]
}

pub rt fn c20(inout s: Host, o: T, c: Bool) {
  s.h = f20(s.h, o, c)
}

pub rt fn c21(inout s: Host, v: F32) -> F32 {
  f03(s.h, v)
}

pub rt fn c22(inout s: Host) -> F32 {
  f02(s.h)
}

pub struct Bank {
  hs: [T; 4],
  k: U32,
}

const K: T = T { x: [0.0; N], pos: 0 }

pub rt fn c23(inout s: Bank, i: U32, v: F32) {
  s.hs[i] = f01(s.hs[i], v)
}

pub rt fn c24(inout s: Bank, c: Bool, v: F32) -> F32 {
  let y = f01(if c { s.hs[0] } else { s.hs[1] }, v)
  y.x[0]
}

pub rt fn c25(v: F32) -> F32 {
  let y = f01(K, v)
  y.x[0]
}

pub rt fn c26(inout s: Bank, v: F32) {
  for i in 0..<4 {
    s.hs[i] = f01(s.hs[i], v)
  }
}

pub rt fn c27(inout s: Host, v: F32) {
  let old = s.h
  s.h = f01(old, v)
  s.k = old.pos
}

pub rt fn c28(inout s: Host, v: F32) {
  s.h = s.h.with_pos(3).with_head(v)
}

pub rt fn c29(inout s: Host, v: F32, c: Bool) {
  if c { s.h = f01(s.h, v) }
}
"#;

const U3_MEMO_A_COPIES: &[(&str, usize)] = &[
    ("t01", 0),
    ("t02", 0),
    ("t03", 0),
    ("t08", 0),
    ("t09", 0),
    ("t10", 1),
    ("t11", 1),
    ("t13", 1),
    ("t15", 0),
    ("t16", 0),
    ("t17", 0),
    ("t19", 0),
    ("t23", 2),
    ("t25", 2),
    ("caller14", 1),
];

const U3_MEMO_A: &str = r#"
const N: U32 = 8192

struct History {
  x: [F32; N],
  pos: U32,
}

struct Pair {
  h: History,
  k: F32,
}

struct P2 {
  a: F32,
  b: F32,
}

impl History {
  rt fn new() -> History { History { x: [0.0; N], pos: 0 } }

  rt fn push(inout self, v: F32) {
    self.x[self.pos] = v
    self.pos = (self.pos + 1) % N
  }

  rt fn rewound(move self) -> History {
    self.pos = 0
    self
  }
}

// f01 R-664
rt fn by_move(move h: History, v: F32) -> History {
  h.push!(v)
  h
}

// f02 arms: the moved value or a new one
rt fn arm_new(move h: History, v: F32) -> History {
  h.push!(v)
  if v > 0.0 { h } else { History.new() }
}

// f03 a field only
rt fn field_only(move h: History) -> History {
  h.pos = 0
  h
}

// f08 result built from the fields: no reuse
rt fn lit(move h: History) -> History {
  h.pos = 1
  History { x: h.x, pos: h.pos + 1 }
}

// f11 read only
rt fn sum2(move h: History) -> F32 {
  h.x[0] + h.x[1]
}

// f12 written, a scalar returned
rt fn wr(move h: History, v: F32) -> F32 {
  h.push!(v)
  h.x[0]
}

// f13 two move params
rt fn two(move a: History, move b: History) -> F32 {
  a.push!(1.0)
  a.x[0] + b.x[1]
}

// f14 move and inout of the same storage through a local
rt fn put(inout s: Pair, move a: History) {
  s.k = a.x[0]
  s.h.pos = a.pos
}

rt fn caller14(inout s: Pair) {
  let a = s.h
  put(inout s, a)
}

// f15 an array
rt fn arr(move a: [F32; N], v: F32) -> [F32; N] {
  a[0] = v
  a
}

// f17 generic
rt fn idm[T](move v: T) -> T {
  v
}

// f19 small
rt fn small(move p: P2) -> P2 {
  p.a = 1.0
  p
}

// f23 var o = h inside
rt fn both(move h: History, v: F32) -> History {
  var o = h
  o.push!(v)
  o
}

// f24 the borrowed form of R-664 (reference)
rt fn by_borrow(h: History, v: F32) -> History {
  var o = h
  o.push!(v)
  o
}

// f25 arms: the moved value or a write of it
rt fn arm_push(move h: History, v: F32) -> History {
  if v > 0.0 { h } else { by_move(h, v) }
}

@export
pub flow t01(x: F32 at sample) -> F32 at sample {
  let h = by_move(prev~(^h, History.new()), x)
  h.x[h.pos]
}

@export
pub flow t02(x: F32 at sample) -> F32 at sample {
  let h = arm_new(prev~(^h, History.new()), x)
  h.x[h.pos]
}

@export
pub flow t03(x: F32 at sample) -> F32 at sample {
  let h = field_only(prev~(^h, History.new()))
  h.x[h.pos] + x
}

@export
pub flow t08(x: F32 at sample) -> F32 at sample {
  let h = lit(prev~(^h, History.new()))
  h.x[h.pos] + x
}

@export
pub flow t09(x: F32 at sample) -> F32 at sample {
  let p = prev~(^h, History.new())
  let h = by_move(p, x)
  h.x[h.pos] + p.x[0]
}

@export
pub flow t10(x: F32 at sample) -> F32 at sample {
  let h = by_move(History.new(), x)
  h.x[h.pos]
}

@export
pub flow t11(x: F32 at sample) -> F32 at sample {
  let h = by_borrow(prev~(^h, History.new()), x)
  sum2(h) + wr(h, x)
}

@export
pub flow t13(x: F32 at sample) -> F32 at sample {
  let h = by_borrow(prev~(^h, History.new()), x)
  two(h, h)
}

@export
pub flow t15(x: F32 at sample) -> F32 at sample {
  let a = arr(prev~(^a, [0.0; N]), x)
  a[1]
}

@export
pub flow t16(x: F32 at sample) -> F32 at sample {
  let h = by_borrow(prev~(^h, History.new()), x).rewound()
  h.x[0]
}

@export
pub flow t17(x: F32 at sample) -> F32 at sample {
  let h = idm(by_borrow(prev~(^h, History.new()), x))
  h.x[0]
}

@export
pub flow t19(x: F32 at sample) -> F32 at sample {
  let p = small(prev~(^p, P2 { a: 0.0, b: 0.0 }))
  p.b + x
}

@export
pub flow t23(x: F32 at sample) -> F32 at sample {
  let h = both(prev~(^h, History.new()), x)
  h.x[h.pos]
}

@export
pub flow t25(x: F32 at sample) -> F32 at sample {
  let h = arm_push(prev~(^h, History.new()), x)
  h.x[h.pos]
}
"#;

const U3_MEMO_C_COPIES: &[(&str, usize)] = &[
    ("upd", 0),
    ("upd_ro", 0),
    ("upd_var", 1),
    ("upd_push", 1),
    ("drive_f", 1),
    ("drive_c", 1),
    ("mix", 3),
    ("use_holder", 2),
    ("tw", 1),
    ("tf", 2),
    ("tc", 2),
    ("tr", 3),
];

const U3_MEMO_C: &str = r#"
const N: U32 = 8192

struct History {
  x: [F32; N],
  pos: U32,
}

struct Pair {
  h: History,
  k: F32,
}

struct Holder {
  buf: Buf[F32],
  pos: U32,
}

impl History {
  rt fn new() -> History { History { x: [0.0; N], pos: 0 } }

  rt fn push(inout self, v: F32) {
    self.x[self.pos] = v
    self.pos = (self.pos + 1) % N
  }
}

rt fn by_move(move h: History, v: F32) -> History {
  h.push!(v)
  h
}

rt fn lit(move h: History) -> History {
  h.pos = 1
  History { x: h.x, pos: h.pos + 1 }
}

rt fn ro(move h: History) -> History {
  History { x: h.x, pos: h.pos + 1 }
}

rt fn wrs(move h: History) -> F32 {
  h.push!(1.0)
  h.x[0]
}

// R2a: a place of an inout, written, no reuse
rt fn upd(inout s: Pair) {
  s.h = lit(s.h)
}

// R2a': read only callee
rt fn upd_ro(inout s: Pair) {
  s.h = ro(s.h)
}

// R2b: a var
rt fn upd_var(h0: History) -> F32 {
  var v = h0
  v = lit(v)
  v.x[0]
}

// the R-664 form on an inout
rt fn upd_push(inout s: Pair, x: F32) {
  s.h = by_move(s.h, x)
}

// a function value
rt fn apply(f: rt fn(move History, F32) -> History, h: History, x: F32) -> History {
  f.(h, x)
}

// a closure
rt fn applyc(f: rt fn!(move History, F32) -> History, h: History, x: F32) -> History {
  f.(h, x)
}

rt fn drive_f(h: History, x: F32) -> History {
  apply(by_move, h, x)
}

rt fn drive_c(h: History, x: F32) -> History {
  applyc(fn(move g: History, v: F32) -> History {
    g.push!(v + x)
    g
  }, h, x)
}

rt fn mix(p: Pair, x: F32) -> Pair {
  var q = p
  upd(inout q)
  upd_ro(inout q)
  upd_push(inout q, x)
  q.k = q.k + upd_var(q.h) + wrs(q.h)
  q
}

// Affine: Buf in a struct (not Copy)
fn take_holder(move b: Holder) -> Holder {
  b.pos = 1
  b
}

fn use_holder() -> U32 uses {Alloc} {
  let b = Holder { buf: Buf.zeroed(4), pos: 0 }
  let c = take_holder(move b)
  c.pos
}

flow step(x: F32 at sample) -> F32 at sample {
  let h = by_move(prev~(^h, History.new()), x)
  h.x[h.pos]
}

@export
pub flow tw(x: F32 at sample) -> F32 at sample {
  let n = (prev~(^n, 0) + 1) % 48
  step~(x).when~(n == 47)
}

@export
pub flow tf(x: F32 at sample) -> F32 at sample {
  let h = drive_f(prev~(^h, History.new()), x)
  h.x[h.pos]
}

@export
pub flow tc(x: F32 at sample) -> F32 at sample {
  let h = drive_c(prev~(^h, History.new()), x)
  h.x[h.pos]
}

@export
pub flow tr(x: F32 at sample) -> F32 at sample {
  let p = mix(prev~(^p, Pair { h: History.new(), k: 0.0 }), x)
  p.k
}
"#;

const U3_MEMO_E_COPIES: &[(&str, usize)] = &[("te", 3)];

const U3_MEMO_E: &str = r#"
const N: U32 = 8192

struct History {
  x: [F32; N],
  pos: U32,
}

struct Pair {
  h: History,
  k: F32,
}

struct Holder {
  buf: Buf[F32],
  pos: U32,
}

impl History {
  rt fn new() -> History { History { x: [0.0; N], pos: 0 } }

  rt fn push(inout self, v: F32) {
    self.x[self.pos] = v
    self.pos = (self.pos + 1) % N
  }
}

rt fn idg[T: ?Dup](move v: T) -> T {
  v
}

rt fn outer[T: ?Dup](move a: T) -> T {
  idg(move a)
}

rt fn opt(o: Option[History]) -> History {
  o.unwrap()
}

@export
pub flow te(x: F32 at sample) -> F32 at sample {
  let h = outer(prev~(^h, History.new()))
  let k = opt(Some(h))
  h.x[0] + x + k.x[1]
}
"#;

/// M11-02 U3c: the copies of one run of each root for the forms of a callee that takes an aggregate
/// by `move`, writes it and returns a new value, an arm or a literal of its own fields (the table of
/// the design, stage 2, and the forms of the memo: a reset arm, a literal reading its own fields, a
/// new aggregate field, a `match`, an early return, `var n = l`), and the forms it leaves (a read of
/// another parameter, two `move`s, an arm not written, a literal of new fields, a local not a parameter).
#[test]
fn copies_of_callees_that_write_a_move_and_return_a_new_value() {
    let (mut got, mut all) = (vec![], vec![]);
    for (src, want) in [
        (U3C_MEMO, U3C_MEMO_COPIES),
        (U3C_MEMO_E, U3C_MEMO_E_COPIES),
        (U3C_P1, U3C_P1_COPIES),
        (U3C_P3, U3C_P3_COPIES),
        (U3C_P4, U3C_P4_COPIES),
        (U3C_K1, U3C_K1_COPIES),
        (U3CF_S, U3CF_S_COPIES),
        (U3CF_K5, U3CF_K5_COPIES),
        (U3CF_NEST, U3CF_NEST_COPIES),
    ] {
        let m = source(src);
        got.extend(want.iter().map(|&(name, _)| (name, run_copies(&m, name))));
        all.extend_from_slice(want);
    }
    assert_eq!(got, all);
}

const U3C_MEMO_COPIES: &[(&str, usize)] = &[
    ("s_rst", 0),
    ("o_rst", 1),
    ("s_part", 0),
    ("o_part", 1),
    ("s_mixlit", 0),
    ("o_mixlit", 1),
    ("s_early", 0),
    ("s_eat", 0),
    ("o_eat", 1),
    ("s_eat_small", 1),
    ("o_eat_small", 0),
    ("s_tup", 2),
    ("s_barm", 0),
    ("s_acc", 1),
    ("s_rarm", 2),
    ("o_rarm", 1),
];

const U3C_MEMO: &str = r#"
const N: U32 = 8192
pub struct T { x: [F32; N], pos: U32 }
impl T {
  rt fn new() -> T { T { x: [0.0; N], pos: 0 } }
  rt fn push(inout self, v: F32) {
    self.x[self.pos] = v
    self.pos = (self.pos + 1) % N
  }
}
pub struct U { a: [F32; N], b: [F32; N], k: U32 }
pub struct Host { h: T, o: T, u: U, w: U, k: U32 }

rt fn w_rst(move h: T, v: F32, c: Bool) -> T {
  if c { T.new() } else {
    h.push!(v)
    h
  }
}
rt fn w_part(move h: T, v: F32) -> T {
  h.push!(v)
  T { x: h.x, pos: h.pos + 1 }
}
rt fn w_mixlit(move u: U, v: F32) -> U {
  u.a[0] = v
  U { a: u.a, b: [0.0; N], k: 0 }
}
rt fn w_early(move h: T, v: F32, c: Bool) -> T {
  if c { return T.new() }
  h.push!(v)
  h
}
rt fn eat(move h: T) -> T { T { x: h.x, pos: h.pos + 1 } }
rt fn eat_small(move u: U) -> U { U { a: [0.0; N], b: [1.0; N], k: u.k + 1 } }
rt fn w_tup(move h: T, v: F32) -> (T, F32) {
  h.push!(v)
  (h, v)
}
rt fn b_arm(l: T, v: F32, c: Bool) -> T {
  var n = l
  n.push!(v)
  if c { n } else { T.new() }
}
rt fn acc_arm(v: F32, c: Bool) -> T {
  var acc = T.new()
  acc.push!(v)
  if c { acc } else { T { x: [v; N], pos: 0 } }
}
rt fn r_arm(move h: T, v: F32, c: Bool) -> T {
  let r = h
  if c { r } else { T.new() }
}

pub rt fn s_rst(inout s: Host, v: F32, c: Bool) { s.h = w_rst(s.h, v, c) }
pub rt fn o_rst(inout s: Host, v: F32, c: Bool) { s.o = w_rst(s.h, v, c) }
pub rt fn s_part(inout s: Host, v: F32) { s.h = w_part(s.h, v) }
pub rt fn o_part(inout s: Host, v: F32) { s.o = w_part(s.h, v) }
pub rt fn s_mixlit(inout s: Host, v: F32) { s.u = w_mixlit(s.u, v) }
pub rt fn o_mixlit(inout s: Host, v: F32) { s.w = w_mixlit(s.u, v) }
pub rt fn s_early(inout s: Host, v: F32, c: Bool) { s.h = w_early(s.h, v, c) }
pub rt fn s_eat(inout s: Host) { s.h = eat(s.h) }
pub rt fn o_eat(inout s: Host) { s.o = eat(s.h) }
pub rt fn s_eat_small(inout s: Host) { s.u = eat_small(s.u) }
pub rt fn o_eat_small(inout s: Host) { s.w = eat_small(s.u) }
pub rt fn s_tup(inout s: Host, v: F32) -> F32 {
  let (h, y) = w_tup(s.h, v)
  s.h = h
  y
}
pub rt fn s_barm(inout s: Host, v: F32, c: Bool) { s.h = b_arm(s.h, v, c) }
pub rt fn s_acc(inout s: Host, v: F32, c: Bool) { s.h = acc_arm(v, c) }
pub rt fn s_rarm(inout s: Host, v: F32, c: Bool) { s.h = r_arm(s.h, v, c) }
pub rt fn o_rarm(inout s: Host, v: F32, c: Bool) { s.o = r_arm(s.h, v, c) }
"#;

const U3C_MEMO_E_COPIES: &[(&str, usize)] = &[("s_mix", 0), ("s_late", 4), ("s_other", 3)];

const U3C_MEMO_E: &str = r#"
const N: U32 = 8192
pub struct T { x: [F32; N], pos: U32 }
impl T {
  rt fn new() -> T { T { x: [0.0; N], pos: 0 } }
  rt fn push(inout self, v: F32) {
    self.x[self.pos] = v
    self.pos = (self.pos + 1) % N
  }
}
pub struct U { a: [F32; N], b: [F32; N], k: U32 }
pub struct Host { h: T, o: T, u: U, w: U, k: U32 }

rt fn push2(l: T, x: F32) -> T {
  var n = l
  n.push!(x)
  n
}
rt fn w_mix(move h: T, v: F32, k: U32) -> T {
  h.push!(v)
  match k {
    0 => h,
    1 => T { x: h.x, pos: 0 },
    _ => T.new(),
  }
}
rt fn w_late(move h0: T, v: F32, c: Bool) -> T {
  var h = h0
  h.push!(v)
  if c { h } else { T { x: h0.x, pos: 1 } }
}
rt fn w_other(move h: T, l: T, v: F32, c: Bool) -> T {
  h.push!(v)
  if c { push2(l, v) } else { h }
}
pub rt fn s_mix(inout s: Host, v: F32, k: U32) { s.h = w_mix(s.h, v, k) }
pub rt fn s_late(inout s: Host, v: F32, c: Bool) { s.h = w_late(s.h, v, c) }
pub rt fn s_other(inout s: Host, v: F32, c: Bool) { s.o = w_other(s.h, s.o, v, c) }
"#;

const U3C_P1_COPIES: &[(&str, usize)] =
    &[("ka_o", 0), ("kb_o", 0), ("ks_o", 0), ("kc_o_h", 3), ("kc_o_l", 3), ("kc_o_2", 3), ("kd_o", 0), ("kd_o_o", 1)];

const U3C_P1: &str = r#"
const N: U32 = 8192

pub struct T {
  x: [F32; N],
  pos: U32,
  k: U32,
}

impl T {
  rt fn new() -> T { T { x: [0.0; N], pos: 0, k: 1 } }

  rt fn push(inout self, v: F32) {
    self.x[self.pos] = v
    self.pos = (self.pos + 1) % N
  }
}

pub struct Host { h: T, o: T }

rt fn push2(l: T, v: F32) -> T {
  var n = l
  n.push!(v)
  n
}

// A: wrapped forms
rt fn a_o(move h: T, v: F32, c: Bool) -> T {
  h.push!(v)
  if c { return T.new() }
  h.push!(v)
  T { x: h.x, pos: 0, k: h.k }
}

// B: a scalar element reads another field, a swap
rt fn b_o(move h: T, v: F32) -> T {
  h.push!(v)
  T { x: h.x, pos: (h.pos + h.k) % N, k: h.k }
}
rt fn s_o(move h: T, v: F32) -> T {
  h.push!(v)
  T { x: h.x, pos: h.k, k: h.pos }
}

// C: the other tail passes another parameter of the type on
rt fn c_o(move h: T, l: T, v: F32, c: Bool) -> T {
  h.push!(v)
  if c { push2(l, v) } else { h }
}

// D: a match with a guard
rt fn d_o(move h: T, v: F32, k: U32) -> T {
  h.push!(v)
  match k {
    0 => h,
    n if n > 3 => T.new(),
    _ => T { x: h.x, pos: 0, k: h.k },
  }
}

pub rt fn ka_o(inout s: Host, v: F32, c: Bool) { s.h = a_o(s.h, v, c) }
pub rt fn kb_o(inout s: Host, v: F32) { s.h = b_o(s.h, v) }
pub rt fn ks_o(inout s: Host, v: F32) { s.h = s_o(s.h, v) }
pub rt fn kc_o_h(inout s: Host, v: F32, c: Bool) { s.h = c_o(s.h, s.o, v, c) }
pub rt fn kc_o_l(inout s: Host, v: F32, c: Bool) { s.o = c_o(s.h, s.o, v, c) }
pub rt fn kc_o_2(inout s: Host, v: F32, c: Bool) { s.h = c_o(s.h, s.h, v, c) }
pub rt fn kd_o(inout s: Host, v: F32, k: U32) { s.h = d_o(s.h, v, k) }
pub rt fn kd_o_o(inout s: Host, v: F32, k: U32) { s.o = d_o(s.h, v, k) }
"#;

const U3C_P3_COPIES: &[(&str, usize)] =
    &[("zp_o_h", 4), ("zp_o_l", 2), ("zq_o_h", 4), ("zq_o_l", 4), ("zt_o_h", 4), ("zt_o_l", 4)];

const U3C_P3: &str = r#"
const N: U32 = 8192

pub struct T {
  x: [F32; N],
  pos: U32,
}

impl T {
  rt fn new() -> T { T { x: [0.0; N], pos: 0 } }

  rt fn push(inout self, v: F32) {
    self.x[self.pos] = v
    self.pos = (self.pos + 1) % N
  }
}

pub struct Host { h: T, o: T }

rt fn push2(l: T, v: F32) -> T {
  var n = l
  n.push!(v)
  n
}

// the other tail reads another parameter whole
rt fn p_o(move h: T, l: T, v: F32, c: Bool) -> T {
  h.push!(v)
  if c { h } else { l }
}

// early return of a call that passes another parameter on
rt fn q_o(move h: T, l: T, v: F32, c: Bool) -> T {
  if c { return push2(l, v) }
  h.push!(v)
  h
}

// two moves, both written
rt fn t_o(move a: T, move b: T, v: F32, c: Bool) -> T {
  a.push!(v)
  b.push!(v)
  if c { a } else { b }
}

pub rt fn zp_o_h(inout x: T, inout y: T, v: F32, c: Bool) {
  x = p_o(x, y, v, c)
  y.pos = 0
}
pub rt fn zp_o_l(inout x: T, inout y: T, v: F32, c: Bool) {
  y = p_o(x, y, v, c)
  x.pos = 0
}
pub rt fn zq_o_h(inout x: T, inout y: T, v: F32, c: Bool) {
  x = q_o(x, y, v, c)
  y.pos = 0
}
pub rt fn zq_o_l(inout x: T, inout y: T, v: F32, c: Bool) {
  y = q_o(x, y, v, c)
  x.pos = 0
}
pub rt fn zt_o_h(inout x: T, inout y: T, v: F32, c: Bool) {
  x = t_o(x, y, v, c)
  y.pos = 0
}
pub rt fn zt_o_l(inout x: T, inout y: T, v: F32, c: Bool) {
  y = t_o(x, y, v, c)
  x.pos = 0
}
"#;

const U3C_P4_COPIES: &[(&str, usize)] = &[("kr_o", 2), ("kr_o_o", 1), ("kn_o", 0), ("kn_o_o", 1), ("g_r", 2)];

const U3C_P4: &str = r#"
const N: U32 = 8192

pub struct T {
  x: [F32; N],
  pos: U32,
}

impl T {
  rt fn new() -> T { T { x: [0.0; N], pos: 0 } }

  rt fn push(inout self, v: F32) {
    self.x[self.pos] = v
    self.pos = (self.pos + 1) % N
  }
}

pub struct Host { h: T, o: T }

rt fn push2(l: T, v: F32) -> T {
  var n = l
  n.push!(v)
  n
}

rt fn r_o(move h: T, c: Bool) -> T {
  if c { T.new() } else { h }
}
rt fn n_o(move p: T) -> T {
  T { x: p.x, pos: p.pos + 1 }
}
pub rt fn kr_o(inout s: Host, c: Bool) { s.h = r_o(s.h, c) }
pub rt fn kr_o_o(inout s: Host, c: Bool) { s.o = r_o(s.h, c) }
pub rt fn kn_o(inout s: Host) { s.h = n_o(s.h) }
pub rt fn kn_o_o(inout s: Host) { s.o = n_o(s.h) }
@export
pub flow g_r(x: F32 at sample) -> F32 at sample {
  let h = r_o(prev~(^h, T.new()), x > 0.5)
  h.x[0]
}
"#;

const U3C_K1_COPIES: &[(&str, usize)] = &[("c_g", 0), ("c_p", 0), ("c_l", 0), ("c_a", 0)];

const U3C_K1: &str = r#"
const N: U32 = 8192

pub struct T {
  x: [F32; N],
  pos: U32,
}

impl T {
  rt fn new() -> T { T { x: [0.0; N], pos: 0 } }
}

pub struct Host { h: T, k: U32 }

// the early return's own condition gives the fact
pub rt fn o_g(move h: T, v: F32) -> T {
  if h.pos >= N { return T.new() }
  h.x[h.pos] = v
  h.pos = h.pos + 1
  h
}

// a local read before the early return
pub rt fn o_p(move h: T, v: F32) -> T {
  let p = h.pos
  if p >= N { return T.new() }
  h.x[p] = v
  h
}

// early return in a loop
pub rt fn o_l(move h: T, v: F32) -> T {
  for _ in 0..<4 {
    if h.pos < N {
      if v > 0.5 { return T { x: h.x, pos: 0 } }
      h.x[h.pos] = v
    }
  }
  h
}

// if-else arms, no early return: the fact inside an arm
pub rt fn o_a(move h: T, v: F32, c: Bool) -> T {
  if h.pos < N {
    h.x[h.pos] = v
    if c { h } else { T.new() }
  } else { T.new() }
}

pub rt fn c_g(inout s: Host, v: F32) { s.h = o_g(s.h, v) }
pub rt fn c_p(inout s: Host, v: F32) { s.h = o_p(s.h, v) }
pub rt fn c_l(inout s: Host, v: F32) { s.h = o_l(s.h, v) }
pub rt fn c_a(inout s: Host, v: F32, c: Bool) { s.h = o_a(s.h, v, c) }
"#;

/// M11-02 U3cf: of the callees of U3c, a local bound to a field of the written argument (`let d = s.front`)
/// read by an aggregate element or a new value keeps its read home, the head copy stays (its count before
/// U3c), and a `const` that calls one a hundred times keeps within the step limit (§12.5); a payload is
/// a copy, and its binding closes; a `return` in the value of a `return` is made the local too.
const U3CF_S_COPIES: &[(&str, usize)] = &[
    ("c_echo_same", 3),
    ("c_echo_other", 2),
    ("c_mix_same", 2),
    ("c_mix_other", 2),
    ("c_same", 4),
    ("c_other", 3),
    ("c_step_same", 3),
    ("c_step_other", 2),
    ("c_pong_same", 2),
    ("c_pong_other", 1),
    ("c_proc_same", 2),
    ("c_proc_other", 1),
    ("c_arm_same", 4),
    ("c_arm_other", 3),
    ("run", 201),
];

const U3CF_S: &str = r#"
struct S { front: [F32; 1024], back: [F32; 1024], pos: U32 }
rt fn shift(x: [F32; 1024]) -> [F32; 1024] {
  var y: [F32; 1024] = [0.0; 1024]
  for i in 0 ..< 1023 {
    y[i] = x[i + 1]
  }
  y
}
rt fn init_s() -> S {
  S { front: [1.0; 1024], back: [2.0; 1024], pos: 0 }
}

// a local bound to a field of the written argument, read by an aggregate element
rt fn echo(l: S) -> S {
  var s = l
  s.pos = (s.pos + 1) % 1024
  let d = s.front
  S { front: shift(d), back: l.front, pos: s.pos }
}
rt fn mix(move s: S, o: S) -> S {
  s.pos = (s.pos + 1) % 1024
  let d = s.front
  let e = s.back
  S { front: shift(e), back: shift(d), pos: o.pos }
}
rt fn swap(move s: S) -> S {
  s.pos = 0
  let a = s.front
  let b = s.back
  S { front: b, back: a, pos: s.pos }
}
rt fn step(move s: S) -> S {
  s.pos = (s.pos + 1) % 1024
  let d = s.front
  S { front: shift(d), back: s.back, pos: s.pos }
}
rt fn pong(move s: S) -> S {
  s.pos = (s.pos + 1) % 1024
  let d = s.front
  let e = s.back
  S { front: shift(e), back: shift(d), pos: s.pos }
}
rt fn proc(l: S) -> S {
  var s = l
  s.pos = (s.pos + 1) % 1024
  let d = s.front
  let e = s.back
  S { front: shift(e), back: shift(d), pos: s.pos }
}
rt fn arm(move s: S, c: Bool) -> S {
  s.pos = (s.pos + 1) % 1024
  let d = s.front
  if c { S { front: shift(d), back: s.back, pos: s.pos } } else { s }
}
fn c_echo_same(inout x: S) { x = echo(x) }
fn c_echo_other(x: S, inout y: S) { y = echo(x) }
fn c_mix_same(inout x: S) { x = mix(x, x) }
fn c_mix_other(x: S, inout y: S) { y = mix(x, y) }
fn c_same(inout x: S) { x = swap(x) }
fn c_other(x: S, inout y: S) { y = swap(x) }
fn c_step_same(inout x: S) { x = step(x) }
fn c_step_other(x: S, inout y: S) { y = step(x) }
fn c_pong_same(inout x: S) { x = pong(x) }
fn c_pong_other(x: S, inout y: S) { y = pong(x) }
fn c_proc_same(inout x: S) { x = proc(x) }
fn c_proc_other(x: S, inout y: S) { y = proc(x) }
fn c_arm_same(inout x: S) { x = arm(x, true) }
fn c_arm_other(x: S, inout y: S) { y = arm(x, true) }

// in a `const`: within the step limit of the evaluation (§12.5)
fn run() -> F32 {
  var x = init_s()
  for _ in 0 ..< 100 {
    x = echo(x)
  }
  x.front[0]
}
const C: F32 = run()
"#;

const U3CF_K5_COPIES: &[(&str, usize)] = &[("c_bind", 0), ("c_loopv", 0)];

const U3CF_K5: &str = r#"
enum E { A([F32; 4]), B([F32; 4]) }
struct T { a: [F32; 4], e: E, s: F32 }

// a payload of an arm of the written argument, read by a scalar after an aggregate element
rt fn bind(move h: T) -> T {
  h.s = h.s + 1.0
  match h.e {
    E.A(v) => T { a: h.a, e: E.B([9.0; 4]), s: v[0] },
    E.B(v) => T { a: h.a, e: E.A([8.0; 4]), s: v[1] },
  }
}
rt fn loopv(move h: T) -> T {
  h.s = h.s + 1.0
  var acc = 0.0
  for v in h.a {
    acc = acc + v
  }
  T { a: [9.0; 4], e: h.e, s: acc }
}
fn c_bind(inout x: T) { x = bind(x) }
fn c_loopv(inout x: T) { x = loopv(x) }
"#;

const U3CF_NEST_COPIES: &[(&str, usize)] = &[("c1", 0), ("c2", 0), ("c4", 0)];

const U3CF_NEST: &str = r#"
struct T { a: [F32; 4], b: [F32; 4], c: [F32; 4], s: F32 }
rt fn mkc(v: F32) -> T {
  T { a: [v; 4], b: [v + 1.0; 4], c: [v + 2.0; 4], s: v }
}

// a `return` in the value of a `return`
rt fn nr(move h: T, p: Bool, q: Bool) -> T {
  h.s = h.s + 1.0
  return if p {
    if q { return mkc(1.0) }
    mkc(2.0)
  } else {
    h
  }
}
rt fn nm(move h: T, p: Bool, q: Bool) -> T {
  h.s = h.s + 1.0
  return match p {
    true => {
      if q { return mkc(7.0) }
      h
    },
    false => mkc(9.0),
  }
}
rt fn nf(move h: T, p: Bool, q: Bool) -> T {
  h.s = h.s + 1.0
  return if p { mkc(if q { return mkc(5.0) } else { 4.0 }) } else { h }
}
fn c1(inout x: T, p: Bool, q: Bool) { x = nr(x, p, q) }
fn c2(inout x: T, p: Bool, q: Bool) { x = nm(x, p, q) }
fn c4(inout x: T, p: Bool, q: Bool) { x = nf(x, p, q) }
"#;

/// M11-02, the trial of liveness (b): the forms its two designs named, with the copies of the run of
/// each root now (a), so that the branch of (b) reads its changes as differences.
#[test]
fn copies_of_the_forms_of_the_trial_of_liveness() {
    let (mut got, mut all) = (vec![], vec![]);
    for (src, want) in [(LIVE_P1, LIVE_P1_COPIES), (LIVE_MEMO, LIVE_MEMO_COPIES), (LIVE_P2, LIVE_P2_COPIES)] {
        let m = source(src);
        got.extend(want.iter().map(|&(name, _)| (name, run_copies(&m, name))));
        all.extend_from_slice(want);
    }
    assert_eq!(got, all);
}

const LIVE_P1_COPIES: &[(&str, usize)] = &[
    ("chain4", 2),
    ("tmp_arg", 1),
    ("chew_dead", 1),
    ("chew_live", 1),
    ("fv_reader", 0),
    ("fv_reader_b", 0),
    ("d_reader", 0),
    ("d_reader_live", 0),
    ("arr_read", 0),
    ("live_other", 1),
];

const LIVE_P1: &str = r#"
const N: U32 = 8192
pub struct T { x: [F32; N], pos: U32 }
impl T {
  rt fn new() -> T { T { x: [0.0; N], pos: 0 } }
  rt fn push(inout self, v: F32) {
    self.x[self.pos] = v
    self.pos = (self.pos + 1) % N
  }
}
pub struct Host { h: T, o: T, k: U32 }
rt fn push2(l: T, v: F32) -> T {
  var n = l
  n.push!(v)
  n
}
rt fn peek(move h: T, k: U32) -> F32 { h.x[k % N] }
rt fn chew(move h: T, v: F32) -> F32 {
  h.push!(v)
  h.x[0]
}
rt fn w_ret(move h: T, v: F32) -> T {
  h.push!(v)
  h
}
pub rt fn chain4(l: T, v: F32) -> F32 {
  let a = push2(l, v)
  let b = push2(a, v)
  let c = push2(b, v)
  let d = push2(c, v)
  d.x[0]
}
pub rt fn fv_reader(inout s: Host, c: Bool) -> F32 {
  let f = if c { peek } else { peek }
  f.(s.h, 3)
}
pub fn fv_reader_b(l: T, g: fn(move T, U32) -> F32) -> F32 { g.(l, 3) }
pub rt fn d_reader(l: T) -> F32 { peek(l, 3) }
pub rt fn d_reader_live(inout s: Host) -> F32 { peek(s.h, 3) + s.h.x[1] }
pub rt fn tmp_arg(v: F32) -> F32 { chew(T.new(), v) }
pub rt fn chew_dead(inout s: Host, v: F32) -> F32 {
  let y = chew(s.h, v)
  s.h = T.new()
  y
}
pub rt fn chew_live(inout s: Host, v: F32) -> F32 { chew(s.h, v) }
pub rt fn loop_back(inout l: T, v: F32) -> F32 {
  var n = l
  var acc = 0.0
  for _ in 0..<4 {
    l = n
    acc = acc + l.x[1]
    n = push2(n, v)
  }
  l = n
  acc
}
pub rt fn arr_read(ls: [T; 4]) -> F32 {
  var acc = 0.0
  for i in 0..<4 {
    let v = ls[i]
    acc = acc + peek(v, i)
  }
  acc
}
pub rt fn live_other(inout s: Host, v: F32) { s.o = w_ret(s.h, v) }
pub rt fn e1(inout s: Host, v: F32, c: Bool) -> F32 {
  let n = push2(s.h, v)
  var g = 0.0
  if c {
    s.h = n
    g = 1.0
  } else {
    g = n.x[3]
    s.h = n
  }
  g
}
"#;

const LIVE_MEMO_COPIES: &[(&str, usize)] =
    &[("dead_arg", 1), ("while_upd", 2), ("swap2", 3), ("dup2", 2), ("join_read", 3)];

const LIVE_MEMO: &str = r#"
const N: U32 = 1024
pub struct Line: Default { buf: [F32; N], w: U32 }
pub struct Host { h: Line, o: Line }
rt fn push(l: Line, x: F32) -> Line {
  var n = l
  n.buf[n.w] = x
  n.w = (n.w + 1) % N
  n
}
rt fn read(l: Line, d: U32) -> F32 { l.buf[(l.w + N - d) % N] }
rt fn chew(move p: Line, v: F32) -> F32 {
  p.buf[0] = v
  p.buf[1]
}
pub rt fn tmp_arg(v: F32) -> F32 { chew(Line.default(), v) }
pub rt fn place_arg(inout s: Host, v: F32) -> F32 { chew(s.h, v) }
pub rt fn dead_arg(v: F32) -> F32 {
  let a = push(Line.default(), v)
  chew(a, v)
}
pub rt fn chain6(l: Line, x: F32) -> F32 {
  let a1 = push(l, x)
  let a2 = push(a1, x)
  let a3 = push(a2, x)
  let a4 = push(a3, x)
  let a5 = push(a4, x)
  let a6 = push(a5, x)
  read(a6, 3)
}
pub rt fn loop_upd(inout l: Line, x: F32) -> F32 {
  for _ in 0..<4 { l = push(l, x) }
  x
}
pub rt fn loop_late(inout l: Line, x: F32) -> F32 {
  var n = l
  var acc = 0.0
  for _ in 0..<4 {
    l = n
    acc = acc + read(l, 3)
    n = push(n, x)
  }
  l = n
  acc
}
pub rt fn while_upd(inout l: Line, x: F32) -> F32 {
  var k = 0
  while k < 4 {
    let n = push(l, x)
    if read(n, 1) > 2.0 { break }
    l = n
    k = k + 1
  }
  x
}
pub rt fn e1(inout l: Line, x: F32, c: Bool) -> F32 {
  let n = push(l, x)
  if c { l = n } else { l = n }
  x
}
pub rt fn e2(inout l: Line, x: F32) -> F32 {
  let n = push(l, x)
  if x > 3.0 {
    l = n
    return 0.0
  }
  l = n
  x
}
pub rt fn swap2(inout s: Host) {
  let t = s.h
  s.h = s.o
  s.o = t
}
pub rt fn dup2(inout s: Host, x: F32) {
  let n = push(s.h, x)
  s.h = n
  s.o = n
}

// the value written back in both arms, read after the join
pub rt fn join_read(inout l: Line, x: F32, c: Bool) -> F32 {
  let n = push(l, x)
  if c { l = n } else { l = n }
  n.buf[0]
}
"#;

const LIVE_P2_COPIES: &[(&str, usize)] =
    &[("ret_in_loop", 2), ("ret_in_inner", 2), ("no_jump", 0), ("peek_live", 1), ("peek_dead", 1), ("two_moves", 2)];

const LIVE_P2: &str = r#"
const N: U32 = 1024
pub struct Line: Default { buf: [F32; N], w: U32 }
pub struct Host { h: Line, o: Line }
rt fn push(l: Line, x: F32) -> Line {
  var n = l
  n.buf[n.w] = x
  n.w = (n.w + 1) % N
  n
}
rt fn read(l: Line, d: U32) -> F32 { l.buf[(l.w + N - d) % N] }
rt fn peek2(move h: Line, k: U32) -> F32 {
  let n = push(h, 1.0)
  n.buf[k % N]
}
rt fn chew(move p: Line, v: F32) -> F32 {
  p.buf[0] = v
  p.buf[1]
}
pub rt fn ret_in_loop(inout l: Line, x: F32) -> F32 {
  var n = l
  for _ in 0..<3 {
    if n.buf[0] > 2.0 { return x }
    n = push(n, x)
  }
  l = n
  x
}
pub rt fn ret_in_inner(inout l: Line, x: F32) -> F32 {
  var n = l
  for _ in 0..<3 {
    for _ in 0..<3 {
      if n.buf[0] > 2.0 { return x }
      n = push(n, x)
    }
  }
  l = n
  x
}
pub rt fn no_jump(inout l: Line, x: F32) -> F32 {
  var n = l
  for _ in 0..<3 {
    for _ in 0..<3 { n = push(n, x) }
  }
  l = n
  x
}
pub rt fn peek_live(inout s: Host) -> F32 { peek2(s.h, 3) + s.h.buf[1] }
pub rt fn peek_dead(inout s: Host) -> F32 {
  let y = peek2(s.h, 3)
  s.h = Line.default()
  y
}
pub rt fn inner_def(inout l: Line, x: F32) -> F32 {
  let n = {
    let a = push(l, x)
    push(a, 1.0)
  }
  l = n
  x
}
pub rt fn two_moves(inout s: Host, v: F32) -> F32 { chew(s.h, v) + chew(s.h, v) }
pub rt fn while_upd(inout l: Line, x: F32) -> F32 {
  var k = 0
  while k < 4 {
    let n = push(l, x)
    if read(n, 1) > 2.0 { break }
    l = n
    k = k + 1
  }
  x
}
"#;
