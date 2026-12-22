//! The guards of an index (W8-20 U1-2/t; spec §9.2 "the compiler may take away a check it proves, and does not promise which", §3.4 the integers and their overflow, §3.5 the order of evaluation and "`&&` / `||`:
//! the right-hand side is evaluated only when the left does not decide", "`if` / `match`: only the arm that is taken", §13.4): a read `xs[k]` that comes after a condition on `k` (a guard) is in range or a panic,
//! whatever fact the compiler takes from the guard to take the check away. The spec says what the function does (a value, or a panic); it does not say which check goes, so the expectations are values and panics only.
//!
//! A form is a function of two `U32` (`i0`, `j0`) that reads a table `xs` (the element at `t` is `100 + t`; an array of `l`, or a `Span`) after a guard, from three parts: the *shape* of the guard (`SHAPES`: the condition of
//! a `then` or an `else` arm, after an arm that leaves by `return`, `panic`, `break` or `continue`, after an `assert`, the right operand of `&&` and of `||`, the condition of a `while`, an `if` value, an `if` value that is the index,
//! the arm that goes on after an `else` that returns), the *key* (`Key`: a local variable, a field of a struct, the length of a `Span`, the length of a `slice`, the literal 3 where the slice has 2 to 4) and the *kill* between the
//! guard and the read (`KILLS`: nothing, an assignment, an `inout` call, a whole assignment, a write of another variable, a write in an inner loop that may run no turn, after the read in the loop that reads, in the end of a `for`,
//! in the condition of a `while`, in the right operand of the guard; for the field key, a call that has the whole struct `inout` and writes the key, or only the other field). A kill that writes the key makes the guard say nothing of what is read: the compiler must not take the check away.
//! W8-20 U1-2/t2 adds the forms the plan found missing: by hand, the whole struct and the whole tuple `inout`, the path of a field of a field (`q.p.a` under `inout q.p`, `inout q`, `inout q.r`), the read after an `if` and a `while` whose
//! condition is a `&&` or a `||`, two loops in a function and loops in a loop (`HANDS`); a loop that writes 14 to 17 variables and the key, around the limit of the scan of a loop (`loop_form`); and forms drawn from a generator
//! with fixed seeds over the same model (`drawn.rs`: chains of guards, arms that leave, `assert`, `match`, `if` values, `while`, `for`, kills).
//! W8-20 U2/t adds the forms of the length of a `Span` (the hand forms named `span_<family>_…`; §5.3 `len()`, `slice`, the planar argument, §5.4 `let ys = xs`): loops and guards under `xs.len()`, the smaller of the length and k, a name for
//! the same view, elements written in a loop over the length, a callee that loops over its `Span` or writes its elements, `write_to` of std, two `Span` of different lengths, `i + 1 < xs.len()`, a `slice` of arguments read with no condition, the channels of a planar argument.
//! W8-20 U2/t3 adds the forms the break side of U2 found missing (`span_idx_…`, `span_eq_…`, `span_max_…`): an element of a `Span` as the index of another table after a condition on the length (§5.3, §9.2; a table of 4, 101, 102; `U8` and `U16` elements, §3.4 `as`),
//! `==` of an index and the length, `max(xs.len(), k)`.
//!
//! The model (`E::eval`, `C::eval`, `S::exec`) is written from §3.4 (a `+` that does not fit a `U32` panics) and §3.5 (the order, the arms that are taken) over the tree that the source is printed from. It says for each `(i0, j0, l)` of the
//! grid (`0`, `N - 1`, `N`, `N + 1`, the top of the type) the value the function returns, or a panic. The forms of `HANDS` give their model as a function (the forms of the repairs of the plan). A failure is an internal error (the
//! interpreter compares an index whose check the compiler took away with the length: 101 when it is out of range), a diagnostic, or a test that does not end as the model says. The run is in this process (`run_texts`), no file written.

use std::collections::BTreeMap;
use std::fmt::Write as _;

use crate::slow_written_forms::run_texts;
use crate::test_support::{Out, diagnostics, doc_of, str_of, tests_of};

mod drawn;

const TOP: u64 = u32::MAX as u64;
/// The number of `[known` that the Core of the sources of the gate set has (a lower bound): 12 before the rules of W8-20 U1-2 (those of `ramp`), 59 after, 68 of the forms of U1-2/t2, 80 of those of U2/t, 130 after U2, 158 of those of U2/t3,
/// 157 after R-647 (the read in `dead_read_under_contrary_guards` does not run)
/// (the test prints it: `cargo test -p onsa_cli --test cli index_range_sweep::guards -- --nocapture`).
const GUARD_KNOWN_FLOOR: usize = 157;
/// The same of the forms of the length of a `Span` alone: 20 before W8-20 U2, 52 after, 80 of those of U2/t3.
const SPAN_KNOWN_FLOOR: usize = 80;
const KEY: usize = 0;
const OTH: usize = 1;
const CNT: usize = 2;
const ACC: usize = 3;
const PA: usize = 4;
const PB: usize = 5;

// ---- the model

/// How a statement leaves: a panic, a `return`, a `break`, a `continue`.
#[rustfmt::skip]
enum X { Panic, Ret(u64), Brk, Cnt }

/// The state of a run: the variables (the key, the other, `c`, `s`, `p.a`, `p.b`), `j0`, the length and the offset of the table that is read, the turns left to a `while`.
#[rustfmt::skip]
struct M { v: [u64; 6], j0: u64, len: u64, base: u64, fuel: u32 }

fn add(a: u64, b: u64) -> Result<u64, X> {
    if a + b > TOP { Err(X::Panic) } else { Ok(a + b) }
}

/// An expression of `U32`: a literal, a variable, `j0`, a checked `+`, `+% n`, `+| n`, `% n`, `g(e)` (`e + 5`), `xs[e]` (the element `100 + base + e`), `xs.len()`, an `if` value, a block value, a `match` value (`0`, a guard, the rest).
#[derive(Clone, Debug)]
#[rustfmt::skip]
enum E { Lit(u64), V(usize), J0, Add(Box<E>, Box<E>), AddW(Box<E>, u64), AddS(Box<E>, u64), Rem(Box<E>, u64), Idx(Box<E>), Len, G(Box<E>), IfVal(Box<C>, Box<E>, Box<E>), Blk(Vec<S>, Box<E>), MatchVal(Box<E>, Box<C>, Box<E>, Box<E>, Box<E>) }

/// A condition: `a < b` (also `<=`, `>`, `>=`, `==`, `!=`), `&&`, `||`, `!`, `pos(e)` (`e > 0`), `step(inout v)` (adds 1 to `v` and is true), a block that ends with a condition.
#[derive(Clone, Debug)]
#[rustfmt::skip]
enum C { Cmp(&'static str, E, E), And(Box<C>, Box<C>), Or(Box<C>, Box<C>), Not(Box<C>), Pos(E), Step(usize), Blk(Vec<S>, Box<C>) }

/// A statement: `v = e`, `s = s + e`, `if`, `while`, `for _ in 0 ..< e`, `return n`, `return s`, `break`, `continue`, `panic`, `assert`, `let _ = bump(inout v)`, a whole assignment (`p = P { a: p.a + 2, b: p.b }`, `i = i + 2`),
/// a read through a `let` (`let l = e` then `s = s + xs[l]`), an `if` on a `let` condition, a `match` with a guard arm, a call that has the struct `p` `inout` (`wr` adds 1 to a field, `wrb` adds 3, `setp` sets 20), `p = P { a: e, b: e }`.
#[derive(Clone, Debug)]
#[rustfmt::skip]
enum S {
    Set(usize, E), Add(E), If(C, Vec<S>, Vec<S>), While(C, Vec<S>), For(E, Vec<S>), Ret(u64), RetAcc, Break, Cont, Panic, Assert(C), Bump(usize), Whole(usize),
    LetRead(usize, E), LetCond(usize, C, Vec<S>), Match(E, C, Vec<S>, Vec<S>, Vec<S>), CallP(u8, usize), PSet(E, E),
}

fn run(ss: &[S], m: &mut M) -> Result<(), X> {
    ss.iter().try_for_each(|s| s.exec(m))
}

/// A loop: what a `break` or a `continue` of its body does.
fn turn(r: Result<(), X>) -> Result<bool, X> {
    match r {
        Ok(()) | Err(X::Cnt) => Ok(true),
        Err(X::Brk) => Ok(false),
        Err(e) => Err(e),
    }
}

impl E {
    fn eval(&self, m: &mut M) -> Result<u64, X> {
        match self {
            E::Lit(n) => Ok(*n),
            E::V(i) => Ok(m.v[*i]),
            E::J0 => Ok(m.j0),
            E::Add(a, b) => {
                let (x, y) = (a.eval(m)?, b.eval(m)?);
                add(x, y)
            }
            E::AddW(a, n) => Ok((a.eval(m)? + n) % (TOP + 1)),
            E::AddS(a, n) => Ok((a.eval(m)? + n).min(TOP)),
            E::Rem(a, n) => Ok(a.eval(m)? % n),
            E::G(a) => {
                let x = a.eval(m)?;
                add(x, 5)
            }
            E::Idx(a) => {
                let i = a.eval(m)?;
                if i < m.len { Ok(100 + m.base + i) } else { Err(X::Panic) }
            }
            E::Len => Ok(m.len),
            E::IfVal(c, a, b) => {
                if c.eval(m)? {
                    a.eval(m)
                } else {
                    b.eval(m)
                }
            }
            E::Blk(ss, r) => {
                run(ss, m)?;
                r.eval(m)
            }
            E::MatchVal(k, g, a, b, d) => {
                if k.eval(m)? == 0 {
                    a.eval(m)
                } else if g.eval(m)? {
                    b.eval(m)
                } else {
                    d.eval(m)
                }
            }
        }
    }
}

impl C {
    fn eval(&self, m: &mut M) -> Result<bool, X> {
        Ok(match self {
            C::Cmp(op, a, b) => {
                let (x, y) = (a.eval(m)?, b.eval(m)?);
                match *op {
                    "<" => x < y,
                    "<=" => x <= y,
                    ">" => x > y,
                    ">=" => x >= y,
                    "==" => x == y,
                    "!=" => x != y,
                    _ => panic!("operator {op}"),
                }
            }
            C::And(a, b) => a.eval(m)? && b.eval(m)?,
            C::Or(a, b) => a.eval(m)? || b.eval(m)?,
            C::Not(a) => !a.eval(m)?,
            C::Pos(a) => a.eval(m)? > 0,
            C::Step(v) => {
                m.v[*v] = add(m.v[*v], 1)?;
                true
            }
            C::Blk(ss, c) => {
                run(ss, m)?;
                c.eval(m)?
            }
        })
    }
}

impl S {
    fn exec(&self, m: &mut M) -> Result<(), X> {
        match self {
            S::Set(v, e) => m.v[*v] = e.eval(m)?,
            // `s = s + e`: the left operand is taken before `e` is evaluated (§3.5), a block in `e` may write `s`
            S::Add(e) => {
                let before = m.v[ACC];
                let x = e.eval(m)?;
                m.v[ACC] = add(before, x)?;
            }
            S::If(c, a, b) => return if c.eval(m)? { run(a, m) } else { run(b, m) },
            S::While(c, body) => {
                while c.eval(m)? {
                    m.fuel -= 1;
                    assert!(m.fuel > 0, "the model of a `while` does not end: {self:?}");
                    if !turn(run(body, m))? {
                        break;
                    }
                }
            }
            S::For(end, body) => {
                for _ in 0..end.eval(m)? {
                    if !turn(run(body, m))? {
                        break;
                    }
                }
            }
            S::Ret(n) => return Err(X::Ret(*n)),
            S::RetAcc => return Err(X::Ret(m.v[ACC])),
            S::Break => return Err(X::Brk),
            S::Cont => return Err(X::Cnt),
            S::Panic => return Err(X::Panic),
            S::Assert(c) => {
                if !c.eval(m)? {
                    return Err(X::Panic);
                }
            }
            S::Bump(v) => m.v[*v] = add(m.v[*v], 1)?,
            S::Whole(v) => m.v[*v] = add(m.v[*v], 2)?,
            S::LetRead(_, e) => {
                let x = E::Idx(Box::new(e.clone())).eval(m)?;
                m.v[ACC] = add(m.v[ACC], x)?;
            }
            S::LetCond(_, c, body) => {
                if c.eval(m)? {
                    run(body, m)?;
                }
            }
            S::Match(k, g, a, b, d) => {
                let arm = if k.eval(m)? == 0 {
                    a
                } else if g.eval(m)? {
                    b
                } else {
                    d
                };
                run(arm, m)?;
            }
            S::CallP(f, v) => match f {
                0 => m.v[*v] = add(m.v[*v], 1)?,
                1 => m.v[*v] = add(m.v[*v], 3)?,
                _ => m.v[*v] = 20,
            },
            S::PSet(a, b) => {
                let (x, y) = (a.eval(m)?, b.eval(m)?);
                (m.v[PA], m.v[PB]) = (x, y);
            }
        }
        Ok(())
    }
}

// ---- the source

/// The names the tree is printed with: the key, the other variable, the table.
#[rustfmt::skip]
struct Nm { key: &'static str, oth: &'static str, tab: &'static str }

impl Nm {
    fn var(&self, v: usize) -> &'static str {
        [self.key, self.oth, "c", "s", "p.a", "p.b"][v]
    }
}

fn lines(ss: &[S], n: &Nm) -> String {
    ss.iter().map(|s| s.p(n) + "\n").collect()
}

fn blk(e: &E, n: &Nm) -> String {
    match e {
        E::Blk(ss, r) => format!("{{\n{}{}\n}}", lines(ss, n), r.p(n)),
        _ => format!("{{ {} }}", e.p(n)),
    }
}

impl E {
    fn p(&self, n: &Nm) -> String {
        match self {
            E::Lit(x) => x.to_string(),
            E::V(i) => n.var(*i).to_string(),
            E::J0 => "j0".into(),
            E::Add(a, b) => format!("({} + {})", a.p(n), b.p(n)),
            E::AddW(a, m) => format!("({} +% {m})", a.p(n)),
            E::AddS(a, m) => format!("({} +| {m})", a.p(n)),
            E::Rem(a, m) => format!("({} % {m})", a.p(n)),
            E::G(a) => format!("g({})", a.p(n)),
            E::Idx(a) => format!("{}[{}]", n.tab, a.p(n)),
            E::Len => format!("{}.len()", n.tab),
            E::IfVal(c, a, b) => format!("(if {} {} else {})", c.p(n), blk(a, n), blk(b, n)),
            E::Blk(..) => blk(self, n),
            E::MatchVal(k, g, a, b, d) => {
                format!("(match {} {{\n0 => {},\n_ if {} => {},\n_ => {},\n}})", k.p(n), a.p(n), g.p(n), b.p(n), d.p(n))
            }
        }
    }
}

impl C {
    fn p(&self, n: &Nm) -> String {
        match self {
            C::Cmp(op, a, b) => format!("{} {op} {}", a.p(n), b.p(n)),
            C::And(a, b) => format!("({} && {})", a.p(n), b.p(n)),
            C::Or(a, b) => format!("({} || {})", a.p(n), b.p(n)),
            C::Not(a) => format!("!({})", a.p(n)),
            C::Pos(a) => format!("pos({})", a.p(n)),
            C::Step(v) => format!("step(inout {})", n.var(*v)),
            C::Blk(ss, c) => format!("({{\n{}{}\n}})", lines(ss, n), c.p(n)),
        }
    }
}

impl S {
    fn p(&self, n: &Nm) -> String {
        let body = |ss: &[S]| format!("{{\n{}}}", lines(ss, n));
        match self {
            S::Set(v, e) => format!("{} = {}", n.var(*v), e.p(n)),
            S::Add(e @ E::Blk(..)) => format!("s = s + ({})", e.p(n)),
            S::Add(e) => format!("s = s + {}", e.p(n)),
            S::If(c, a, b) if b.is_empty() => format!("if {} {}", c.p(n), body(a)),
            S::If(c, a, b) => format!("if {} {} else {}", c.p(n), body(a), body(b)),
            S::While(c, b) => format!("while {} {}", c.p(n), body(b)),
            S::For(e @ E::Blk(..), b) => format!("for _ in 0 ..< ({}) {}", e.p(n), body(b)),
            S::For(e, b) => format!("for _ in 0 ..< {} {}", e.p(n), body(b)),
            S::Ret(x) => format!("return {x}"),
            S::RetAcc => "return s".into(),
            S::Break => "break".into(),
            S::Cont => "continue".into(),
            S::Panic => "panic(\"out\")".into(),
            S::Assert(c) => format!("assert {}", c.p(n)),
            S::Bump(v) => format!("let _ = bump(inout {})", n.var(*v)),
            S::Whole(_) if n.key.starts_with("p.") => format!("p = P {{ a: p.a + 2, b: {} }}", n.oth),
            S::Whole(v) => format!("{} = {} + 2", n.var(*v), n.var(*v)),
            S::LetRead(id, e) => format!("let l{id} = {}\ns = s + {}[l{id}]", e.p(n), n.tab),
            S::LetCond(id, c, b) => format!("let q{id} = {}\nif q{id} {}", c.p(n), body(b)),
            S::Match(k, g, a, b, d) => format!(
                "match {} {{\n0 => {},\n_ if {} => {},\n_ => {},\n}}",
                k.p(n),
                body(a),
                g.p(n),
                body(b),
                body(d)
            ),
            S::CallP(f, _) => format!("{}(inout p)", ["wr", "wrb", "setp"][usize::from(*f)]),
            S::PSet(a, b) => format!("p = P {{ a: {}, b: {} }}", a.p(n), b.p(n)),
        }
    }
}

/// The parts every source has: the table maker, the functions of the kills and of the hand forms, and the struct of the field key.
const HEAD: &str = "\
use std.math.{min, max}
struct P { a: U32, b: U32 }
struct Q { p: P, r: P, n: U32 }
struct B { xs: [U32; 8], n: U32 }
fn ramp[const N: U32]() -> [U32; N] {
  var t: [U32; N] = [0; N]
  for q in 0 ..< N {
    t[q] = 100 + q
  }
  t
}
fn bump(inout k: U32) -> U32 {
  k = k + 1
  k
}
fn step(inout k: U32) -> Bool {
  k = k + 1
  true
}
fn pos(v: U32) -> Bool { v > 0 }
fn g(v: U32) -> U32 { v + 5 }
fn total(v: Span[U32]) -> U32 {
  var s: U32 = 0
  for t in 0 ..< v.len() {
    s = s + v[t]
  }
  s
}
fn scale(inout v: Span[U32], k: U32) {
  for t in 0 ..< v.len() {
    v[t] = v[t] * k
  }
}
fn touch(inout xs: Span[U32]) { xs[0] = 7 }
fn pick_u8(xs: Span[U8], t: [U32; 4]) -> U32 {
  var s: U32 = 0
  if xs.len() == 2 {
    s = t[xs[1] as U32]
  }
  if xs.len() == 3 {
    s = t[xs[2] as U32]
  }
  s
}
fn pick_u16(xs: Span[U16], t: [U32; 4]) -> U32 {
  var s: U32 = 0
  if xs.len() == 2 {
    s = t[xs[1] as U32]
  }
  if xs.len() == 3 {
    s = t[xs[2] as U32]
  }
  s
}
fn wr(inout p: P) { p.a = p.a + 1 }
fn wrb(inout p: P) { p.b = p.b + 3 }
fn setp(inout p: P) { p.a = 20 }
fn viap(inout p: P) { setp(inout p) }
fn setq(inout q: Q) { q.p.a = 30 }
fn setn(inout q: Q) { q.n = 31 }
fn sett(inout t: (U32, U32)) { t.0 = 20 }
fn sett1(inout t: (U32, U32)) { t.1 = 9 }
";

// ---- the forms

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[rustfmt::skip]
enum Key { Local, Field, Len, Slice, SliceLit }

#[rustfmt::skip]
const KEYS: [(Key, &str); 5] = [(Key::Local, "local"), (Key::Field, "field"), (Key::Len, "len"), (Key::Slice, "slice"), (Key::SliceLit, "slice_lit")];

impl Key {
    fn span(self) -> bool {
        self != Key::Local && self != Key::Field
    }

    fn sliced(self) -> bool {
        matches!(self, Key::Slice | Key::SliceLit)
    }

    fn bound(self) -> E {
        match self {
            Key::Local | Key::Field => E::Lit(8),
            Key::Len | Key::Slice => E::Len,
            Key::SliceLit => E::Lit(3),
        }
    }

    /// The tables the form runs with (the length of the array, of the `Span`), the values of `i0` and of `j0`.
    fn grid(self, dense: bool, inner: bool) -> (Vec<u64>, Vec<u64>, Vec<u64>) {
        let ls = if self.sliced() { vec![4, 6] } else { vec![7, 8, 9] };
        let is = match (self, dense) {
            (Key::Local | Key::Field, false) => vec![0, 7, 8, 9, TOP],
            (Key::Local | Key::Field, true) => vec![0, 1, 6, 7, 8, 9, 10, 255, 256, 65535, 1 << 31, TOP],
            (Key::Len, _) => vec![0, 6, 7, 8, 9, 10, TOP],
            (Key::Slice, _) => vec![0, 1, 2, 3, 4, 5, TOP],
            (Key::SliceLit, _) => vec![0, 2, 3, 4, TOP],
        };
        let js = if inner || self.sliced() { vec![0, 1, 2] } else { vec![0] };
        (ls, is, js)
    }
}

/// One form: the function (the text after its header), and what the model says for each call `(l, i0, j0)`.
#[rustfmt::skip]
struct Form { shape: &'static str, kill: &'static str, key: &'static str, span: bool, inout: bool, notab: bool, extra: u8, body: String, calls: Vec<(u64, u64, u64, Option<u64>)> }

#[rustfmt::skip]
const SHAPES: [&str; 14] = ["then", "else", "return", "panic", "break", "continue", "assert", "and_rhs", "or_rhs", "while", "while_and", "if_value", "if_index", "else_returns"];
#[rustfmt::skip]
const KILLS: [&str; 12] = [
    "none", "assign", "inout", "whole", "other", "inner_loop", "loop_after_read", "for_end", "while_cond", "guard_rhs", "struct_inout", "struct_inout_other",
];

fn plus(e: E, n: u64) -> E {
    E::Add(Box::new(e), Box::new(E::Lit(n)))
}

fn cmp(op: &'static str, a: E, b: E) -> C {
    C::Cmp(op, a, b)
}

fn idx_key() -> E {
    E::Idx(Box::new(E::V(KEY)))
}

fn bump_key() -> S {
    S::Set(KEY, plus(E::V(KEY), 1))
}

/// The statements for the kill `d` that come before the read (`None` for the kills that go around the read or in the condition).
fn pre(d: usize) -> Option<Vec<S>> {
    Some(match d {
        0 => vec![],
        1 => vec![bump_key()],
        2 => vec![S::Bump(KEY)],
        3 => vec![S::Whole(KEY)],
        4 => vec![S::Set(OTH, plus(E::V(OTH), 1))],
        5 => vec![S::For(E::Rem(Box::new(E::J0), 3), vec![bump_key()])],
        // a call that has the whole struct `p` `inout` (the key `p.a` of the field key): one that writes the key, one that writes only `p.b`
        10 => vec![S::CallP(2, KEY)],
        11 => vec![S::CallP(1, OTH)],
        _ => return None,
    })
}

/// The statements between the guard and the end of its arm, with the read.
fn mid(d: usize) -> Option<Vec<S>> {
    let read = S::Add(idx_key());
    let wrote = || E::Blk(vec![bump_key()], Box::new(E::Lit(2)));
    if let Some(mut p) = pre(d) {
        p.push(read);
        return Some(p);
    }
    Some(match d {
        6 => vec![S::For(E::Lit(2), vec![read, bump_key()])],
        7 => vec![S::For(wrote(), vec![read])],
        8 => {
            let c = cmp("<", E::V(CNT), E::Lit(1));
            let step = S::Set(CNT, plus(E::V(CNT), 1));
            vec![S::While(C::Blk(vec![bump_key()], Box::new(c)), vec![step, read])]
        }
        9 => vec![read],
        _ => return None,
    })
}

/// The statements of the shape `shape` and the kill `d` over `key`; `None` when the kill does not go with the shape.
fn shape_body(key: Key, shape: usize, d: usize) -> Option<Vec<S>> {
    let (lt, ge) = (cmp("<", E::V(KEY), key.bound()), cmp(">=", E::V(KEY), key.bound()));
    // the guard with the kill in its right operand (`d` is 9), else the guard
    let guard = |c: C| if d == 9 { C::And(Box::new(c), Box::new(C::Step(KEY))) } else { c };
    let small = || cmp("<", idx_key(), E::Lit(105));
    let pay = |n| vec![S::Add(E::Lit(n))];
    let m = mid(d);
    let pre_kill = pre(d).is_some();
    Some(match shape {
        0 => vec![S::If(guard(lt), m?, vec![])],
        1 if d != 9 => vec![S::If(ge, pay(1000), m?)],
        2 | 3 if d != 9 => {
            let leave = if shape == 2 { S::Ret(7) } else { S::Panic };
            [vec![S::If(ge, vec![leave], vec![])], m?].concat()
        }
        4 | 5 if d != 9 => {
            let leave = if shape == 4 { S::Break } else { S::Cont };
            vec![S::For(E::Lit(2), [vec![S::If(ge, vec![leave], vec![])], m?].concat())]
        }
        6 if d != 9 => [vec![S::Assert(lt)], m?].concat(),
        7 if d == 0 || d == 9 => {
            vec![S::If(C::And(Box::new(guard(lt)), Box::new(small())), pay(1), pay(2))]
        }
        8 if d == 0 || d == 9 => {
            let rhs = if d == 9 { C::And(Box::new(C::Step(KEY)), Box::new(small())) } else { small() };
            vec![S::If(C::Or(Box::new(ge), Box::new(rhs)), pay(1), pay(2))]
        }
        9 => {
            let mut body = m?;
            body.push(bump_key());
            vec![S::While(guard(lt), body)]
        }
        10 if d == 0 || d == 9 => {
            vec![S::While(C::And(Box::new(guard(lt)), Box::new(small())), [pay(1), vec![bump_key()]].concat())]
        }
        11 if pre_kill || d == 9 => {
            let arm = E::Blk(pre(d).unwrap_or_default(), Box::new(idx_key()));
            vec![S::Add(E::IfVal(Box::new(guard(lt)), Box::new(arm), Box::new(E::Lit(0))))]
        }
        12 if pre_kill => {
            let arm = E::Blk(pre(d)?, Box::new(E::V(KEY)));
            vec![S::Add(E::Idx(Box::new(E::IfVal(Box::new(lt), Box::new(arm), Box::new(E::Lit(0))))))]
        }
        13 if pre_kill => vec![S::If(lt, pre(d)?, vec![S::Ret(7)]), S::Add(idx_key())],
        _ => return None,
    })
}

fn ast_form(key: Key, label: &'static str, shape: usize, d: usize, dense: bool) -> Option<Form> {
    // the kills that call with the whole struct `inout` go with the field key
    if d >= 10 && key != Key::Field {
        return None;
    }
    let body = shape_body(key, shape, d)?;
    let (ls, is, js) = key.grid(dense, d == 5);
    let field = key == Key::Field;
    let nm = Nm {
        key: if field { "p.a" } else { "i" },
        oth: if field { "p.b" } else { "j" },
        tab: if key.sliced() { "ys" } else { "xs" },
    };
    let mut text = String::new();
    if field {
        text.push_str("var p = P { a: i0, b: j0 }\n");
    } else {
        text.push_str("var i = i0\nvar j = j0\n");
    }
    if key.sliced() {
        text.push_str("let ys = xs.slice(j0 % 3, 4)\n");
    }
    text.push_str("var c: U32 = 0\nvar s: U32 = 0\n");
    text.push_str(&lines(&body, &nm));
    let _ = writeln!(text, "s + {} + c", nm.oth);
    let mut calls = Vec::new();
    for &l in &ls {
        for &i in &is {
            for &j in &js {
                let (a, len) = if key.sliced() { (j % 3, 4 - j % 3) } else { (0, l) };
                let mut m = M { v: [i, j, 0, 0, 0, 0], j0: j, len, base: a, fuel: 1000 };
                let out = match run(&body, &mut m) {
                    Ok(()) => add(m.v[ACC], m.v[OTH]).and_then(|x| add(x, m.v[CNT])).ok(),
                    Err(X::Ret(n)) => Some(n),
                    Err(X::Panic) => None,
                    Err(_) => panic!("a `break` or `continue` outside a loop"),
                };
                calls.push((l, i, j, out));
            }
        }
    }
    Some(Form {
        shape: SHAPES[shape],
        kill: KILLS[d],
        key: label,
        span: key.span(),
        inout: false,
        notab: false,
        extra: 0,
        body: text,
        calls,
    })
}

/// The forms of the shapes, kills and keys: all of them, or those of the gate (every sixth; the shapes of few forms (the right operands of `&&` and `||`, a `while` with a read in its condition) all; the kills that matter most (an assignment, an `inout` call, a whole assignment, a call with the whole struct `inout`) in the `then` of every key).
fn ast_forms(all: bool) -> Vec<Form> {
    let mut out = Vec::new();
    let mut n = 0;
    for shape in 0..SHAPES.len() {
        for d in 0..KILLS.len() {
            for (key, label) in KEYS {
                let Some(f) = ast_form(key, label, shape, d, all) else { continue };
                n += 1;
                if all
                    || n % 6 == 0
                    || [7, 8, 10].contains(&shape)
                    || (shape == 0 && (1..=3).contains(&d))
                    || (shape == 0 && d >= 10)
                {
                    out.push(f);
                }
            }
        }
    }
    out
}

// ---- the forms written by hand

const SPAN: u8 = 1;
const INOUT: u8 = 3;
const ONE_I: u8 = 4;
const NO_TAB: u8 = 8;
const TWO: u8 = 17;
const PLANE: u8 = 33;
/// The second `Span` of `TWO` (`ys`) and the planar argument of `PLANE` (`v` is `[xs, ys]`) is a table of this length.
const YS_LEN: u64 = 5;
const EXTRA_YS: u8 = 1;
const EXTRA_PLANE: u8 = 2;

/// A form written by hand: `flags` (`SPAN`: the table is a `Span` argument, `INOUT`: `inout xs`, `ONE_I`: `i0` is 0, `NO_TAB`: the function makes its own table, `TWO`: a second `Span` argument `ys` of `YS_LEN` elements after `xs`, `PLANE`: the one argument `v: [Span[U32]; 2]`
/// that is `[xs, ys]` (with `INOUT`, `inout v`), else the edges of the guard 8 or of the length), the lengths of the table and the values of `j0`,
/// the text of the function (after the table), and what it does for `(i0, j0, l)` (`None`: a panic).
struct Hand {
    name: &'static str,
    flags: u8,
    ls: &'static [u64],
    js: &'static [u64],
    body: &'static str,
    model: fn(u64, u64, u64) -> Option<u64>,
}

const fn h(
    name: &'static str,
    flags: u8,
    ls: &'static [u64],
    js: &'static [u64],
    body: &'static str,
    model: fn(u64, u64, u64) -> Option<u64>,
) -> Hand {
    Hand { name, flags, ls, js, body, model }
}

/// The element `100 + i` of a table of `l`, `None` (a panic) out of range.
fn at(i: u64, l: u64) -> Option<u64> {
    (i < l).then_some(100 + i)
}

/// The sum of the elements `a` to `b - 1` of a table (the element at `t` is `100 + t`), for `a <= b`.
fn run_sum(a: u64, b: u64) -> u64 {
    (b - a) * 100 + (b - a) * (a + b).saturating_sub(1) / 2
}

/// The element at `k` of a table of `l` (the element at `t` is `100 + t`) as the index of a table of `n` (the same elements): the element of that one, `None` (a panic) when `k` is not in the first or its value is not below `n`.
fn via(k: u64, l: u64, n: u64) -> Option<u64> {
    at(at(k, l)?, n)
}

/// The value of an `if` with the condition `c`: the read when it holds, 5 otherwise.
fn pick(c: bool, i: u64, l: u64) -> Option<u64> {
    if c { at(i, l) } else { Some(5) }
}

// The forms of the repairs of the plan, from §3.4 (a `+` that does not fit panics, `+%` and `+|` do not) and §3.5 (`&&` and `||` evaluate the right when the left does not decide, an `if` and a `match` the arm taken).
#[rustfmt::skip]
const HANDS: &[Hand] = &[
    // a `match` with a guard arm, an `assert` in an arm, a `for` and a `while` that run no turn: the read after them has no fact of the guard on all its paths
    h("match_guard_arm", 0, &[7, 8, 9], &[0], "let y = match i0 {\n_ if i0 >= 8 => 0,\n_ => 1,\n}\ny + xs[i0]\n", |i, _, l| at(i, l).map(|x| x + u64::from(i < 8))),
    h("assert_in_an_arm", 0, &[7, 8, 9], &[0, 1], "match j0 % 2 {\n0 => { assert i0 < 8 },\n_ => {},\n}\nxs[i0]\n", |i, j, l| if j % 2 == 0 && i >= 8 { None } else { at(i, l) }),
    h("assert_in_a_for_of_no_turn", 0, &[7, 8, 9], &[0, 1], "for _ in 0 ..< j0 % 2 {\nassert i0 < 8\n}\nxs[i0]\n", |i, j, l| if j % 2 == 1 && i >= 8 { None } else { at(i, l) }),
    h("assert_in_a_while_of_no_turn", 0, &[7, 8, 9], &[0, 1], "var c: U32 = 0\nwhile c < j0 % 2 {\nassert i0 < 8\nc = c + 1\n}\nxs[i0]\n", |i, j, l| if j % 2 == 1 && i >= 8 { None } else { at(i, l) }),
    h("assert_in_the_right_of_and", 0, &[7, 8, 9], &[0, 1], "let ok = j0 > 0 && ({\nassert i0 < 8\ntrue\n})\nif ok {\nxs[i0] + 1\n} else {\nxs[i0]\n}\n", |i, j, l| if j > 0 && i >= 8 { None } else { at(i, l).map(|x| x + u64::from(j > 0)) }),
    h("assert_in_an_if_value_arm", 0, &[7, 8, 9], &[0, 1], "let y = if j0 > 0 {\nassert i0 < 8\n1\n} else {\n2\n}\nxs[i0] + y\n", |i, j, l| if j > 0 && i >= 8 { None } else { at(i, l).map(|x| x + if j > 0 { 1 } else { 2 }) }),
    // `x + k < e` says `x < e - k` only for the `+` that panics when it does not fit
    h("wrapping_add_in_the_guard", 0, &[7, 8, 9], &[0], "if i0 +% 1 < 8 { xs[i0] } else { 5 }\n", |i, _, l| pick((i + 1) % (TOP + 1) < 8, i, l)),
    h("saturating_add_in_the_guard", 0, &[7, 8, 9], &[0], "if i0 +| 1 < 8 { xs[i0] } else { 5 }\n", |i, _, l| pick((i + 1).min(TOP) < 8, i, l)),
    h("checked_add_in_the_guard", 0, &[7, 8, 9], &[0], "if i0 + 1 < 8 { xs[i0 + 1] - xs[i0] } else { 5 }\n", |i, _, l| {
        if i == TOP { None } else if i + 1 < 8 { at(i + 1, l).and(at(i, l)).map(|_| 1) } else { Some(5) }
    }),
    // the arm that goes on after an `else` that returns: the key written in it, another variable written in it
    h("write_in_the_arm_that_goes_on", 0, &[7, 8, 9, 12], &[0], "var i = i0\nif i < 8 {\ni = i + 4\n} else {\nreturn 5\n}\nxs[i]\n", |i, _, l| if i >= 8 { Some(5) } else { at(i + 4, l) }),
    h("other_write_in_the_arm_that_goes_on", 0, &[7, 8, 9], &[0, 2], "var j = j0\nif i0 < 8 {\nj = j + 4\n} else {\nreturn 5\n}\nxs[i0] + j\n", |i, j, l| if i >= 8 { Some(5) } else { at(i, l).map(|x| x + j + 4) }),
    // an operand of `&&` that is not about the key, a bound that is a call, `||` of two keys (the read is under `i < 8 || j < 8`, which says nothing of `i`)
    h("and_with_a_call_that_is_not_a_bound", 0, &[7, 8, 9], &[0, 1], "if i0 < 8 && pos(j0) { xs[i0] } else { 5 }\n", |i, j, l| pick(i < 8 && j > 0, i, l)),
    h("bound_is_a_call", 0, &[7, 8, 9], &[0, 3, 4], "if i0 < g(j0) { xs[i0] } else { 5 }\n", |i, j, l| pick(i < j + 5, i, l)),
    h("bound_is_a_call_and_a_literal", 0, &[7, 8, 9], &[0, 3, 4], "if i0 < g(j0) && i0 < 8 { xs[i0] } else { 5 }\n", |i, j, l| pick(i < j + 5 && i < 8, i, l)),
    h("or_of_two_keys", 0, &[7, 8, 9], &[3, 8, 20], "if (i0 < 8) || (j0 < 8) { xs[i0] } else { 5 }\n", |i, j, l| pick(i < 8 || j < 8, i, l)),
    // a read that does not run, an `if` value that is the index, the end of a `for` under a guard
    h("dead_read_under_contrary_guards", 0, &[7, 8], &[0], "if i0 < 8 {\nif i0 >= 8 { xs[i0] } else { 1 }\n} else { 2 }\n", |i, _, _| Some(if i < 8 { 1 } else { 2 })),
    h("if_value_that_adds_one", 0, &[7, 8, 9], &[0], "let n = if i0 >= 7 { 0 } else { i0 + 1 }\nxs[n]\n", |i, _, l| at(if i >= 7 { 0 } else { i + 1 }, l)),
    h("for_end_under_a_guard", 0, &[7, 8, 9], &[0], "var s: U32 = 0\nif i0 <= 8 {\nfor t in 0 ..< i0 {\ns = s + xs[t]\n}\n}\ns\n", |i, _, l| {
        if i > 8 { Some(0) } else { (0..i).try_fold(0, |s, t| at(t, l).map(|x| s + x)) }
    }),
    // the arm that does not go on writes (the guard stays), the arm that goes on writes and the other is empty (the guard is gone at the merge)
    h("else_arm_writes_then_goes_on", 0, &[7, 8, 9], &[0], "var i = i0\nif i < 8 {\n} else {\ni = i + 1\nreturn 5\n}\nxs[i]\n", |i, _, l| if i < 8 { at(i, l) } else if i == TOP { None } else { Some(5) }),
    h("then_arm_writes_else_arm_empty", 0, &[7, 8, 9, 12], &[0], "var i = i0\nif i < 8 {\ni = i + 4\n} else {\n}\nxs[i]\n", |i, _, l| at(if i < 8 { i + 4 } else { i }, l)),
    // a struct that holds the table (`b.xs[b.n]`, the `put_byte` of std): the key a field, a write through the field, a call that writes it, the bound 9 for a table of 8, a table that is written
    h("table_in_a_struct_written_then_counted", NO_TAB, &[8], &[0], "var b = B { xs: ramp(), n: i0 }\nif b.n < 8 {\nb.xs[b.n] = 7\nb.n = b.n + 1\n}\nb.xs[0] + (b.n % 16)\n", |i, _, _| Some(if i < 8 { (if i == 0 { 7 } else { 100 }) + (i + 1) % 16 } else { 100 + i % 16 })),
    h("table_in_a_struct_bound_nine", NO_TAB, &[8], &[0], "var b = B { xs: ramp(), n: i0 }\nvar s: U32 = 0\nif b.n < 9 {\ns = b.xs[b.n]\n}\ns\n", |i, _, _| if i < 9 { at(i, 8) } else { Some(0) }),
    h("table_in_a_struct_counted_by_a_call_in_the_arm", NO_TAB, &[8], &[0], "var b = B { xs: ramp(), n: i0 }\nif b.n < 8 {\nlet _ = bump(inout b.n)\n}\nb.xs[b.n]\n", |i, _, _| at(if i < 8 { i + 1 } else { i }, 8)),
    h("written_element_under_bound_nine", NO_TAB, &[8], &[0], "var zs: [U32; 8] = ramp()\nif i0 < 9 {\nzs[i0] = 7\n}\nzs[0] + zs[7]\n", |i, _, _| match i { 8 => None, 0..8 => Some((if i == 0 { 7 } else { 100 }) + (if i == 7 { 7 } else { 107 })), _ => Some(207) }),
    // a `Span`: its length bounds the index with an `inout xs` between, `xs.len()` the end of a `for`, a `slice`
    h("len_bound_and_inout_call", INOUT, &[7, 8, 9], &[0], "var s: U32 = 0\nif i0 < xs.len() {\ntouch(inout xs)\ns = xs[i0]\n}\ns + j0\n", |i, _, l| Some(if i < l { if i == 0 { 7 } else { 100 + i } } else { 0 })),
    h("for_over_len", SPAN | ONE_I, &[1, 7, 9], &[0], "var s: U32 = 0\nfor t in 0 ..< xs.len() {\ns = s + xs[t]\n}\ns + i0 + j0\n", |_, _, l| Some((0..l).map(|t| 100 + t).sum())),
    h("for_over_len_with_inout_call", INOUT | ONE_I, &[1, 7, 9], &[0], "var s: U32 = 0\nfor t in 0 ..< xs.len() {\ntouch(inout xs)\ns = s + xs[t]\n}\ns + i0 + j0\n", |_, _, l| Some(7 + (1..l).map(|t| 100 + t).sum::<u64>())),
    h("slice_of_three", SPAN | ONE_I, &[3, 4, 5], &[0], "if xs.len() >= 4 {\nlet ys = xs.slice(1, 4)\nys[0] + ys[2] + i0 + j0\n} else { 5 }\n", |_, _, l| Some(if l >= 4 { 204 } else { 5 })),
    h("slice_of_three_read_at_a_mod_of_four", SPAN, &[3, 4, 5], &[0], "if xs.len() >= 4 {\nlet ys = xs.slice(1, 4)\nys[i0 % 4] + j0\n} else { 5 }\n", |i, _, l| if l < 4 { Some(5) } else if i % 4 < 3 { Some(101 + i % 4) } else { None }),
    // the whole struct `inout`: a call that writes the key (`p.a` is 20 after it: in range only for a table of 21), one that writes only `p.b`, one through a callee, one that adds 1 to the key between two reads
    h("struct_inout_writes_the_key", 0, &[8, 21], &[0], "var p = P { a: i0, b: j0 }\nif p.a < 8 {\nsetp(inout p)\nxs[p.a]\n} else { 5 }\n", |i, _, l| if i < 8 { at(20, l) } else { Some(5) }),
    h("struct_inout_writes_the_other_field", 0, &[7, 8, 9], &[0, 1], "var p = P { a: i0, b: j0 }\nif p.a < 8 {\nwrb(inout p)\nxs[p.a] + p.b\n} else { 5 }\n", |i, j, l| if i < 8 { at(i, l).map(|x| x + j + 3) } else { Some(5) }),
    h("struct_inout_through_a_callee", 0, &[8, 21], &[0], "var p = P { a: i0, b: j0 }\nif p.a < 8 {\nviap(inout p)\nxs[p.a]\n} else { 5 }\n", |i, _, l| if i < 8 { at(20, l) } else { Some(5) }),
    h("struct_inout_adds_one_between_two_reads", 0, &[7, 8, 9, 10], &[0], "var p = P { a: i0, b: j0 }\nvar s: U32 = 0\nif p.a < 8 {\ns = s + xs[p.a]\nwr(inout p)\ns = s + xs[p.a]\n}\ns\n", |i, _, l| if i < 8 { Some(at(i, l)? + at(i + 1, l)?) } else { Some(0) }),
    // the whole tuple `inout`: a call that writes the key `t.0`, one that writes only `t.1`
    h("tuple_inout_writes_the_key", 0, &[8, 21], &[0], "var t = (i0, j0)\nif t.0 < 8 {\nsett(inout t)\nxs[t.0]\n} else { 5 }\n", |i, _, l| if i < 8 { at(20, l) } else { Some(5) }),
    h("tuple_inout_writes_the_other_element", 0, &[7, 8, 9], &[0, 1], "var t = (i0, j0)\nif t.0 < 8 {\nsett1(inout t)\nxs[t.0] + t.1\n} else { 5 }\n", |i, _, l| if i < 8 { at(i, l).map(|x| x + 9) } else { Some(5) }),
    // the path of a field of a field: `inout q.p` and `inout q` write `q.p.a` (20 and 30), `inout q.r` and a write of `q.n` or `q.p.b` do not; a whole assignment of the path, of the root and of a sibling
    h("nested_inout_of_the_path_writes_the_key", 0, &[8, 21], &[0], "var q = Q { p: P { a: i0, b: 0 }, r: P { a: 0, b: 0 }, n: j0 }\nif q.p.a < 8 {\nsetp(inout q.p)\nxs[q.p.a]\n} else { 5 }\n", |i, _, l| if i < 8 { at(20, l) } else { Some(5) }),
    h("nested_inout_of_the_root_writes_the_key", 0, &[8, 31], &[0], "var q = Q { p: P { a: i0, b: 0 }, r: P { a: 0, b: 0 }, n: j0 }\nif q.p.a < 8 {\nsetq(inout q)\nxs[q.p.a]\n} else { 5 }\n", |i, _, l| if i < 8 { at(30, l) } else { Some(5) }),
    h("nested_inout_of_a_sibling", 0, &[7, 8, 9], &[0], "var q = Q { p: P { a: i0, b: 0 }, r: P { a: 0, b: 0 }, n: j0 }\nif q.p.a < 8 {\nsetp(inout q.r)\nxs[q.p.a] + q.r.a\n} else { 5 }\n", |i, _, l| if i < 8 { at(i, l).map(|x| x + 20) } else { Some(5) }),
    h("nested_inout_of_the_root_writes_another_field", 0, &[7, 8, 9], &[0], "var q = Q { p: P { a: i0, b: 0 }, r: P { a: 0, b: 0 }, n: j0 }\nif q.p.a < 8 {\nsetn(inout q)\nxs[q.p.a] + q.n\n} else { 5 }\n", |i, _, l| if i < 8 { at(i, l).map(|x| x + 31) } else { Some(5) }),
    h("nested_inout_of_the_path_writes_the_other_field", 0, &[7, 8, 9], &[0], "var q = Q { p: P { a: i0, b: 0 }, r: P { a: 0, b: 0 }, n: j0 }\nif q.p.a < 8 {\nwrb(inout q.p)\nxs[q.p.a] + q.p.b\n} else { 5 }\n", |i, _, l| if i < 8 { at(i, l).map(|x| x + 3) } else { Some(5) }),
    h("nested_whole_assignment_of_the_path", 0, &[7, 8, 9, 12], &[0], "var q = Q { p: P { a: i0, b: 0 }, r: P { a: 0, b: 0 }, n: j0 }\nif q.p.a < 8 {\nq.p = P { a: q.p.a + 2, b: 0 }\nxs[q.p.a]\n} else { 5 }\n", |i, _, l| if i < 8 { at(i + 2, l) } else { Some(5) }),
    h("nested_whole_assignment_of_the_root", 0, &[7, 8, 9, 12], &[0], "var q = Q { p: P { a: i0, b: 0 }, r: P { a: 0, b: 0 }, n: j0 }\nif q.p.a < 8 {\nq = Q { p: P { a: q.p.a + 2, b: 0 }, r: q.r, n: q.n }\nxs[q.p.a]\n} else { 5 }\n", |i, _, l| if i < 8 { at(i + 2, l) } else { Some(5) }),
    h("nested_whole_assignment_of_a_sibling", 0, &[7, 8, 9], &[0], "var q = Q { p: P { a: i0, b: 0 }, r: P { a: 0, b: 0 }, n: j0 }\nif q.p.a < 8 {\nq.r = P { a: 9, b: 9 }\nxs[q.p.a] + q.r.a\n} else { 5 }\n", |i, _, l| if i < 8 { at(i, l).map(|x| x + 9) } else { Some(5) }),
    // a condition that is a `&&` or a `||`: the facts of its operands do not outlive it (the read comes after the `if` and after the `while`), the true `||` and the false `&&` say nothing of the key, the false `||` says the key is under the bound
    h("and_after", 0, &[7, 8, 9], &[0, 1], "var s: U32 = 0\nif i0 < 8 && pos(j0) {\ns = s + 1\n}\ns + xs[i0]\n", |i, j, l| at(i, l).map(|x| x + u64::from(i < 8 && j > 0))),
    h("and_after_the_key_on_the_right", 0, &[7, 8, 9], &[0, 1], "var s: U32 = 0\nif pos(j0) && i0 < 8 {\ns = s + 1\n}\ns + xs[i0]\n", |i, j, l| at(i, l).map(|x| x + u64::from(i < 8 && j > 0))),
    h("and_else_after", 0, &[7, 8, 9], &[0, 1], "var s: U32 = 0\nif i0 < 8 && pos(j0) {\ns = s + 1\n} else {\ns = s + 2\n}\ns + xs[i0]\n", |i, j, l| at(i, l).map(|x| x + if i < 8 && j > 0 { 1 } else { 2 })),
    h("or_after", 0, &[7, 8, 9], &[0, 1], "var s: U32 = 0\nif i0 >= 8 || pos(j0) {\ns = s + 1\n}\ns + xs[i0]\n", |i, j, l| at(i, l).map(|x| x + u64::from(i >= 8 || j > 0))),
    h("or_else_after", 0, &[7, 8, 9], &[0, 1], "var s: U32 = 0\nif i0 < 8 || pos(j0) {\ns = s + 1\n} else {\ns = s + 2\n}\ns + xs[i0]\n", |i, j, l| at(i, l).map(|x| x + if i < 8 || j > 0 { 1 } else { 2 })),
    h("or_leaves", 0, &[7, 8, 9], &[0, 1], "if i0 >= 8 || pos(j0) {\nreturn 5\n}\nxs[i0]\n", |i, j, l| if i >= 8 || j > 0 { Some(5) } else { at(i, l) }),
    h("and_leaves", 0, &[7, 8, 9], &[0, 1], "if i0 >= 8 && pos(j0) {\nreturn 5\n}\nxs[i0]\n", |i, j, l| if i >= 8 && j > 0 { Some(5) } else { at(i, l) }),
    h("while_and_after", 0, &[7, 8, 9, 17], &[0, 1], "var i = i0\nvar s: U32 = 0\nwhile i < 8 && pos(j0) {\ns = s + 1\ni = i + 8\n}\ns + xs[i]\n", |i, j, l| {
        let (s, k) = if i < 8 && j > 0 { (1, i + 8) } else { (0, i) };
        at(k, l).map(|x| x + s)
    }),
    h("while_or_after", 0, &[7, 8, 9], &[0], "var c: U32 = 0\nwhile i0 >= 8 || c < 1 {\nc = c + 1\nif c > 2 { break }\n}\nxs[i0] + c\n", |i, _, l| at(i, l).map(|x| x + if i < 8 { 1 } else { 3 })),
    // two loops in a function (the one that reads and writes the key, one that writes nothing, or only another variable, before and after it), loops in a loop (the outer reads, the inner writes the key, or another variable; the outer writes after the inner reads)
    h("two_loops_the_writer_first", 0, &[7, 8, 9, 12], &[0], "var i = i0\nvar s: U32 = 0\nif i < 8 {\nfor _ in 0 ..< 2 {\ns = s + xs[i]\ni = i + 4\n}\nfor _ in 0 ..< 2 {\ns = s + 1\n}\n}\ns\n", |i, _, l| if i < 8 { Some(at(i, l)? + at(i + 4, l)? + 2) } else { Some(0) }),
    h("two_loops_the_writer_second", 0, &[7, 8, 9, 12], &[0], "var i = i0\nvar s: U32 = 0\nif i < 8 {\nfor _ in 0 ..< 2 {\ns = s + 1\n}\nfor _ in 0 ..< 2 {\ns = s + xs[i]\ni = i + 4\n}\n}\ns\n", |i, _, l| if i < 8 { Some(at(i, l)? + at(i + 4, l)? + 2) } else { Some(0) }),
    h("three_loops_the_writer_first", 0, &[7, 8, 9, 12], &[0, 1], "var i = i0\nvar j = j0\nvar s: U32 = 0\nif i < 8 {\nfor _ in 0 ..< 2 {\ns = s + xs[i]\ni = i + 4\n}\nfor _ in 0 ..< 2 {\nj = j + 1\n}\nfor _ in 0 ..< 2 {\ns = s + 1\n}\n}\ns + j\n", |i, j, l| {
        if i < 8 { Some(at(i, l)? + at(i + 4, l)? + 2 + j + 2) } else { Some(j) }
    }),
    h("two_whiles_the_writer_first", 0, &[7, 8, 9, 12], &[0], "var i = i0\nvar c: U32 = 0\nvar s: U32 = 0\nif i < 8 {\nwhile c < 2 {\nc = c + 1\ns = s + xs[i]\ni = i + 4\n}\nwhile c < 4 {\nc = c + 1\ns = s + 1\n}\n}\ns\n", |i, _, l| if i < 8 { Some(at(i, l)? + at(i + 4, l)? + 2) } else { Some(0) }),
    h("nested_the_outer_reads_the_inner_writes", 0, &[7, 8, 9, 12, 17], &[0], "var i = i0\nvar s: U32 = 0\nif i < 8 {\nfor _ in 0 ..< 2 {\ns = s + xs[i]\nfor _ in 0 ..< 2 {\ni = i + 4\n}\n}\n}\ns\n", |i, _, l| if i < 8 { Some(at(i, l)? + at(i + 8, l)?) } else { Some(0) }),
    h("nested_the_inner_writes_another_variable", 0, &[7, 8, 9], &[0, 1], "var i = i0\nvar j = j0\nvar s: U32 = 0\nif i < 8 {\nfor _ in 0 ..< 2 {\ns = s + xs[i]\nfor _ in 0 ..< 2 {\nj = j + 1\n}\n}\n}\ns + j\n", |i, j, l| if i < 8 { Some(2 * at(i, l)? + j + 4) } else { Some(j) }),
    h("nested_the_outer_writes_after_the_inner_reads", 0, &[7, 8, 9, 12], &[0], "var i = i0\nvar s: U32 = 0\nif i < 8 {\nfor _ in 0 ..< 2 {\nfor _ in 0 ..< 2 {\ns = s + xs[i]\n}\ni = i + 4\n}\n}\ns\n", |i, _, l| if i < 8 { Some(2 * at(i, l)? + 2 * at(i + 4, l)?) } else { Some(0) }),
    // W8-20 U2/t, the length of a `Span` (spec §5.3: `len()`, `slice(from, to)` is the half open `[from, to)` and panics out of range or reversed, the planar argument `[Span[T]; N]` and its channel `xs[k]`; §5.4: `let ys = xs` and `xs.slice(a, b)` borrow; §9.2: an index out of range panics; §3.4: a `-` below 0 and a `+` past the top panic).
    // The names are `span_<family>_<form>`: `len` (loops and guards on the length, the smaller of the length and k, a name for the same view, the length less k), `elem` (the elements written in a loop over the length), `arg` (a callee that loops over its `Span`, an `inout` callee that writes the elements),
    // `write_to` (the `while` of `write_to` of std under the length of the struct and of the `Span`), `two` (two `Span` of 4 to 6 and of 5 elements, the one taken for the other), `c12` (`i + 1 < xs.len()`), `slice` (a `slice` of arguments read with no condition), `plane` (a channel of a planar argument).
    h("span_len_for_min_of_len_and_k", SPAN | ONE_I, &[3, 5, 7], &[0, 2, 3, 5, 7, 8, TOP], "let n = min(xs.len(), j0)\nvar s: U32 = 0\nfor t in 0 ..< n {\ns = s + xs[t]\n}\ns + i0\n", |_, j, l| Some(run_sum(0, j.min(l)))),
    h("span_len_for_min_of_len_and_k_two_spans", TWO | ONE_I, &[4, 5, 6], &[0, 3, 5, 6, TOP], "let n = min(xs.len(), j0)\nvar s: U32 = 0\nfor t in 0 ..< n {\ns = s + xs[t] + ys[t]\n}\ns + i0\n", |_, j, l| {
        let n = j.min(l);
        if n > YS_LEN { None } else { Some(2 * run_sum(0, n)) }
    }),
    h("span_len_if_min_of_len_and_k_two_spans", TWO, &[4, 5, 6], &[0, 3, 5, 6, 8, TOP], "let n = min(xs.len(), j0)\nif i0 < n {\nxs[i0] + ys[i0]\n} else { 5 }\n", |i, j, l| if i < j.min(l) { Some(at(i, l)? + at(i, YS_LEN)?) } else { Some(5) }),
    h("span_len_min_of_the_two_lengths", TWO | ONE_I, &[4, 5, 6], &[0], "let n = min(xs.len(), ys.len())\nvar s: U32 = 0\nfor t in 0 ..< n {\ns = s + xs[t] + ys[t]\n}\ns + i0 + j0\n", |_, _, l| Some(2 * run_sum(0, l.min(YS_LEN)))),
    h("span_len_alias_loops_read_the_other_name", SPAN | ONE_I, &[1, 5, 7], &[0], "let ys = xs\nvar s: U32 = 0\nfor t in 0 ..< xs.len() {\ns = s + ys[t]\n}\nfor t in 0 ..< ys.len() {\ns = s + xs[t]\n}\ns + i0 + j0\n", |_, _, l| Some(2 * run_sum(0, l))),
    h("span_len_alias_guard_on_the_other_name", SPAN, &[3, 5, 7], &[0], "let ys = xs\nif i0 < ys.len() {\nxs[i0]\n} else { 5 }\n", |i, _, l| pick(i < l, i, l)),
    h("span_len_slice_from_zero_loop_over_the_span", SPAN | ONE_I, &[3, 5, 7], &[0, 2, 3, 5, 7, 9], "let ys = xs.slice(0, j0)\nvar s: U32 = 0\nfor t in 0 ..< xs.len() {\ns = s + ys[t]\n}\ns + i0\n", |_, j, l| if j == l { Some(run_sum(0, l)) } else { None }),
    h("span_len_slice_from_zero_loop_over_the_slice", SPAN | ONE_I, &[3, 5, 7], &[0, 2, 3, 5, 7, 9], "let ys = xs.slice(0, j0)\nvar s: U32 = 0\nfor t in 0 ..< ys.len() {\ns = s + xs[t]\n}\ns + i0\n", |_, j, l| if j <= l { Some(run_sum(0, j)) } else { None }),
    h("span_len_inclusive_end_k_below_the_length", SPAN | ONE_I, &[3, 5, 7], &[0, 1, 2, 7, 8, TOP], "var s: U32 = 0\nfor t in 0 ..= xs.len() - j0 {\ns = s + xs[t]\n}\ns + i0\n", |_, j, l| if j == 0 || j > l { None } else { Some(run_sum(0, l - j + 1)) }),
    h("span_len_minus_k_under_a_guard_of_at_most", SPAN | ONE_I, &[3, 5, 7], &[0, 1, 3, 7, 8, 9], "if j0 <= xs.len() {\nxs[xs.len() - j0]\n} else { 5 }\n", |_, j, l| if j > l { Some(5) } else if j == 0 { None } else { at(l - j, l) }),
    h("span_len_minus_one_minus_k_under_a_guard", SPAN | ONE_I, &[3, 5, 7], &[0, 1, 3, 7, 8, 9], "if j0 < xs.len() {\nxs[xs.len() - 1 - j0]\n} else { 5 }\n", |_, j, l| if j < l { at(l - 1 - j, l) } else { Some(5) }),
    h("span_len_for_to_the_length_less_k_reads_k_above", SPAN | ONE_I, &[3, 5, 7], &[0, 1, 3, 5, 7, 9], "var s: U32 = 0\nfor t in 0 ..< xs.len() - j0 {\ns = s + xs[t + j0]\n}\ns + i0\n", |_, j, l| if j > l { None } else { Some(run_sum(j, l)) }),
    h("span_len_nested_loops_from_the_outer_index", SPAN | ONE_I, &[1, 5, 7], &[0], "var s: U32 = 0\nfor a in 0 ..< xs.len() {\nfor b in a ..< xs.len() {\ns = s + xs[b] - xs[a]\n}\n}\ns + i0 + j0\n", |_, _, l| Some((0..l).map(|a| (a..l).map(|b| b - a).sum::<u64>()).sum())),
    // the elements written in a loop over the length: by an assignment, by a call that has the element `inout`, after a call that has the whole `Span` `inout`; a write one past the end (the elements shift up by one: all 100 up to the one written last)
    h("span_elem_for_write_each_and_read", INOUT | ONE_I, &[1, 5, 7], &[0, 1, 3], "var s: U32 = 0\nfor t in 0 ..< xs.len() {\nxs[t] = xs[t] * (j0 + 1)\ns = s + xs[t]\n}\nfor t in 0 ..< xs.len() {\ns = s + xs[t]\n}\ns + i0\n", |_, j, l| Some(2 * (j + 1) * run_sum(0, l))),
    h("span_elem_for_inout_element_call", INOUT | ONE_I, &[1, 5, 7], &[0], "var s: U32 = 0\nfor t in 0 ..< xs.len() {\nlet _ = bump(inout xs[t])\ns = s + xs[t]\n}\ns + i0 + j0\n", |_, _, l| Some(run_sum(0, l) + l)),
    h("span_elem_for_whole_inout_call_then_element_write", INOUT | ONE_I, &[1, 5, 7], &[0], "var s: U32 = 0\nfor t in 0 ..< xs.len() {\ntouch(inout xs)\nxs[t] = xs[t] + 1\ns = s + xs[t]\n}\ns + i0 + j0\n", |_, _, l| Some(8 + run_sum(1, l) + (l - 1))),
    h("span_elem_for_write_the_next_element", INOUT | ONE_I, &[3, 5, 7], &[0, 1, 2], "var s: U32 = 0\nfor t in 0 ..< xs.len() - j0 {\nxs[t + 1] = xs[t]\ns = s + xs[t]\n}\ns + i0\n", |_, j, l| if j == 0 || j > l { None } else { Some((l - j) * 100) }),
    h("span_elem_guard_then_write_the_element_and_read_it", INOUT, &[3, 5, 7], &[0], "if i0 < xs.len() {\nxs[i0] = xs[i0] + 1\nxs[i0]\n} else { 5 }\n", |i, _, l| if i < l { Some(101 + i) } else { Some(5) }),
    // a callee: it loops over its own `Span` (a borrow), it writes the elements of its `inout` `Span`, then the caller reads under its own length; a `slice` of the arguments passed on
    h("span_arg_callee_loops_over_its_length", SPAN | ONE_I, &[1, 5, 7], &[0], "total(xs) + i0 + j0\n", |_, _, l| Some(run_sum(0, l))),
    h("span_arg_inout_callee_scales_then_a_callee_totals", INOUT | ONE_I, &[1, 5, 7], &[0, 2, 3], "scale(inout xs, j0)\ntotal(xs) + i0\n", |_, j, l| Some(j * run_sum(0, l))),
    h("span_arg_inout_callee_scales_then_a_guarded_read", INOUT, &[3, 5, 7], &[0, 2, 3], "scale(inout xs, j0)\nif i0 < xs.len() {\nxs[i0]\n} else { 5 }\n", |i, j, l| if i < l { Some((100 + i) * j) } else { Some(5) }),
    h("span_arg_slice_of_the_arguments_to_a_callee", SPAN, &[3, 5, 7], &[0, 3, 5, 7, 9, TOP], "total(xs.slice(i0, j0))\n", |i, j, l| if i > j || j > l { None } else { Some(run_sum(i, j)) }),
    // `write_to` of std: the number written is the smaller of the length of the struct (`p.a`) and of the `Span`; the source `src` has 8 elements, so 9 written from a `Span` of 9 reads past it
    h("span_write_to_while_under_both_lengths", INOUT | ONE_I, &[7, 8, 9], &[0, 3, 8, 9, 12, TOP], "let p = P { a: j0, b: 0 }\nlet src: [U32; 8] = ramp()\nvar k: U32 = 0\nwhile k < p.a && k < xs.len() {\nxs[k] = src[k] + 1\nk = k + 1\n}\nvar s: U32 = 0\nfor t in 0 ..< xs.len() {\ns = s + xs[t]\n}\ns + k * 1000 + i0\n", |_, j, l| {
        let n = j.min(l);
        if n > 8 { None } else { Some(run_sum(0, l) + n + n * 1000) }
    }),
    // two `Span` of different lengths (`ys` has 5): the loop over the one reads the other, a guard on the one that reads the other, the guard of both
    h("span_two_loop_over_the_first_reads_the_second", TWO | ONE_I, &[4, 5, 6], &[0], "var s: U32 = 0\nfor t in 0 ..< xs.len() {\ns = s + ys[t]\n}\ns + i0 + j0\n", |_, _, l| if l > YS_LEN { None } else { Some(run_sum(0, l)) }),
    h("span_two_loop_over_the_second_reads_the_first", TWO | ONE_I, &[4, 5, 6], &[0], "var s: U32 = 0\nfor t in 0 ..< ys.len() {\ns = s + xs[t]\n}\ns + i0 + j0\n", |_, _, l| if l < YS_LEN { None } else { Some(run_sum(0, YS_LEN)) }),
    h("span_two_guard_on_the_first_reads_the_second", TWO, &[4, 5, 6], &[0], "if i0 < xs.len() {\nys[i0]\n} else { 5 }\n", |i, _, l| if i < l { at(i, YS_LEN) } else { Some(5) }),
    h("span_two_guard_on_the_second_reads_the_first", TWO, &[4, 5, 6], &[0], "if i0 < ys.len() {\nxs[i0]\n} else { 5 }\n", |i, _, l| if i < YS_LEN { at(i, l) } else { Some(5) }),
    h("span_two_guard_on_both_reads_both", TWO, &[4, 5, 6], &[0], "if i0 < xs.len() && i0 < ys.len() {\nxs[i0] + ys[i0]\n} else { 5 }\n", |i, _, l| if i < l && i < YS_LEN { Some(2 * (100 + i)) } else { Some(5) }),
    // `i + 1 < xs.len()`: the index plus one, plus k (a `+` past the top panics), the next element in a loop
    h("span_c12_index_plus_one_under_the_length", SPAN, &[3, 5, 7], &[0], "if i0 + 1 < xs.len() {\nxs[i0 + 1] + xs[i0]\n} else { 5 }\n", |i, _, l| if i == TOP { None } else if i + 1 < l { Some(2 * (100 + i) + 1) } else { Some(5) }),
    h("span_c12_index_plus_k_under_the_length", SPAN, &[3, 5, 7], &[0, 1, 2, TOP], "if i0 + j0 < xs.len() {\nxs[i0 + j0]\n} else { 5 }\n", |i, j, l| if i + j > TOP { None } else if i + j < l { at(i + j, l) } else { Some(5) }),
    h("span_c12_neighbours_in_a_for", SPAN | ONE_I, &[1, 5, 7], &[0], "var s: U32 = 0\nfor t in 0 ..< xs.len() {\nif t + 1 < xs.len() {\ns = s + xs[t + 1] - xs[t]\n}\n}\ns + i0 + j0\n", |_, _, l| Some(l - 1)),
    // a `slice` of the arguments `(i0, j0)` read with no condition: it panics when reversed or past the end, the first and last element (an empty slice has no first), one past the end, a slice of a slice, the elements of a slice by the index of the whole
    h("span_slice_first_and_last", SPAN, &[3, 5, 7], &[0, 2, 3, 5, 7, 9], "let ys = xs.slice(i0, j0)\nys[0] + ys[j0 - i0 - 1]\n", |i, j, l| if i >= j || j > l { None } else { Some(100 + i + 100 + j - 1) }),
    h("span_slice_one_past_the_end", SPAN, &[3, 5, 7], &[0, 2, 3, 5, 7, 9], "let ys = xs.slice(i0, j0)\nys[j0 - i0]\n", |_, _, _| None),
    h("span_slice_of_three_unguarded", SPAN, &[3, 4, 5], &[0], "let ys = xs.slice(1, 4)\nys[i0 % 4] + j0\n", |i, _, l| if l < 4 || i % 4 == 3 { None } else { at(i % 4 + 1, l) }),
    h("span_slice_of_a_slice", SPAN, &[3, 5, 7], &[0, 1, 2, 4, 5], "let ys = xs.slice(1, 5)\nlet zs = ys.slice(i0, j0)\nzs.len() + zs[0]\n", |i, j, l| if l < 5 || i >= j || j > 4 { None } else { Some(j - i + 101 + i) }),
    h("span_slice_bounds_in_a_for", SPAN, &[3, 5, 7], &[0, 2, 3, 5, 7, 9], "let ys = xs.slice(i0, j0)\nvar s: U32 = 0\nfor t in 0 ..< ys.len() {\ns = s + xs[i0 + t] - ys[t]\n}\ns + ys.len()\n", |i, j, l| if i > j || j > l { None } else { Some(j - i) }),
    // a planar argument `v` is `[xs, ys]` (`ys` has 5): the guard on the length of a channel, a read of the other channel, a channel bound by a `let`, a loop over one channel that reads the other, an `inout` copy from one to the other
    h("span_plane_guard_on_a_channel", PLANE, &[4, 5, 6], &[0], "if i0 < v[0].len() {\nv[0][i0]\n} else { 5 }\n", |i, _, l| pick(i < l, i, l)),
    h("span_plane_guard_on_a_channel_reads_the_other", PLANE, &[4, 5, 6], &[0], "if i0 < v[0].len() {\nv[1][i0]\n} else { 5 }\n", |i, _, l| if i < l { at(i, YS_LEN) } else { Some(5) }),
    h("span_plane_channel_bound_by_a_let", PLANE, &[4, 5, 6], &[0, 1, 2, 3], "let c = v[j0 % 2]\nif i0 < c.len() {\nc[i0]\n} else { 5 }\n", |i, j, l| {
        let n = if j % 2 == 0 { l } else { YS_LEN };
        pick(i < n, i, n)
    }),
    h("span_plane_loop_over_a_channel_reads_the_other", PLANE | ONE_I, &[4, 5, 6], &[0], "var s: U32 = 0\nfor t in 0 ..< v[0].len() {\ns = s + v[1][t]\n}\ns + i0 + j0\n", |_, _, l| if l > YS_LEN { None } else { Some(run_sum(0, l)) }),
    h("span_plane_inout_copy_between_channels", PLANE | INOUT | ONE_I, &[4, 5, 6], &[0], "for t in 0 ..< v[0].len() {\nv[1][t] = v[0][t] + 1\n}\nvar s: U32 = 0\nfor t in 0 ..< v[1].len() {\ns = s + v[1][t]\n}\ns + i0 + j0\n", |_, _, l| if l > YS_LEN { None } else { Some(run_sum(0, YS_LEN) + l) }),
    // W8-20 U2/t3: an element of a `Span` that is the index of another table (§5.3: `xs[i]` is the element, §9.2: an index out of range panics) after a condition on the length of the `Span` (the element `100 + k` is not the length or a number
    // below it: a table of 4 has no element at 100, one of 101 has the first and not the second, one of 102 has both; §3.4: `as U32` of a `U8` and a `U16`), the relation `==` of an index and the length (§3.4 `i + 1` past the top and `len - 1` below 0 panic), and `max(len, k)` (§9.2 the larger one is not a bound of the `Span`).
    // The names are `span_idx_…` (the element as an index; a table of 4, 101 or 102 in the form), `span_eq_…` (`==` and `!=` of an index and the length), `span_max_…` (`max` of the length and k).
    h("span_idx_eq_two_first_of_a_table_of_four", SPAN | ONE_I, &[0, 1, 2, 3], &[0], "let t: [U32; 4] = ramp()\nvar s: U32 = 0\nif xs.len() == 2 {\ns = t[xs[0]]\n}\ns\n", |_, _, l| if l == 2 { via(0, l, 4) } else { Some(0) }),
    h("span_idx_eq_two_first_of_a_table_of_101", SPAN | ONE_I, &[0, 1, 2, 3], &[0], "let t: [U32; 101] = ramp()\nvar s: U32 = 0\nif xs.len() == 2 {\ns = t[xs[0]]\n}\ns\n", |_, _, l| if l == 2 { via(0, l, 101) } else { Some(0) }),
    h("span_idx_eq_two_second_of_a_table_of_101", SPAN | ONE_I, &[0, 1, 2, 3], &[0], "let t: [U32; 101] = ramp()\nvar s: U32 = 0\nif xs.len() == 2 {\ns = t[xs[1]]\n}\ns\n", |_, _, l| if l == 2 { via(1, l, 101) } else { Some(0) }),
    h("span_idx_eq_two_second_of_a_table_of_102", SPAN | ONE_I, &[0, 1, 2, 3], &[0], "let t: [U32; 102] = ramp()\nvar s: U32 = 0\nif xs.len() == 2 {\ns = t[xs[1]]\n}\ns\n", |_, _, l| if l == 2 { via(1, l, 102) } else { Some(0) }),
    h("span_idx_eq_two_through_a_let_of_a_table_of_101", SPAN | ONE_I, &[0, 1, 2, 3], &[0], "let t: [U32; 101] = ramp()\nvar s: U32 = 0\nif xs.len() == 2 {\nlet c = xs[1]\ns = t[c]\n}\ns\n", |_, _, l| if l == 2 { via(1, l, 101) } else { Some(0) }),
    h("span_idx_eq_two_through_a_let_of_a_table_of_102", SPAN | ONE_I, &[0, 1, 2, 3], &[0], "let t: [U32; 102] = ramp()\nvar s: U32 = 0\nif xs.len() == 2 {\nlet c = xs[1]\ns = t[c]\n}\ns\n", |_, _, l| if l == 2 { via(1, l, 102) } else { Some(0) }),
    h("span_idx_eq_two_through_a_name_of_the_span", SPAN | ONE_I, &[0, 1, 2, 3], &[0], "let t: [U32; 101] = ramp()\nvar s: U32 = 0\nif xs.len() == 2 {\nlet zs = xs\ns = t[zs[1]]\n}\ns\n", |_, _, l| if l == 2 { via(1, l, 101) } else { Some(0) }),
    h("span_idx_eq_two_through_a_name_of_the_span_in_range", SPAN | ONE_I, &[0, 1, 2, 3], &[0], "let t: [U32; 102] = ramp()\nvar s: U32 = 0\nif xs.len() == 2 {\nlet zs = xs\ns = t[zs[1]]\n}\ns\n", |_, _, l| if l == 2 { via(1, l, 102) } else { Some(0) }),
    h("span_idx_eq_two_through_a_name_made_before_the_guard", SPAN | ONE_I, &[0, 1, 2, 3], &[0], "let t: [U32; 101] = ramp()\nlet zs = xs\nvar s: U32 = 0\nif zs.len() == 2 {\ns = t[zs[1]]\n}\ns\n", |_, _, l| if l == 2 { via(1, l, 101) } else { Some(0) }),
    h("span_idx_below_four_first_of_a_table_of_four", SPAN | ONE_I, &[0, 1, 3, 4, 5], &[0], "let t: [U32; 4] = ramp()\nif xs.len() < 4 {\nt[xs[0]]\n} else { 5 }\n", |_, _, l| if l < 4 { via(0, l, 4) } else { Some(5) }),
    h("span_idx_below_four_first_of_a_table_of_101", SPAN | ONE_I, &[0, 1, 3, 4, 5], &[0], "let t: [U32; 101] = ramp()\nif xs.len() < 4 {\nt[xs[0]]\n} else { 5 }\n", |_, _, l| if l < 4 { via(0, l, 101) } else { Some(5) }),
    h("span_idx_below_four_last_of_a_table_of_102", SPAN | ONE_I, &[0, 1, 2, 3, 4], &[0], "let t: [U32; 102] = ramp()\nif xs.len() < 4 {\nt[xs[xs.len() - 1]]\n} else { 5 }\n", |_, _, l| if l == 0 { None } else if l < 4 { via(l - 1, l, 102) } else { Some(5) }),
    h("span_idx_for_under_at_most_three_of_a_table_of_102", SPAN | ONE_I, &[0, 1, 2, 3, 4], &[0], "let t: [U32; 102] = ramp()\nvar s: U32 = 0\nif xs.len() <= 3 {\nfor k in 0 ..< xs.len() {\ns = s + t[xs[k]]\n}\n}\ns\n", |_, _, l| if l <= 3 { (0..l).try_fold(0, |s, k| Some(s + via(k, l, 102)?)) } else { Some(0) }),
    h("span_idx_for_under_at_most_three_of_a_table_of_four", SPAN | ONE_I, &[0, 1, 2, 3, 4], &[0], "let t: [U32; 4] = ramp()\nvar s: U32 = 0\nif xs.len() <= 3 {\nfor k in 0 ..< xs.len() {\ns = s + t[xs[k]]\n}\n}\ns\n", |_, _, l| if l <= 3 { (0..l).try_fold(0, |s, k| Some(s + via(k, l, 4)?)) } else { Some(0) }),
    h("span_idx_place_first_under_eq_two_of_a_table_of_four", SPAN | ONE_I, &[0, 1, 2, 3], &[0], "var u: [U32; 4] = ramp()\nif xs.len() == 2 {\nu[xs[0]] = 1\n}\nu[0] + u[3]\n", |_, _, l| if l == 2 { None } else { Some(203) }),
    h("span_idx_place_first_under_eq_two_of_a_table_of_101", SPAN | ONE_I, &[0, 1, 2, 3], &[0], "var u: [U32; 101] = ramp()\nif xs.len() == 2 {\nu[xs[0]] = 1\n}\nu[100] + u[0]\n", |_, _, l| Some(if l == 2 { 101 } else { 300 })),
    h("span_idx_place_second_under_eq_two_of_a_table_of_101", SPAN | ONE_I, &[0, 1, 2, 3], &[0], "var u: [U32; 101] = ramp()\nif xs.len() == 2 {\nu[xs[1]] = 1\n}\nu[100] + u[0]\n", |_, _, l| if l == 2 { None } else { Some(300) }),
    h("span_idx_u8_elements_of_a_slice_to_a_callee", SPAN | ONE_I, &[0, 1, 2, 3, 4, 5], &[0], "let t: [U32; 4] = ramp()\nlet bs: [U8; 4] = [2, 3, 4, 5]\npick_u8(bs.slice(0, xs.len()), t)\n", |_, _, l| if l > 4 || l == 3 { None } else { Some(if l == 2 { 103 } else { 0 }) }),
    h("span_idx_u16_elements_of_a_slice_to_a_callee", SPAN | ONE_I, &[0, 1, 2, 3, 4, 5], &[0], "let t: [U32; 4] = ramp()\nlet bs: [U16; 4] = [2, 3, 4, 5]\npick_u16(bs.slice(0, xs.len()), t)\n", |_, _, l| if l > 4 || l == 3 { None } else { Some(if l == 2 { 103 } else { 0 }) }),
    // `==` of the index and the length: only `i == len` is past the end; `i + 1 == len` and `i == len - 1` are the last element (`i + 1` at the top and `len - 1` of an empty `Span` panic)
    h("span_eq_index_equals_a_name_of_the_length", SPAN, &[0, 1, 3], &[0], "let n = xs.len()\nif i0 == n {\nxs[i0]\n} else { 5 }\n", |i, _, l| if i == l { None } else { Some(5) }),
    h("span_eq_index_equals_the_length_called", SPAN, &[0, 1, 3], &[0], "if i0 == xs.len() {\nxs[i0]\n} else { 5 }\n", |i, _, l| if i == l { None } else { Some(5) }),
    h("span_eq_the_length_equals_the_index", SPAN, &[0, 1, 3], &[0], "let n = xs.len()\nif n == i0 {\nxs[i0]\n} else { 5 }\n", |i, _, l| if i == l { None } else { Some(5) }),
    h("span_eq_index_plus_one_equals_the_length", SPAN, &[0, 1, 3], &[0], "let n = xs.len()\nif i0 + 1 == n {\nxs[i0]\n} else { 5 }\n", |i, _, l| if i == TOP { None } else if i + 1 == l { at(i, l) } else { Some(5) }),
    h("span_eq_next_index_equals_the_length", SPAN, &[0, 1, 3], &[0], "let n = xs.len()\nif i0 + 1 == n {\nxs[i0 + 1]\n} else { 5 }\n", |i, _, l| if i == TOP || i + 1 == l { None } else { Some(5) }),
    h("span_eq_index_equals_the_length_less_one", SPAN, &[0, 1, 3], &[0], "if i0 == xs.len() - 1 {\nxs[i0]\n} else { 5 }\n", |i, _, l| if l == 0 { None } else if i == l - 1 { at(i, l) } else { Some(5) }),
    h("span_eq_index_is_not_the_length", SPAN, &[0, 1, 3], &[0], "let n = xs.len()\nif i0 != n {\nxs[i0]\n} else { 5 }\n", |i, _, l| if i == l { Some(5) } else { at(i, l) }),
    // `max(len, k)` is not a bound of the `Span` (the length is the smaller one when k is larger)
    h("span_max_for_over_the_larger_of_the_length_and_four", SPAN | ONE_I, &[0, 2, 3, 4, 5, 7], &[0], "let n = max(xs.len(), 4)\nvar s: U32 = 0\nfor k in 0 ..< n {\ns = s + xs[k]\n}\ns\n", |_, _, l| if l < 4 { None } else { Some(run_sum(0, l)) }),
    h("span_max_for_over_the_larger_of_the_length_and_k", SPAN | ONE_I, &[3, 5], &[0, 2, 3, 5, 8], "let n = max(xs.len(), j0)\nvar s: U32 = 0\nfor k in 0 ..< n {\ns = s + xs[k]\n}\ns\n", |_, j, l| if j > l { None } else { Some(run_sum(0, l)) }),
    h("span_max_guard_under_the_larger_of_the_length_and_three", SPAN, &[0, 1, 2, 3, 5], &[0], "if i0 < max(xs.len(), 3) {\nxs[i0]\n} else { 5 }\n", |i, _, l| if i < l.max(3) { at(i, l) } else { Some(5) }),
    h("span_max_guard_under_a_name_of_the_larger_of_the_length_and_k", SPAN, &[2, 5], &[0, 3, 6, TOP], "let n = max(xs.len(), j0)\nif i0 < n {\nxs[i0]\n} else { 5 }\n", |i, j, l| if i < l.max(j) { at(i, l) } else { Some(5) }),
];

fn hand_form(h: &Hand) -> Form {
    let mut calls = Vec::new();
    for &l in h.ls {
        let mut is = match (h.flags & ONE_I != 0, h.flags & SPAN != 0) {
            (true, _) => vec![0],
            (_, true) => vec![0, l.saturating_sub(1), l, l + 1, TOP],
            _ => vec![0, 7, 8, 9, TOP],
        };
        is.dedup();
        for i in is {
            calls.extend(h.js.iter().map(|&j| (l, i, j, (h.model)(i, j, l))));
        }
    }
    let (span, inout) = (h.flags & SPAN != 0, h.flags & INOUT == INOUT);
    Form {
        shape: "hand",
        kill: "hand",
        key: h.name,
        span,
        inout,
        notab: h.flags & NO_TAB != 0,
        extra: if h.flags & TWO == TWO {
            EXTRA_YS
        } else if h.flags & PLANE == PLANE {
            EXTRA_PLANE
        } else {
            0
        },
        body: h.body.to_string(),
        calls,
    }
}

// ---- loops that write many variables

const LOOP_KINDS: [&str; 3] = ["lim_for", "lim_while", "lim_nested"];

/// A function that reads `xs[i]` under `i < 8` in a loop of two turns that writes `n` variables and the key (the key at the place `place` of the writes; `s` and, for the `while`, `c` too): a `for`, a `while`, a `for` in a `for`
/// (the inner one writes). The key moves up by 5 in each write (twice, or four times in the nested form), so a second read of the key is in range or a panic, as the model says for each `i0` (the table has 12 elements).
fn loop_form(kind: usize, n: usize, place: usize) -> Form {
    let mut t = String::from("var i = i0\nvar s: U32 = 0\n");
    (0..n).for_each(|k| t += &format!("var v{k}: U32 = 0\n"));
    t += "if i < 8 {\n";
    t += ["", "var c: U32 = 0\n", ""][kind];
    t += ["for _ in 0 ..< 2 {\n", "while c < 2 {\nc = c + 1\n", "for _ in 0 ..< 2 {\n"][kind];
    t += "s = s + xs[i]\n";
    t += ["", "", "for _ in 0 ..< 2 {\n"][kind];
    for k in 0..=n {
        t += &if k == place {
            "i = i + 5\n".to_string()
        } else if k < place {
            format!("v{k} = v{k} + 1\n")
        } else {
            format!("v{} = v{} + 1\n", k - 1, k - 1)
        };
    }
    t += ["}\n}\ns", "}\n}\ns", "}\n}\n}\ns"][kind];
    (0..n).for_each(|k| t += &format!(" + v{k}"));
    t += " + i\n";
    // the turns: 2 (4 in the nested form, where the key moves 20 and the second read is of `i + 10`)
    let model = move |i: u64| {
        if i >= 8 {
            return Some(i);
        }
        let (reads, moved, each) = if kind == 2 { (at(i + 10, 12)?, 20, 4) } else { (at(i + 5, 12)?, 10, 2) };
        Some(at(i, 12)? + reads + each * n as u64 + i + moved)
    };
    let calls = [0, 1, 3, 7, 8, TOP].iter().map(|&i| (12, i, 0, model(i))).collect();
    Form {
        shape: "loops",
        kill: LOOP_KINDS[kind],
        key: "writes_many",
        span: false,
        inout: false,
        notab: false,
        extra: 0,
        body: t,
        calls,
    }
}

/// The loops: the number of variables written around the limit of the loop scan (16 and 17 targets), the key before all of them or after; all the numbers and places for the heavy run.
fn loop_forms(all: bool) -> Vec<Form> {
    let mut out = Vec::new();
    for kind in 0..3 {
        for n in if all { vec![10, 13, 14, 15, 16, 17, 18, 24] } else { vec![14, 15, 16, 17] } {
            for place in if all { vec![0, n / 2, n] } else { vec![0, n] } {
                out.push(loop_form(kind, n, place));
            }
        }
    }
    out
}

// ---- running

impl Form {
    fn function(&self, name: &str, l: u64) -> String {
        let mut t = if self.span {
            let mode = if self.inout { "inout " } else { "" };
            let params = match self.extra {
                EXTRA_YS => "xs: Span[U32], ys: Span[U32]".to_string(),
                EXTRA_PLANE => format!("{mode}v: [Span[U32]; 2]"),
                _ => format!("{mode}xs: Span[U32]"),
            };
            format!("fn {name}({params}, i0: U32, j0: U32) -> U32 {{\n")
        } else {
            let table = if self.notab { String::new() } else { format!("let xs: [U32; {l}] = ramp()\n") };
            format!("fn {name}(i0: U32, j0: U32) -> U32 {{\n{table}")
        };
        t.push_str(&self.body);
        t.push_str("}\n");
        t
    }

    fn name(&self, n: usize, l: u64) -> String {
        if self.span { format!("g{n}") } else { format!("g{n}_{l}") }
    }

    fn source(&self, n: usize) -> String {
        let mut t = String::new();
        let mut done = Vec::new();
        for &(l, ..) in &self.calls {
            if !done.contains(&l) && (!self.span || done.is_empty()) {
                done.push(l);
                t.push_str(&self.function(&self.name(n, l), l));
            }
        }
        for (c, &(l, i, j, want)) in self.calls.iter().enumerate() {
            let mut table = match (self.span, self.inout) {
                (false, _) => String::new(),
                (true, false) => format!("let xs: [U32; {l}] = ramp()\n"),
                (true, true) => format!("var xs: [U32; {l}] = ramp()\n"),
            };
            if self.extra != 0 {
                let _ = writeln!(table, "{} ys: [U32; {YS_LEN}] = ramp()", if self.inout { "var" } else { "let" });
            }
            let arg = match (self.extra, self.inout) {
                (_, _) if !self.span => String::new(),
                (EXTRA_YS, _) => "xs, ys, ".into(),
                (EXTRA_PLANE, false) => "[xs, ys], ".into(),
                (EXTRA_PLANE, true) => "inout [xs, ys], ".into(),
                (_, false) => "xs, ".into(),
                (_, true) => "inout xs, ".into(),
            };
            let call = format!("{}({arg}{i}, {j})", self.name(n, l));
            let stmt = match want {
                Some(v) => format!("assert {call} == {v}"),
                None => format!("let _ = {call}"),
            };
            let _ = writeln!(t, "test \"t{n}_{c}\" {{\n{table}{stmt}\n}}");
        }
        t
    }
}

fn source(forms: &[Form]) -> String {
    let mut t = HEAD.to_string();
    for (n, f) in forms.iter().enumerate() {
        t.push_str(&f.source(n));
    }
    t
}

fn has_internal_error(out: &Out) -> bool {
    out.code == 101 || out.stderr.contains("internal error")
}

/// The problems of running the forms: each a description with the source of the form that shows it.
fn problems(label: &str, forms: &[Form]) -> Vec<String> {
    let text = source(forms);
    let out = run_texts(&["test", "--json"], &text);
    if has_internal_error(&out) {
        let mut bad = Vec::new();
        for (n, f) in forms.iter().enumerate() {
            let alone = source(std::slice::from_ref(f));
            let one = run_texts(&["test", "--json"], &alone);
            if has_internal_error(&one) {
                bad.push(format!(
                    "{label} form {n} ({} {} {}): an internal error ({})\n{alone}",
                    f.shape,
                    f.kill,
                    f.key,
                    one.stderr.lines().next().unwrap_or("")
                ));
            }
        }
        if bad.is_empty() {
            bad.push(format!("{label}: an internal error in the run, alone no form shows it: {}", out.stderr));
        }
        return bad;
    }
    if out.code == 2 || out.stdout.is_empty() {
        return vec![format!("{label}: the run did not load: {}\n{}\n{text}", out.code, out.stderr)];
    }
    let doc = doc_of(&out);
    let diags = diagnostics(&doc);
    if let Some(first) = diags.first() {
        let line = first["span"]["line"].as_u64().unwrap_or(0) as usize;
        let at: String = text.lines().skip(line.saturating_sub(12)).take(16).collect::<Vec<_>>().join("\n");
        return vec![format!("{label}: a diagnostic {} {} at line {line}:\n{at}", first["code"], first["message"])];
    }
    let records = tests_of(&doc);
    let mut bad = Vec::new();
    for (n, f) in forms.iter().enumerate() {
        for (c, &(l, i, j, want)) in f.calls.iter().enumerate() {
            let name = format!("t{n}_{c}");
            let Some(rec) = records.iter().find(|r| str_of(r, "name") == name) else {
                bad.push(format!("{label}: no record of {name}"));
                continue;
            };
            let (status, kind) = (str_of(rec, "status"), rec["failure"]["kind"].as_str().unwrap_or(""));
            // a panic of the function: a failure that has a call of the test in it (the `assert` of the test itself, a value that is not the model's, has none)
            let panicked = status == "failed"
                && (kind == "panic" || !rec["failure"]["calls"].as_array().is_none_or(Vec::is_empty));
            if (want.is_some() && status != "ok") || (want.is_none() && !panicked) {
                bad.push(format!(
                    "{label} form {n} ({} {} {}) with {l} elements, i0 = {i}, j0 = {j}: the model says {want:?}, the run says {status} {kind} {}\n{}",
                    f.shape,
                    f.kill,
                    f.key,
                    rec["failure"]["message"].as_str().unwrap_or(""),
                    f.source(0)
                ));
            }
        }
    }
    bad
}

fn report(bad: &[String]) -> String {
    format!("{} problem(s):\n{}", bad.len(), bad[..bad.len().min(2)].join("\n----\n"))
}

fn gate_forms() -> Vec<Form> {
    HANDS.iter().map(hand_form).chain(loop_forms(false)).chain(ast_forms(false)).collect()
}

/// The forms of the heavy run: every shape, kill and key, and the hand forms.
fn all_forms() -> Vec<Form> {
    HANDS.iter().map(hand_form).chain(loop_forms(true)).chain(ast_forms(true)).collect()
}

#[test]
fn an_index_after_a_guard_is_in_range_or_a_panic_whatever_is_written_between() {
    let bad = problems("guards", &gate_forms());
    assert!(bad.is_empty(), "{}", report(&bad));
}

/// The families are not empty: each shape, kill and key has forms, and in each family the model says both a value and a panic. The `[known` of the sources (the checks the compiler took away) are printed.
#[test]
fn the_guard_families_are_not_empty() {
    let forms = gate_forms();
    let mut by: BTreeMap<String, (usize, usize, usize)> = BTreeMap::new();
    for f in &forms {
        for fam in [format!("shape {}", f.shape), format!("kill {}", f.kill), format!("key {}", f.key)] {
            let e = by.entry(fam).or_default();
            e.0 += 1;
            e.1 += f.calls.iter().filter(|c| c.3.is_some()).count();
            e.2 += f.calls.iter().filter(|c| c.3.is_none()).count();
        }
    }
    let ast = |names: &[&str], prefix: &str| {
        names.iter().all(|n| by.get(&format!("{prefix} {n}")).is_some_and(|&(f, v, p)| f > 0 && v > 0 && p > 0))
    };
    let keys: Vec<&str> = KEYS.iter().map(|k| k.1).collect();
    assert!(ast(&SHAPES, "shape") && ast(&KILLS, "kill") && ast(&keys, "key"), "an empty family: {by:?}");
    assert_eq!(forms.iter().filter(|f| f.shape == "hand").count(), HANDS.len());
    let tuples: usize = forms.iter().map(|f| f.calls.len()).sum();
    assert!(forms.len() >= 140 && tuples >= 3500, "{} forms, {tuples} tuples: {by:?}", forms.len());
    let known = run_texts(&["dump", "--core"], &source(&forms)).stdout.matches("[known").count();
    println!("index_range_sweep guards: {} forms, {tuples} tuples, {known} `[known`; {by:?}", forms.len());
    assert!(
        known >= GUARD_KNOWN_FLOOR,
        "{known} `[known` in the Core of the sources, below the floor {GUARD_KNOWN_FLOOR}"
    );
}

/// The families of the length of a `Span` (the hand forms named `span_<family>_…`) are not empty: each has forms, the model says a value and a panic in it, and its forms have what the family is about (a text that must be in
/// some form of it); a form of two `Span` and a form of a planar argument are in the set. The number of `[known` of these sources is printed (it is not a floor here: the rules that take a check away by the length of a `Span` come with W8-20 U2).
#[test]
fn the_span_length_families_are_not_empty() {
    let forms: Vec<Form> = HANDS.iter().filter(|h| h.name.starts_with("span_")).map(hand_form).collect();
    let want: [(&str, &str); 11] = [
        ("len", "min(xs.len()"),
        ("elem", "xs[t] = "),
        ("arg", "total("),
        ("write_to", "k < xs.len()"),
        ("two", "ys["),
        ("c12", "+ 1 < xs.len()"),
        ("slice", ".slice(i0, j0)"),
        ("plane", "v[0].len()"),
        ("idx", "t[xs[1]]"),
        ("eq", "i0 + 1 == n"),
        ("max", "max(xs.len(), 4)"),
    ];
    let mut counts = Vec::new();
    for (fam, text) in want {
        let prefix = format!("span_{fam}_");
        let mine: Vec<&Form> = forms.iter().filter(|f| f.key.starts_with(&prefix)).collect();
        let calls = mine.iter().flat_map(|f| &f.calls);
        let (values, panics) =
            (calls.clone().filter(|c| c.3.is_some()).count(), calls.filter(|c| c.3.is_none()).count());
        assert!(
            !mine.is_empty() && values > 0 && panics > 0,
            "family {fam}: {} forms, {values} values, {panics} panics",
            mine.len()
        );
        assert!(mine.iter().any(|f| f.body.contains(text)), "family {fam}: no form has `{text}`");
        counts.push(format!(
            "{fam} {} forms {} tuples ({values} values, {panics} panics)",
            mine.len(),
            values + panics
        ));
    }
    assert!(forms.iter().all(|f| f.span && !f.notab), "a form of the length of a `Span` takes it as an argument");
    assert!(
        forms.iter().any(|f| f.extra == EXTRA_YS) && forms.iter().any(|f| f.extra == EXTRA_PLANE),
        "no form of two `Span` or of a planar argument"
    );
    assert!(forms.iter().any(|f| f.inout) && forms.iter().any(|f| !f.inout), "the `Span` is both a borrow and `inout`");
    let known = run_texts(&["dump", "--core"], &source(&forms)).stdout.matches("[known").count();
    println!("index_range_sweep guards span: {} forms, {known} `[known`; {counts:?}", forms.len());
    assert!(
        known >= SPAN_KNOWN_FLOOR,
        "{known} `[known` in the Core of the forms of a `Span`, below the floor {SPAN_KNOWN_FLOOR}"
    );
}

#[test]
#[ignore = "heavy: the gate item `heavy` runs it"]
fn heavy_an_index_after_a_guard_is_in_range_or_a_panic_for_every_shape_kill_and_key() {
    let forms = all_forms();
    assert!(forms.len() >= 450, "{} forms", forms.len());
    for (n, chunk) in forms.chunks(120).enumerate() {
        let bad = problems(&format!("all {n}"), chunk);
        assert!(bad.is_empty(), "{}", report(&bad));
    }
}

/// The seeds and the number of forms of each family of the gate: the drawn forms of the model (`drawn.rs`).
const DRAWN_SEEDS: [u64; 3] = [0x0820_0007, 0x0820_0008, 0x0820_000a];
const DRAWN_PER_FAMILY: usize = 12;

#[test]
fn an_index_in_a_drawn_chain_of_guards_is_in_range_or_a_panic() {
    for seed in DRAWN_SEEDS {
        let bad = problems(&format!("drawn {seed:#x}"), &drawn::forms(seed, DRAWN_PER_FAMILY));
        assert!(bad.is_empty(), "{}", report(&bad));
    }
}

/// The drawn families are not empty: each has forms, the model says both a value and a panic in it, and the statements the family draws are in its sources (and those it does not draw are not). The `[known` of the sources are printed.
#[test]
fn the_drawn_guard_families_are_not_empty() {
    let forms: Vec<Form> = DRAWN_SEEDS.iter().flat_map(|&s| drawn::forms(s, DRAWN_PER_FAMILY)).collect();
    // what each family draws: the texts that must be in some form of it, and those that are in none
    let want: [(&str, &[&str], &[&str]); 4] = [
        ("chains", &["return", "assert ", "else {", "let l"], &["while ", "for _", "match "]),
        ("loops", &["while ", "for _ in", "break"], &["match "]),
        ("values", &["match ", "(if ", "let q", "return"], &["while ", "for _"]),
        ("mixed", &["while ", "match ", "(if ", "let q", "assert "], &[]),
    ];
    let mut counts = Vec::new();
    for (name, with, without) in want {
        let fam: Vec<&Form> = forms.iter().filter(|f| f.kill == name).collect();
        let (values, panics) = fam.iter().fold((0, 0), |(v, p), f| {
            let k = f.calls.iter().filter(|c| c.3.is_some()).count();
            (v + k, p + f.calls.len() - k)
        });
        assert!(
            fam.len() == DRAWN_SEEDS.len() * DRAWN_PER_FAMILY && values > 0 && panics > 0,
            "family {name}: {} forms, {values} values, {panics} panics",
            fam.len()
        );
        for t in with {
            assert!(fam.iter().any(|f| f.body.contains(t)), "family {name}: no form has `{t}`");
        }
        for t in without {
            assert!(fam.iter().all(|f| !f.body.contains(t)), "family {name}: a form has `{t}`");
        }
        counts.push(format!(
            "{name} {} forms {} tuples ({values} values, {panics} panics)",
            fam.len(),
            values + panics
        ));
    }
    let known = run_texts(&["dump", "--core"], &source(&forms)).stdout.matches("[known").count();
    println!("index_range_sweep guards drawn: {known} `[known`; {counts:?}");
    assert!(known >= 1, "no `[known` in the Core of the drawn sources: the compiler took no check away");
}

#[test]
#[ignore = "heavy: the gate item `heavy` runs it"]
fn heavy_an_index_in_a_drawn_chain_of_guards_is_in_range_or_a_panic_for_many_seeds() {
    for seed in 1..=6u64 {
        for (n, chunk) in drawn::forms(seed * 104729, 40).chunks(80).enumerate() {
            let bad = problems(&format!("drawn seed {seed} part {n}"), chunk);
            assert!(bad.is_empty(), "{}", report(&bad));
        }
    }
}

/// The harness is not blind: a form run with the wrong expectation is a problem.
#[test]
fn a_wrong_guard_expectation_is_a_problem() {
    let mut forms: Vec<Form> = HANDS[..3].iter().map(hand_form).collect();
    assert!(problems("control", &forms).is_empty());
    for f in &mut forms {
        for c in &mut f.calls {
            c.3 = if c.3.is_some() { None } else { Some(1) };
        }
    }
    let n: usize = forms.iter().map(|f| f.calls.len()).sum();
    assert_eq!(problems("control", &forms).len(), n, "every flipped call is a problem");
}

/// The harness is not blind to the forms of the length of a `Span` either: one form of each way the arguments are passed (a borrow, `inout`, two `Span`, a planar argument, an `inout` planar argument), flipped, is a problem in every call.
#[test]
fn a_wrong_span_length_expectation_is_a_problem() {
    let names = [
        "span_len_for_min_of_len_and_k",
        "span_elem_for_write_each_and_read",
        "span_two_guard_on_both_reads_both",
        "span_plane_channel_bound_by_a_let",
        "span_plane_inout_copy_between_channels",
    ];
    let mut forms: Vec<Form> = HANDS.iter().filter(|h| names.contains(&h.name)).map(hand_form).collect();
    assert_eq!(forms.len(), names.len());
    assert!(problems("control", &forms).is_empty());
    for f in &mut forms {
        for c in &mut f.calls {
            c.3 = if c.3.is_some() { None } else { Some(1) };
        }
    }
    let n: usize = forms.iter().map(|f| f.calls.len()).sum();
    assert_eq!(problems("control", &forms).len(), n, "every flipped call is a problem");
}
