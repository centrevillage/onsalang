//! The guards of an index (W8-20 U1-2/t; spec §9.2 "the compiler may take away a check it proves, and does not promise which", §3.4 the integers and their overflow, §3.5 the order of evaluation and "`&&` / `||`:
//! the right-hand side is evaluated only when the left does not decide", "`if` / `match`: only the arm that is taken", §13.4): a read `xs[k]` that comes after a condition on `k` (a guard) is in range or a panic,
//! whatever fact the compiler takes from the guard to take the check away. The spec says what the function does (a value, or a panic); it does not say which check goes, so the expectations are values and panics only.
//!
//! A form is a function of two `U32` (`i0`, `j0`) that reads a table `xs` (the element at `t` is `100 + t`; an array of `l`, or a `Span`) after a guard, from three parts: the *shape* of the guard (`SHAPES`: the condition of
//! a `then` or an `else` arm, after an arm that leaves by `return`, `panic`, `break` or `continue`, after an `assert`, the right operand of `&&` and of `||`, the condition of a `while`, an `if` value, an `if` value that is the index,
//! the arm that goes on after an `else` that returns), the *key* (`Key`: a local variable, a field of a struct, the length of a `Span`, the length of a `slice`, the literal 3 where the slice has 2 to 4) and the *kill* between the
//! guard and the read (`KILLS`: nothing, an assignment, an `inout` call, a whole assignment, a write of another variable, a write in an inner loop that may run no turn, after the read in the loop that reads, in the end of a `for`,
//! in the condition of a `while`, in the right operand of the guard). A kill that writes the key makes the guard say nothing of what is read: the compiler must not take the check away.
//!
//! The model (`E::eval`, `C::eval`, `S::exec`) is written from §3.4 (a `+` that does not fit a `U32` panics) and §3.5 (the order, the arms that are taken) over the tree that the source is printed from. It says for each `(i0, j0, l)` of the
//! grid (`0`, `N - 1`, `N`, `N + 1`, the top of the type) the value the function returns, or a panic. The forms of `HANDS` give their model as a function (the forms of the repairs of the plan). A failure is an internal error (the
//! interpreter compares an index whose check the compiler took away with the length: 101 when it is out of range), a diagnostic, or a test that does not end as the model says. The run is in this process (`run_texts`), no file written.

use std::collections::BTreeMap;
use std::fmt::Write as _;

use crate::slow_written_forms::run_texts;
use crate::test_support::{Out, diagnostics, doc_of, str_of, tests_of};

const TOP: u64 = u32::MAX as u64;
/// The number of `[known` that the Core of the sources of the gate set has (a lower bound): the checks the compiler takes away before the rules of W8-20 U1-2 (those of `ramp`); the implementation of U1-2 sets it to the number it measures
/// (the test prints it: `cargo test -p onsa_cli --test cli index_range_sweep::guards -- --nocapture`).
const GUARD_KNOWN_FLOOR: usize = 12;
const KEY: usize = 0;
const OTH: usize = 1;
const CNT: usize = 2;
const ACC: usize = 3;

// ---- the model

/// How a statement leaves: a panic, a `return`, a `break`, a `continue`.
#[rustfmt::skip]
enum X { Panic, Ret(u64), Brk, Cnt }

/// The state of a run: the variables (the key, the other, `c`, `s`), `j0`, the length and the offset of the table that is read, the turns left to a `while`.
#[rustfmt::skip]
struct M { v: [u64; 4], j0: u64, len: u64, base: u64, fuel: u32 }

fn add(a: u64, b: u64) -> Result<u64, X> {
    if a + b > TOP { Err(X::Panic) } else { Ok(a + b) }
}

/// An expression of `U32`: a literal, a variable, `j0`, a checked `+`, `% n`, `xs[e]` (the element `100 + base + e`), `xs.len()`, an `if` value, a block value.
#[derive(Clone, Debug)]
#[rustfmt::skip]
enum E { Lit(u64), V(usize), J0, Add(Box<E>, Box<E>), Rem(Box<E>, u64), Idx(Box<E>), Len, IfVal(Box<C>, Box<E>, Box<E>), Blk(Vec<S>, Box<E>) }

/// A condition: `a < b`, `a >= b`, `&&`, `||`, `step(inout v)` (adds 1 to `v` and is true), a block that ends with a condition.
#[derive(Clone, Debug)]
#[rustfmt::skip]
enum C { Cmp(&'static str, E, E), And(Box<C>, Box<C>), Or(Box<C>, Box<C>), Step(usize), Blk(Vec<S>, Box<C>) }

/// A statement: `v = e`, `s = s + e`, `if`, `while`, `for _ in 0 ..< e`, `return n`, `break`, `continue`, `panic`, `assert`, `let _ = bump(inout v)`, a whole assignment (`p = P { a: p.a + 2, b: p.b }`, `i = i + 2`).
#[derive(Clone, Debug)]
#[rustfmt::skip]
enum S { Set(usize, E), Add(E), If(C, Vec<S>, Vec<S>), While(C, Vec<S>), For(E, Vec<S>), Ret(u64), Break, Cont, Panic, Assert(C), Bump(usize), Whole(usize) }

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
            E::Rem(a, n) => Ok(a.eval(m)? % n),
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
                    ">=" => x >= y,
                    _ => panic!("operator {op}"),
                }
            }
            C::And(a, b) => a.eval(m)? && b.eval(m)?,
            C::Or(a, b) => a.eval(m)? || b.eval(m)?,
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
            S::Add(e) => {
                let x = e.eval(m)?;
                m.v[ACC] = add(m.v[ACC], x)?;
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
        [self.key, self.oth, "c", "s"][v]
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
            E::Rem(a, m) => format!("({} % {m})", a.p(n)),
            E::Idx(a) => format!("{}[{}]", n.tab, a.p(n)),
            E::Len => format!("{}.len()", n.tab),
            E::IfVal(c, a, b) => format!("(if {} {} else {})", c.p(n), blk(a, n), blk(b, n)),
            E::Blk(..) => blk(self, n),
        }
    }
}

impl C {
    fn p(&self, n: &Nm) -> String {
        match self {
            C::Cmp(op, a, b) => format!("{} {op} {}", a.p(n), b.p(n)),
            C::And(a, b) => format!("({} && {})", a.p(n), b.p(n)),
            C::Or(a, b) => format!("({} || {})", a.p(n), b.p(n)),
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
            S::Add(e) => format!("s = s + {}", e.p(n)),
            S::If(c, a, b) if b.is_empty() => format!("if {} {}", c.p(n), body(a)),
            S::If(c, a, b) => format!("if {} {} else {}", c.p(n), body(a), body(b)),
            S::While(c, b) => format!("while {} {}", c.p(n), body(b)),
            S::For(e @ E::Blk(..), b) => format!("for _ in 0 ..< ({}) {}", e.p(n), body(b)),
            S::For(e, b) => format!("for _ in 0 ..< {} {}", e.p(n), body(b)),
            S::Ret(x) => format!("return {x}"),
            S::Break => "break".into(),
            S::Cont => "continue".into(),
            S::Panic => "panic(\"out\")".into(),
            S::Assert(c) => format!("assert {}", c.p(n)),
            S::Bump(v) => format!("let _ = bump(inout {})", n.var(*v)),
            S::Whole(_) if n.key.starts_with("p.") => format!("p = P {{ a: p.a + 2, b: {} }}", n.oth),
            S::Whole(v) => format!("{} = {} + 2", n.var(*v), n.var(*v)),
        }
    }
}

/// The parts every source has: the table maker, the functions of the kills and of the hand forms, and the struct of the field key.
const HEAD: &str = "\
struct P { a: U32, b: U32 }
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
fn touch(inout xs: Span[U32]) { xs[0] = 7 }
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
struct Form { shape: &'static str, kill: &'static str, key: &'static str, span: bool, inout: bool, notab: bool, body: String, calls: Vec<(u64, u64, u64, Option<u64>)> }

#[rustfmt::skip]
const SHAPES: [&str; 14] = ["then", "else", "return", "panic", "break", "continue", "assert", "and_rhs", "or_rhs", "while", "while_and", "if_value", "if_index", "else_returns"];
#[rustfmt::skip]
const KILLS: [&str; 10] = ["none", "assign", "inout", "whole", "other", "inner_loop", "loop_after_read", "for_end", "while_cond", "guard_rhs"];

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
    Some(match shape {
        0 => vec![S::If(guard(lt), m?, vec![])],
        1 if d < 9 => vec![S::If(ge, pay(1000), m?)],
        2 | 3 if d < 9 => {
            let leave = if shape == 2 { S::Ret(7) } else { S::Panic };
            [vec![S::If(ge, vec![leave], vec![])], m?].concat()
        }
        4 | 5 if d < 9 => {
            let leave = if shape == 4 { S::Break } else { S::Cont };
            vec![S::For(E::Lit(2), [vec![S::If(ge, vec![leave], vec![])], m?].concat())]
        }
        6 if d < 9 => [vec![S::Assert(lt)], m?].concat(),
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
        11 if d < 6 || d == 9 => {
            let arm = E::Blk(pre(d).unwrap_or_default(), Box::new(idx_key()));
            vec![S::Add(E::IfVal(Box::new(guard(lt)), Box::new(arm), Box::new(E::Lit(0))))]
        }
        12 if d < 6 => {
            let arm = E::Blk(pre(d)?, Box::new(E::V(KEY)));
            vec![S::Add(E::Idx(Box::new(E::IfVal(Box::new(lt), Box::new(arm), Box::new(E::Lit(0))))))]
        }
        13 if d < 6 => vec![S::If(lt, pre(d)?, vec![S::Ret(7)]), S::Add(idx_key())],
        _ => return None,
    })
}

fn ast_form(key: Key, label: &'static str, shape: usize, d: usize, dense: bool) -> Option<Form> {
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
                let mut m = M { v: [i, j, 0, 0], j0: j, len, base: a, fuel: 1000 };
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
        body: text,
        calls,
    })
}

/// The forms of the shapes, kills and keys: all of them, or those of the gate (every sixth; the shapes of few forms (the right operands of `&&` and `||`, a `while` with a read in its condition) all; the kills that matter most (an assignment, an `inout` call, a whole assignment) in the `then` of every key).
fn ast_forms(all: bool) -> Vec<Form> {
    let mut out = Vec::new();
    let mut n = 0;
    for shape in 0..SHAPES.len() {
        for d in 0..KILLS.len() {
            for (key, label) in KEYS {
                let Some(f) = ast_form(key, label, shape, d, all) else { continue };
                n += 1;
                if all || n % 6 == 0 || [7, 8, 10].contains(&shape) || (shape == 0 && (1..=3).contains(&d)) {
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

/// A form written by hand: `flags` (`SPAN`: the table is a `Span` argument, `INOUT`: `inout xs`, `ONE_I`: `i0` is 0, `NO_TAB`: the function makes its own table, else the edges of the guard 8 or of the length), the lengths of the table and the values of `j0`,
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
];

fn hand_form(h: &Hand) -> Form {
    let mut calls = Vec::new();
    for &l in h.ls {
        let is = match (h.flags & ONE_I != 0, h.flags & SPAN != 0) {
            (true, _) => vec![0],
            (_, true) => vec![0, l - 1, l, l + 1, TOP],
            _ => vec![0, 7, 8, 9, TOP],
        };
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
        body: h.body.to_string(),
        calls,
    }
}

// ---- running

impl Form {
    fn function(&self, name: &str, l: u64) -> String {
        let mut t = if self.span {
            let mode = if self.inout { "inout " } else { "" };
            format!("fn {name}({mode}xs: Span[U32], i0: U32, j0: U32) -> U32 {{\n")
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
            let table = match (self.span, self.inout) {
                (false, _) => String::new(),
                (true, false) => format!("let xs: [U32; {l}] = ramp()\n"),
                (true, true) => format!("var xs: [U32; {l}] = ramp()\n"),
            };
            let arg = match (self.span, self.inout) {
                (false, _) => String::new(),
                (true, false) => "xs, ".into(),
                (true, true) => "inout xs, ".into(),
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
    HANDS.iter().map(hand_form).chain(ast_forms(false)).collect()
}

/// The forms of the heavy run: every shape, kill and key, and the hand forms.
fn all_forms() -> Vec<Form> {
    HANDS.iter().map(hand_form).chain(ast_forms(true)).collect()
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
