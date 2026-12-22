//! The array indexes that the interpreter runs are in range, or panic, whatever rule the compiler uses to take a range check away (W8-19 U0/t; spec §9.2 "コンパイラは、成り立つことを証明できる検査を取り除いてよい。
//! 意味は変わらない。どの検査を取り除くかは約束しない", §3.4 the integers and their overflow, §3.5 the order of evaluation and "the first panic is the one reported", §13.4).
//!
//! What a rule of the compiler may not do is call an index in range when it is not: the check goes, and the interpreter (which compares an index whose check is gone with the length too) ends with an internal error
//! (exit code 101), where the spec says a panic. So a form is a function that loops over the operands of an index expression, each over a range of values at the edges (`0`, `1`, `2`, `15`, `16`, `127`, `128`, `254`, `255`,
//! and near `2^16`, `2^31`, `2^32 - 1`), and reads a table with that index. The model (`Ex::eval`, `sim`) is written from §3.4 and §3.5: it runs every tuple of the operands in the order of the loops and says whether
//! the function returns (and what) or panics (a division by zero, an overflow, a shift by the width or more, a table index out of range). The true maximum `M` of the index over the tuples is the length of two tables:
//! one of length `M` (the largest tuple is out of range: a panic, never an internal error) and one of length `M + 1` (nothing is out of range: the function returns the value of the model). A form whose index has the
//! length of the table in it (`xs.len()`) is run with the lengths 1, 3, 4, 8 and 9 and the model says for each what happens.
//!
//! The families (`Fam`): `min`/`max`, `*`, `/` and `%` (a divisor that is 0 for some tuple is guarded by `if d != 0`, as the model skips that tuple), the bit operators and the shifts, `+` and `-`, the wrapping and
//! the saturating operators, the narrow types (`U8`, `U16`: `(b +% 1) as U32`, `(!b) as U32`, `U8.trunc_sat(x) as U32`, `(b *| c) as U32`, `(w >> 8) as U32`), the shapes (an `if` value with an arm that
//! returns or panics, a `match` value over the variants of an enum, a block value that writes a variable, `xs.len()`, `ys.len()`, a function that returns a constant, the elements of the tables of constants of
//! different makes) and a mix; and by hand, the bases the normal form names (`naming`: a table of tables or its copy, each level an index
//! of no effect, one that may panic, a call, a call that writes) and the calls at the index of functions that are not a constant (`calls`). A form puts the index in a place (`Pos`): the right-hand side of an assignment, a `let`, the condition of an `if`, the right operand of `&&`, the condition of a `while`, the place
//! written by an assignment (also with a right-hand side that writes a variable, and a field of an element), an arm of a `match`, and the end of a `for`. The forms of a seed are drawn by a generator with a fixed seed and
//! kept when the model says they do not panic by themselves; `fixed()` lists by hand the forms of the narrow types and the edges the C of a build is run on (`tests/host/index_range_narrow_c.onsa`).
//!
//! A failure is: an internal error (the run, then each test alone, names the form), a diagnostic of the check, a test that does not end as the model says (the value, a panic where the model returns, a return where the
//! model panics). The run is in this process (`run_texts`), no file written (`rules/common.md` 3.7). A control says the sweep is not empty: the number of forms and tuples it runs, and the number of `[known` of
//! the Core of its sources (`dump --core`: an index whose check the compiler took away).
//!
//! `KNOWN_FLOOR` is the number of `[known` of the sources of `gate_sources()` that the compiler of W8-19 U0 (before the rules of W8-19 U1) makes; the implementation of a rule of U1 raises it to the number it measures
//! (the sweep prints it when it differs: `cargo test -p onsa_cli --test cli index_range_sweep -- --nocapture`).

use std::collections::BTreeSet;
use std::fmt::Write as _;

use crate::slow_written_forms::run_texts;
use crate::test_support::sweep::Rng;
use crate::test_support::{diagnostics, doc_of, str_of, tests_of};

mod contradictions;
mod guards;

/// The number of `[known` that the Core of the sources of the gate set has (a lower bound): 469 before the rules of W8-19, 995 after W8-19 U1a, 1303 after U1b; each
/// later unit of W8-19 sets it to the number it measures (U4f: one fewer of a body that does not run, eight more of `Pos::PastDead`; W8-20 U1-2: 28 more of the
/// facts of the conditions).
const KNOWN_FLOOR: usize = 1573;
/// The least number of forms and tuples of the gate set (the sweep is not empty).
const FORMS_FLOOR: usize = 1000;
const TUPLES_FLOOR: usize = 20000;

// ---- the model

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Ty {
    U8,
    U16,
    U32,
}

impl Ty {
    fn bits(self) -> u64 {
        match self {
            Ty::U8 => 8,
            Ty::U16 => 16,
            Ty::U32 => 32,
        }
    }

    fn max(self) -> u64 {
        (1u64 << self.bits()) - 1
    }

    fn name(self) -> &'static str {
        match self {
            Ty::U8 => "U8",
            Ty::U16 => "U16",
            Ty::U32 => "U32",
        }
    }
}

/// The operands of a form: `a` and `b` are `U32`, `c` is `U8`, `w` is `U16`.
const VARS: [(&str, Ty); 4] = [("a", Ty::U32), ("b", Ty::U32), ("c", Ty::U8), ("w", Ty::U16)];

/// A table of constants of the head of every source (its values are written by hand from its declaration).
struct Tab {
    name: &'static str,
    ty: Ty,
    vals: &'static [u64],
}

const TABS: [Tab; 7] = [
    Tab { name: "REV", ty: Ty::U32, vals: &[7, 6, 5, 4, 3, 2, 1, 0] },
    Tab { name: "SPARSE", ty: Ty::U32, vals: &[3, 40, 1, 25, 0, 9] },
    Tab { name: "CALC", ty: Ty::U32, vals: &[8, 9, 7] },
    Tab { name: "CHAIN", ty: Ty::U32, vals: &[8, 10, 5, 14] },
    Tab { name: "ALIAS", ty: Ty::U32, vals: &[8, 9, 7] },
    Tab { name: "FILL", ty: Ty::U32, vals: &[3, 3, 3, 3, 3, 3] },
    Tab { name: "BYTES", ty: Ty::U8, vals: &[3, 250, 7, 1] },
];
const GRID: [[u64; 3]; 2] = [[1, 5, 2], [9, 0, 4]];
/// `CUBE`, row by row (its lengths are `[2, 3, 2]`).
const CUBE: [u64; 12] = [1, 0, 2, 3, 0, 0, 3, 1, 0, 2, 1, 1];

/// The head of every source: the enum and the function `kind` of a `match` value, the constants and their tables, the function of a constant, the function that writes its argument and gives it back,
/// and the struct of an element with a field.
const HEAD: &str = "\
use std.math.{min, max}

enum K { A, B, C }
fn kind(n: U32) -> K { if n % 3 == 0 { K.A } else if n % 3 == 1 { K.B } else { K.C } }
const KK: U32 = 7
fn twice(x: U32) -> U32 { x * 2 }
const REV: [U32; 8] = [7, 6, 5, 4, 3, 2, 1, 0]
const SPARSE: [U32; 6] = [3, 40, 1, 25, 0, 9]
const CALC: [U32; 3] = [twice(4), if KK > 4 { 9 } else { 2 }, KK]
const CHAIN: [U32; 4] = [CALC[0], CALC[1] + 1, REV[2], KK * 2]
const ALIAS: [U32; 3] = CALC
const GRID: [[U32; 3]; 2] = [[1, 5, 2], [9, 0, 4]]
const FILL: [U32; 6] = [3; 6]
const BYTES: [U8; 4] = [3, 250, 7, 1]
fn size() -> U32 { 8 }
fn bump(inout k: U32) -> U32 {
  k = k + 1
  k
}
struct W { f: U32 }
const CUBE: [[[U32; 2]; 3]; 2] = [[[1, 0], [2, 3], [0, 0]], [[3, 1], [0, 2], [1, 1]]]
fn id32(x: U32) -> U32 { x }
fn early(x: U32) -> U32 {
  if x > 3 {
    return 99
  }
  1
}
";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Exit {
    /// An arithmetic panic (§3.4), a `panic`, an index of a table of constants out of range.
    Panic,
    /// An index of the table of the form out of range.
    Oob,
    /// The `return` of an arm.
    Return,
}

type R = Result<u64, Exit>;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Len {
    /// `xs.len()`, or `n` after `let n = xs.len()` when the flag is set: the length of the table of the form.
    Own(bool),
    /// `ys.len()`: a table of 8.
    Ys,
    /// `size()`: a function of the head that returns 8.
    Size,
}

#[derive(Clone, Debug)]
struct Cond(&'static str, Ex, Ex);

#[derive(Clone, Debug)]
enum Ex {
    Var(usize),
    Lit(u64),
    /// A `let` of a block: its number and its type.
    Local(usize, Ty),
    Bin(&'static str, Box<Ex>, Box<Ex>),
    Call(&'static str, Box<Ex>, Box<Ex>),
    Not(Box<Ex>),
    AsU32(Box<Ex>),
    /// `T.trunc_sat(((x as F64) * m) - s)`.
    Trunc(Ty, Box<Ex>, f64, f64),
    If(Box<Cond>, Box<Ex>, Box<Ex>),
    /// `match kind(sel) { K.A => e0, K.B => e1, K.C => e2 }` (the last arm is `_` when the flag is set).
    Match(Box<Ex>, Vec<Ex>, bool),
    /// `{ [k = k + 1] let t<n> = e ... res }`.
    Block(bool, Vec<(usize, Ex)>, Box<Ex>),
    Tab(usize, Box<Ex>),
    Tab2(Box<Ex>, Box<Ex>),
    /// An element of `GRID` or of `CUBE` (`cube`), or of its copy `let g = GRID` or `let u = CUBE` (`copy`): one index for each of its lengths.
    Nest {
        cube: bool,
        copy: bool,
        at: Vec<Ex>,
    },
    /// A call of a function of the head of one argument: `id32` (the value), `twice` (the double), `early` (99 above 3, else 1, after a statement).
    Fn1(&'static str, Box<Ex>),
    /// `bump(inout k)`: `k + 1`, written to `k` too.
    Bump,
    Len(Len),
    Ret,
    Boom,
}

struct Env {
    v: [u64; 4],
    own: u64,
    locals: [u64; 32],
    k: u64,
}

fn bin(op: &str, t: Ty, a: u64, b: u64) -> R {
    let mx = t.max();
    let ok = |c: bool, v: u64| if c { Ok(v) } else { Err(Exit::Panic) };
    match op {
        "+" => ok(a + b <= mx, a + b),
        "-" => ok(a >= b, a.wrapping_sub(b)),
        "*" => ok(a * b <= mx, a * b),
        "/" => ok(b != 0, a / b.max(1)),
        "%" => ok(b != 0, a % b.max(1)),
        "&" => Ok(a & b),
        "|" => Ok(a | b),
        "^" => Ok(a ^ b),
        "<<" => ok(b < t.bits(), (a << b.min(63)) & mx),
        ">>" => ok(b < t.bits(), a >> b.min(63)),
        "+%" => Ok((a + b) & mx),
        "-%" => Ok((a + mx + 1 - b) & mx),
        "*%" => Ok((a * b) & mx),
        "+|" => Ok((a + b).min(mx)),
        "-|" => Ok(a.saturating_sub(b)),
        "*|" => Ok((a * b).min(mx)),
        _ => panic!("operator {op}"),
    }
}

impl Cond {
    fn eval(&self, e: &mut Env) -> Result<bool, Exit> {
        let (a, b) = (self.1.eval(e)?, self.2.eval(e)?);
        Ok(match self.0 {
            "<" => a < b,
            "<=" => a <= b,
            ">" => a > b,
            ">=" => a >= b,
            "==" => a == b,
            _ => a != b,
        })
    }
}

impl Ex {
    /// The type, `None` for a literal (its type is the one of the other operand).
    fn ty(&self) -> Option<Ty> {
        match self {
            Ex::Var(i) => Some(VARS[*i].1),
            Ex::Lit(_) | Ex::Ret | Ex::Boom => None,
            Ex::Local(_, t) | Ex::Trunc(t, ..) => Some(*t),
            Ex::Bin(op, l, r) => {
                if *op == "<<" || *op == ">>" {
                    l.ty()
                } else {
                    l.ty().or_else(|| r.ty())
                }
            }
            Ex::Call(_, l, r) => l.ty().or_else(|| r.ty()),
            Ex::Not(x) => x.ty(),
            Ex::AsU32(_) | Ex::Tab2(..) | Ex::Nest { .. } | Ex::Fn1(..) | Ex::Bump | Ex::Len(_) => Some(Ty::U32),
            Ex::If(_, a, b) => a.ty().or_else(|| b.ty()),
            Ex::Match(_, arms, _) => arms.iter().find_map(Ex::ty),
            Ex::Block(_, _, r) => r.ty(),
            Ex::Tab(t, _) => Some(TABS[*t].ty),
        }
    }

    fn eval(&self, e: &mut Env) -> R {
        match self {
            Ex::Var(i) => Ok(e.v[*i]),
            Ex::Lit(n) => Ok(*n),
            Ex::Local(id, _) => Ok(e.locals[*id]),
            Ex::Bin(op, l, r) => {
                let t = self.ty().unwrap_or(Ty::U32);
                let a = l.eval(e)?;
                let b = r.eval(e)?;
                bin(op, t, a, b)
            }
            Ex::Call(f, l, r) => {
                let a = l.eval(e)?;
                let b = r.eval(e)?;
                Ok(if *f == "min" { a.min(b) } else { a.max(b) })
            }
            Ex::Not(x) => Ok(!x.eval(e)? & self.ty().unwrap_or(Ty::U32).max()),
            Ex::AsU32(x) => x.eval(e),
            Ex::Trunc(t, x, m, s) => {
                let f = (x.eval(e)? as f64) * m - s;
                let f = f.trunc();
                Ok(if f <= 0.0 {
                    0
                } else if f >= t.max() as f64 {
                    t.max()
                } else {
                    f as u64
                })
            }
            Ex::If(c, a, b) => {
                if c.eval(e)? {
                    a.eval(e)
                } else {
                    b.eval(e)
                }
            }
            Ex::Match(sel, arms, _) => {
                let n = sel.eval(e)?;
                arms[(n % 3) as usize].eval(e)
            }
            Ex::Block(effect, lets, res) => {
                if *effect {
                    e.k += 1;
                }
                for (id, x) in lets {
                    let v = x.eval(e)?;
                    e.locals[*id] = v;
                }
                res.eval(e)
            }
            Ex::Tab(t, i) => {
                let i = i.eval(e)?;
                TABS[*t].vals.get(i as usize).copied().ok_or(Exit::Panic)
            }
            Ex::Tab2(i, j) => {
                let i = i.eval(e)?;
                let row = GRID.get(i as usize).ok_or(Exit::Panic)?;
                let j = j.eval(e)?;
                row.get(j as usize).copied().ok_or(Exit::Panic)
            }
            Ex::Nest { cube, at, .. } => {
                let (lens, vals): (&[u64], &[u64]) =
                    if *cube { (&[2, 3, 2], &CUBE) } else { (&[2, 3], GRID.as_flattened()) };
                let mut flat = 0;
                for (x, n) in at.iter().zip(lens) {
                    let i = x.eval(e)?;
                    flat = flat * n + if i < *n { i } else { return Err(Exit::Panic) };
                }
                Ok(vals[flat as usize])
            }
            Ex::Fn1(f, x) => {
                let x = x.eval(e)?;
                match *f {
                    "id32" => Ok(x),
                    "twice" => bin("*", Ty::U32, x, 2),
                    _ => Ok(if x > 3 { 99 } else { 1 }),
                }
            }
            Ex::Bump => {
                e.k += 1;
                Ok(e.k)
            }
            Ex::Len(Len::Own(_)) => Ok(e.own),
            Ex::Len(_) => Ok(8),
            Ex::Ret => Err(Exit::Return),
            Ex::Boom => Err(Exit::Panic),
        }
    }

    fn kids(&self) -> Vec<&Ex> {
        match self {
            Ex::Bin(_, l, r) | Ex::Call(_, l, r) | Ex::Tab2(l, r) => vec![&**l, &**r],
            Ex::Not(x) | Ex::AsU32(x) | Ex::Trunc(_, x, ..) | Ex::Tab(_, x) | Ex::Fn1(_, x) => vec![&**x],
            Ex::Nest { at, .. } => at.iter().collect(),
            Ex::If(c, a, b) => vec![&c.1, &c.2, &**a, &**b],
            Ex::Match(s, arms, _) => std::iter::once(&**s).chain(arms.iter()).collect(),
            Ex::Block(_, lets, r) => lets.iter().map(|(_, x)| x).chain(std::iter::once(&**r)).collect(),
            _ => Vec::new(),
        }
    }

    fn any(&self, p: &dyn Fn(&Ex) -> bool) -> bool {
        p(self) || self.kids().into_iter().any(|k| k.any(p))
    }

    fn vars(&self, out: &mut BTreeSet<usize>) {
        if let Ex::Var(i) = self {
            out.insert(*i);
        }
        for k in self.kids() {
            k.vars(out);
        }
    }

    /// The source. `top`: the expression is a whole index, an arm, a bound (a block-like expression is written bare), else it is an operand (parenthesized).
    fn p(&self, top: bool, own: &str) -> String {
        let k = |x: &Ex| x.p(false, own);
        let par = |s: String| if top { s } else { format!("({s})") };
        match self {
            Ex::Var(i) => VARS[*i].0.to_string(),
            Ex::Lit(n) => n.to_string(),
            Ex::Local(id, _) => format!("t{id}"),
            Ex::Bin(op, l, r) => format!("({} {op} {})", k(l), k(r)),
            Ex::Call(f, l, r) => format!("{f}({}, {})", k(l), k(r)),
            Ex::Not(x) => format!("(!{})", k(x)),
            Ex::AsU32(x) => format!("({} as U32)", k(x)),
            Ex::Trunc(t, x, m, s) => format!("{}.trunc_sat((({} as F64) * {m:?}) - {s:?})", t.name(), k(x)),
            Ex::If(c, a, b) => {
                let cond = format!("{} {} {}", k(&c.1), c.0, k(&c.2));
                par(format!("if {cond} {{ {} }} else {{ {} }}", a.p(true, own), b.p(true, own)))
            }
            Ex::Match(sel, arms, default) => {
                let last = if *default { "_".to_string() } else { "K.C".to_string() };
                let s = format!(
                    "match kind({}) {{ K.A => {}, K.B => {}, {last} => {} }}",
                    sel.p(true, own),
                    arms[0].p(true, own),
                    arms[1].p(true, own),
                    arms[2].p(true, own)
                );
                par(s)
            }
            Ex::Block(effect, lets, res) => {
                let mut s = String::from("{\n");
                if *effect {
                    s.push_str("k = k + 1\n");
                }
                for (id, x) in lets {
                    let _ = writeln!(s, "let t{id} = {}", x.p(true, own));
                }
                let _ = write!(s, "{}\n}}", res.p(true, own));
                par(s)
            }
            Ex::Tab(t, i) => format!("{}[{}]", TABS[*t].name, i.p(true, own)),
            Ex::Tab2(i, j) => format!("GRID[{}][{}]", i.p(true, own), j.p(true, own)),
            Ex::Nest { cube, copy, at } => {
                let name = match (cube, copy) {
                    (false, false) => "GRID",
                    (true, false) => "CUBE",
                    (false, true) => "g",
                    (true, true) => "u",
                };
                at.iter().fold(name.to_string(), |s, x| format!("{s}[{}]", x.p(true, own)))
            }
            Ex::Fn1(f, x) => format!("{f}({})", x.p(true, own)),
            Ex::Bump => "bump(inout k)".to_string(),
            Ex::Len(Len::Own(true)) => "n".to_string(),
            Ex::Len(Len::Own(false)) => format!("{own}.len()"),
            Ex::Len(Len::Ys) => "ys.len()".to_string(),
            Ex::Len(Len::Size) => "size()".to_string(),
            Ex::Ret => "return (s + k)".to_string(),
            Ex::Boom => "panic(\"boom\")".to_string(),
        }
    }
}

/// The place of the index in the body of the innermost loop.
#[derive(Clone, Debug)]
enum Pos {
    /// `s = s + xs[I]`
    Read,
    /// `let t = xs[I]`, then `s = s + t`
    LetRead,
    /// `if xs[I] > 0 { s = s + 1 }`
    IfCond,
    /// `if a < lim && xs[I] > 0 { s = s + 1 }`
    AndRhs(u64),
    /// `while q < 2 && xs[I] > 0 { q = q + 1; s = s + 1 }`: the index is read twice.
    WhileCond,
    /// `xs[I] = 2`
    Dest,
    /// `xs[I] = bump(inout k)`: the place is evaluated first, then the right-hand side (§3.5).
    DestBump,
    /// `ws[I].f = 2`
    FieldDest,
    /// `match kind(a) { K.A => { s = s + xs[I] }, K.B => {}, K.C => { s = s + xs[I] } }`
    MatchArm,
    /// `for j in 0 ..< I { s = s + xs[j] }`
    ForEnd,
    /// `for j in 0 ..= I { s = s + xs[j] }`
    ForEndIncl,
    /// `for _ in 5 ..< k % 3 { s = s + 1 }`, a loop that runs no turn, then `s = s + xs[I]`: past it, the compiler takes away the
    /// checks it takes away before it (W8-19 U4/b M-1, a body that does not run ends with it).
    PastDead,
}

/// One operand of a form and the values it takes: `lo ..= hi` (written `lo ..< hi + 1` when `incl` is false).
#[derive(Clone, Debug)]
struct Dom {
    var: usize,
    lo: u64,
    hi: u64,
    incl: bool,
}

#[derive(Clone, Debug)]
struct Form {
    doms: Vec<Dom>,
    /// A divisor that is 0 for some tuple: the tuple is skipped (`if g != 0 { ... }`).
    guard: Option<Ex>,
    idx: Ex,
    pos: Pos,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Out {
    Pass(u64),
    /// An arithmetic panic (or a `panic`).
    Arith,
    /// An index out of range of the table of the form.
    Range,
}

struct Sim {
    size: u64,
    s: u64,
    max_read: Option<u64>,
}

impl Sim {
    fn read(&mut self, v: u64) -> Result<(), Exit> {
        self.max_read = Some(self.max_read.map_or(v, |m| m.max(v)));
        if v >= self.size { Err(Exit::Oob) } else { Ok(()) }
    }
}

impl Form {
    fn uses_len(&self, p: fn(&Len) -> bool) -> bool {
        let q = |x: &Ex| matches!(x, Ex::Len(l) if p(l));
        self.idx.any(&q) || self.guard.as_ref().is_some_and(|g| g.any(&q))
    }

    fn own(&self) -> bool {
        self.uses_len(|l| matches!(l, Len::Own(_)))
    }

    fn tuple(&self, e: &mut Env, sm: &mut Sim) -> Result<(), Exit> {
        if let Some(g) = &self.guard {
            if g.eval(e)? == 0 {
                return Ok(());
            }
        }
        let once = |e: &mut Env, sm: &mut Sim| -> Result<(), Exit> {
            let v = self.idx.eval(e)?;
            sm.read(v)?;
            sm.s += 1;
            Ok(())
        };
        match &self.pos {
            Pos::Read | Pos::LetRead | Pos::IfCond | Pos::Dest | Pos::FieldDest | Pos::PastDead => once(e, sm),
            Pos::AndRhs(lim) => {
                if e.v[0] < *lim {
                    once(e, sm)?;
                }
                Ok(())
            }
            Pos::WhileCond => {
                once(e, sm)?;
                once(e, sm)
            }
            Pos::DestBump => {
                once(e, sm)?;
                e.k += 1;
                Ok(())
            }
            Pos::MatchArm => {
                if e.v[0] % 3 != 1 {
                    once(e, sm)?;
                }
                Ok(())
            }
            Pos::ForEnd | Pos::ForEndIncl => {
                // the turns j = 0 ..< count read the indexes 0 to count - 1 (counted, not run: an end can be 2^32)
                let n = self.idx.eval(e)?;
                let count = if matches!(self.pos, Pos::ForEnd) { n } else { n + 1 };
                if count > 0 {
                    sm.read((count - 1).min(sm.size))?;
                    sm.s += count;
                }
                Ok(())
            }
        }
    }

    /// The model: what the function of a table of `size` elements does, and the largest index it reads.
    fn sim(&self, size: u64) -> (Out, Option<u64>) {
        let mut env = Env { v: [0; 4], own: size, locals: [0; 32], k: 0 };
        let mut sm = Sim { size, s: 0, max_read: None };
        let mut cur: Vec<u64> = self.doms.iter().map(|d| d.lo).collect();
        'all: loop {
            for (d, v) in self.doms.iter().zip(&cur) {
                env.v[d.var] = *v;
            }
            match self.tuple(&mut env, &mut sm) {
                Ok(()) => {}
                Err(Exit::Return) => return (Out::Pass(sm.s + env.k), sm.max_read),
                Err(Exit::Panic) => return (Out::Arith, sm.max_read),
                Err(Exit::Oob) => return (Out::Range, sm.max_read),
            }
            for i in (0..cur.len()).rev() {
                if cur[i] < self.doms[i].hi {
                    cur[i] += 1;
                    continue 'all;
                }
                cur[i] = self.doms[i].lo;
            }
            break;
        }
        (Out::Pass(sm.s + env.k), sm.max_read)
    }

    fn tuples(&self) -> usize {
        self.doms.iter().map(|d| (d.hi - d.lo + 1) as usize).product()
    }

    /// The lengths of the table the form is run with, with what the model says for each; `None` when the form panics by itself (an arithmetic panic for a length), or reads nothing.
    fn runs(&self, cap: u64) -> Option<Vec<(u64, Out)>> {
        let sizes: Vec<u64> = if self.own() {
            vec![1, 3, 4, 8, 9]
        } else {
            let (out, max) = self.sim(u64::MAX);
            let m = max?;
            if !matches!(out, Out::Pass(_)) || m < 1 || m > cap {
                return None;
            }
            vec![m, m + 1]
        };
        let runs: Vec<(u64, Out)> = sizes.iter().map(|&s| (s, self.sim(s).0)).collect();
        if runs.iter().any(|(_, o)| *o == Out::Arith) {
            return None;
        }
        Some(runs)
    }

    /// The function `name` of a table of `size` elements.
    fn source(&self, name: &str, size: u64) -> String {
        let field = matches!(self.pos, Pos::FieldDest);
        let dest = matches!(self.pos, Pos::Dest | Pos::DestBump);
        let own = if field { "ws" } else { "xs" };
        let mut t = format!("fn {name}() -> U32 {{\n");
        if field {
            let _ = writeln!(t, "var ws: [W; {size}] = [W {{ f: 1 }}; {size}]");
        } else if dest {
            let _ = writeln!(t, "var xs: [U32; {size}] = [1; {size}]");
        } else {
            let _ = writeln!(t, "let xs: [U32; {size}] = [1; {size}]");
        }
        if self.uses_len(|l| matches!(l, Len::Ys)) {
            t.push_str("let ys: [U32; 8] = [1; 8]\n");
        }
        if self.uses_len(|l| matches!(l, Len::Own(true))) {
            let _ = writeln!(t, "let n = {own}.len()");
        }
        for (cube, line) in [(false, "let g = GRID"), (true, "let u = CUBE")] {
            if self.idx.any(&|x| matches!(x, Ex::Nest { cube: c, copy: true, .. } if *c == cube)) {
                let _ = writeln!(t, "{line}");
            }
        }
        t.push_str("var k: U32 = 0\nvar s: U32 = 0\n");
        for d in &self.doms {
            let (v, ty) = VARS[d.var];
            let _ = writeln!(t, "let {v}0: {} = {}", ty.name(), d.lo);
            if d.incl {
                let _ = writeln!(t, "for {v} in {v}0 ..= {} {{", d.hi);
            } else {
                let _ = writeln!(t, "for {v} in {v}0 ..< {} {{", d.hi + 1);
            }
        }
        if let Some(g) = &self.guard {
            let _ = writeln!(t, "if {} != 0 {{", g.p(false, own));
        }
        // a `{` that starts a bound of a `for` starts the body: a block bound is in parentheses
        let bound = matches!(self.pos, Pos::ForEnd | Pos::ForEndIncl) && matches!(self.idx, Ex::Block(..));
        let i = self.idx.p(!bound, own);
        match &self.pos {
            Pos::Read => {
                let _ = writeln!(t, "s = s + xs[{i}]");
            }
            Pos::LetRead => {
                let _ = writeln!(t, "let t = xs[{i}]\ns = s + t");
            }
            Pos::IfCond => {
                let _ = writeln!(t, "if xs[{i}] > 0 {{ s = s + 1 }}");
            }
            Pos::AndRhs(lim) => {
                let _ = writeln!(t, "if a < {lim} && xs[{i}] > 0 {{ s = s + 1 }}");
            }
            Pos::WhileCond => {
                let _ = writeln!(t, "var q: U32 = 0\nwhile q < 2 && xs[{i}] > 0 {{\nq = q + 1\ns = s + 1\n}}");
            }
            Pos::Dest => {
                let _ = writeln!(t, "xs[{i}] = 2\ns = s + 1");
            }
            Pos::DestBump => {
                let _ = writeln!(t, "xs[{i}] = bump(inout k)\ns = s + 1");
            }
            Pos::FieldDest => {
                let _ = writeln!(t, "ws[{i}].f = 2\ns = s + 1");
            }
            Pos::MatchArm => {
                let _ = writeln!(
                    t,
                    "match kind(a) {{\nK.A => {{ s = s + xs[{i}] }},\nK.B => {{}},\nK.C => {{ s = s + xs[{i}] }},\n}}"
                );
            }
            Pos::ForEnd => {
                let _ = writeln!(t, "for j in 0 ..< {i} {{\ns = s + xs[j]\n}}");
            }
            Pos::ForEndIncl => {
                let _ = writeln!(t, "for j in 0 ..= {i} {{\ns = s + xs[j]\n}}");
            }
            Pos::PastDead => {
                let _ = writeln!(t, "for _ in 5 ..< k % 3 {{\ns = s + 1\n}}\ns = s + xs[{i}]");
            }
        }
        if self.guard.is_some() {
            t.push_str("}\n");
        }
        for _ in &self.doms {
            t.push_str("}\n");
        }
        if field || dest {
            let _ = writeln!(t, "s = s + ({own}.len() - {size})");
        }
        t.push_str("s + k\n}\n");
        t
    }
}

// ---- the generator

/// The kinds of forms: what operators the generator draws from, and whether it draws the shapes and the narrow types.
#[derive(Clone, Copy, Debug)]
struct Fam {
    name: &'static str,
    ops: &'static [&'static str],
    narrow: bool,
    shapes: bool,
    /// The root of the index is a division with a divisor that may be 0.
    guarded: bool,
}

const FAMS: [Fam; 10] = [
    Fam { name: "minmax", ops: &["min", "max", "min", "max", "+", "&"], narrow: false, shapes: false, guarded: false },
    Fam { name: "mul", ops: &["*", "*", "/", "%", "+", "&", ">>"], narrow: false, shapes: false, guarded: false },
    Fam { name: "div", ops: &["/", "%", "+", "&", "min"], narrow: false, shapes: false, guarded: true },
    Fam {
        name: "bits",
        ops: &["&", "|", "^", "<<", ">>", "&", ">>", "min"],
        narrow: false,
        shapes: false,
        guarded: false,
    },
    Fam { name: "addsub", ops: &["+", "-", "+", "%", "&", "min", ">>"], narrow: false, shapes: false, guarded: false },
    Fam {
        name: "wrap",
        ops: &["+%", "-%", "*%", "+|", "-|", "*|", "&", "%", "min", ">>"],
        narrow: false,
        shapes: false,
        guarded: false,
    },
    Fam { name: "narrow", ops: &["+", "&", "%", "min", ">>", "+%", "*|"], narrow: true, shapes: false, guarded: false },
    Fam { name: "shapes", ops: &["+", "&", "%", "min", "max", ">>", "*"], narrow: false, shapes: true, guarded: false },
    Fam { name: "shapes_narrow", ops: &["+", "&", "%", "min", ">>", "+%"], narrow: true, shapes: true, guarded: false },
    Fam {
        name: "mixed",
        ops: &["+", "-", "*", "/", "%", "&", "|", "^", "<<", ">>", "+%", "-%", "*%", "+|", "-|", "*|", "min", "max"],
        narrow: true,
        shapes: true,
        guarded: false,
    },
];

const LITS: [u64; 24] =
    [1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 16, 17, 31, 32, 63, 64, 100, 127, 128, 255, 256, 1000, 4096, 65536];
const DIVS: [u64; 11] = [1, 2, 3, 4, 5, 7, 8, 10, 16, 100, 256];
const SHIFTS: [u64; 11] = [1, 2, 3, 4, 7, 8, 15, 16, 24, 28, 31];
const U8_LITS: [u64; 8] = [1, 2, 3, 15, 16, 127, 128, 255];
const U16_LITS: [u64; 7] = [1, 255, 256, 4095, 32767, 65535, 3];
const CMPS: [&str; 6] = ["<", "<=", ">", ">=", "==", "!="];

struct Gen<'a> {
    rng: &'a mut Rng,
    fam: Fam,
    next_id: usize,
    locals: Vec<(usize, Ty)>,
}

fn v(i: usize) -> Ex {
    Ex::Var(i)
}

fn l(n: u64) -> Ex {
    Ex::Lit(n)
}

fn b(op: &'static str, x: Ex, y: Ex) -> Ex {
    Ex::Bin(op, Box::new(x), Box::new(y))
}

fn call(f: &'static str, x: Ex, y: Ex) -> Ex {
    Ex::Call(f, Box::new(x), Box::new(y))
}

fn u(x: Ex) -> Ex {
    Ex::AsU32(Box::new(x))
}

impl Gen<'_> {
    fn pick(&mut self, xs: &[u64]) -> u64 {
        *self.rng.pick(xs)
    }

    fn leaf32(&mut self) -> Ex {
        match self.rng.below(12) {
            0..=4 => v(0),
            5..=7 => v(1),
            8 if self.fam.narrow => u(v(2)),
            9 if self.fam.narrow => u(v(3)),
            10 | 11 if self.fam.narrow => {
                let ty = if self.rng.chance(50) { Ty::U8 } else { Ty::U16 };
                u(self.narrow(ty, 1))
            }
            _ => match self.locals.iter().find(|(_, t)| *t == Ty::U32) {
                Some((id, t)) => Ex::Local(*id, *t),
                None => v(0),
            },
        }
    }

    /// An expression of type `ty` (`U8` or `U16`) with an operand of that type.
    fn narrow(&mut self, ty: Ty, depth: u32) -> Ex {
        let leaf = if ty == Ty::U8 { v(2) } else { v(3) };
        if depth == 0 {
            return leaf;
        }
        let lits: &[u64] = if ty == Ty::U8 { &U8_LITS } else { &U16_LITS };
        let rhs = |g: &mut Gen<'_>| if g.rng.chance(60) { l(g.pick(lits)) } else { g.narrow(ty, depth - 1) };
        match self.rng.below(9) {
            0 => Ex::Not(Box::new(self.narrow(ty, depth - 1))),
            1 => {
                let x = self.u32e(1);
                let (m, s) =
                    (*self.rng.pick(&[0.5, 1.5, 2.0, 0.25]), *self.rng.pick(&[0.0, 3.0, 100.0, 1000.0, 20000.0]));
                Ex::Trunc(ty, Box::new(x), m, s)
            }
            2 => {
                let sh = if ty == Ty::U8 { [1, 2, 3, 4, 7] } else { [1, 4, 8, 12, 15] };
                let op = if self.rng.chance(50) { "<<" } else { ">>" };
                b(op, self.narrow(ty, depth - 1), l(*self.rng.pick(&sh)))
            }
            n => {
                let op = ["+", "-", "*", "&", "|", "^", "+%", "-%", "*%", "+|", "-|", "*|"]
                    [(n * 3 + self.rng.below(5)) % 12];
                let x = self.narrow(ty, depth - 1);
                let y = rhs(self);
                if self.rng.chance(15) { b(op, y, x) } else { b(op, x, y) }
            }
        }
    }

    /// An expression of type `U32` with an operand (a variable, a table, a length).
    fn u32e(&mut self, depth: u32) -> Ex {
        if depth == 0 {
            return self.leaf32();
        }
        if self.fam.shapes && self.rng.chance(40) {
            return self.shape(depth);
        }
        let op = *self.rng.pick(self.fam.ops);
        let x = self.u32e(depth - 1);
        let rhs = |g: &mut Gen<'_>, pool: &[u64]| if g.rng.chance(55) { l(g.pick(pool)) } else { g.u32e(depth - 1) };
        match op {
            "min" | "max" => {
                let y = rhs(self, &LITS);
                call(op, x, y)
            }
            "<<" | ">>" => b(op, x, l(self.pick(&SHIFTS))),
            "/" | "%" => {
                let y = if self.rng.chance(75) { l(self.pick(&DIVS)) } else { self.u32e(depth - 1) };
                b(op, x, y)
            }
            _ => {
                let y = rhs(self, &LITS);
                if self.rng.chance(15) { b(op, y, x) } else { b(op, x, y) }
            }
        }
    }

    /// `x % len`, `min(x, len - 1)`, `x & (len - 1)` or a raw `x`: an index of a table of `len` elements, mostly in range.
    fn idx_of(&mut self, depth: u32, len: u64) -> Ex {
        let x = self.u32e(depth.saturating_sub(1));
        match self.rng.below(6) {
            0 | 1 => b("%", x, l(len)),
            2 => call("min", x, l(len - 1)),
            3 if len.is_power_of_two() => b("&", x, l(len - 1)),
            3 | 4 => b("%", x, l(len)),
            _ => x,
        }
    }

    fn shape(&mut self, depth: u32) -> Ex {
        match self.rng.below(8) {
            0 | 1 => {
                let cmp = CMPS[self.rng.below(CMPS.len())];
                let c = Cond(cmp, self.u32e(0), self.u32e(0));
                let (x, y) = (self.u32e(depth - 1), self.u32e(depth - 1));
                match self.rng.below(8) {
                    0 => Ex::If(Box::new(c), Box::new(x), Box::new(Ex::Ret)),
                    1 => Ex::If(Box::new(c), Box::new(Ex::Boom), Box::new(y)),
                    _ => Ex::If(Box::new(c), Box::new(x), Box::new(y)),
                }
            }
            2 => {
                let sel = self.u32e(0);
                let arms = vec![self.u32e(depth - 1), self.u32e(depth - 1), self.u32e(depth - 1)];
                Ex::Match(Box::new(sel), arms, self.rng.chance(40))
            }
            3 if self.next_id < 28 => {
                let id = self.next_id;
                self.next_id += 1;
                let first = self.u32e(depth - 1);
                self.locals.push((id, Ty::U32));
                let res = self.u32e(depth - 1);
                self.locals.pop();
                // the `let` is read (an unread name is E0309)
                let res = if res.any(&|x| matches!(x, Ex::Local(i, _) if *i == id)) {
                    res
                } else {
                    b("+", Ex::Local(id, Ty::U32), res)
                };
                Ex::Block(self.rng.chance(50), vec![(id, first)], Box::new(res))
            }
            4 => {
                let t = self.rng.below(TABS.len() + 1);
                if t == TABS.len() {
                    let (i, j) = (self.idx_of(depth, 2), self.idx_of(depth, 3));
                    Ex::Tab2(Box::new(i), Box::new(j))
                } else {
                    let i = self.idx_of(depth, TABS[t].vals.len() as u64);
                    let tab = Ex::Tab(t, Box::new(i));
                    if TABS[t].ty == Ty::U8 { u(tab) } else { tab }
                }
            }
            5 | 6 => {
                let x = self.u32e(depth - 1);
                let len = *self.rng.pick(&[Len::Own(false), Len::Own(true), Len::Ys, Len::Size]);
                match self.rng.below(3) {
                    0 => b("%", x, Ex::Len(len)),
                    1 => call("min", x, b("-", Ex::Len(len), l(1))),
                    _ => b("+", b("%", x, Ex::Len(len)), l(self.rng.below(3) as u64)),
                }
            }
            _ => self.u32e(depth - 1),
        }
    }
}

/// The range of values of an operand: its `lo` is an edge, its width at most 6.
fn draw_dom(rng: &mut Rng, var: usize) -> Dom {
    let (lo, cap): (u64, u64) = match VARS[var].1 {
        Ty::U32 => {
            let lo = if rng.chance(70) {
                *rng.pick(&[0, 0, 1, 2, 15, 16, 127, 128, 254, 255])
            } else {
                *rng.pick(&[65533, 2147483645, 4294967290, 4294967293, 1, 0])
            };
            (lo, u32::MAX as u64)
        }
        Ty::U8 => (*rng.pick(&[0, 1, 2, 15, 16, 127, 128, 250, 252, 254, 255]), 255),
        Ty::U16 => (*rng.pick(&[0, 1, 255, 256, 32767, 32768, 65530, 65533, 65535]), 65535),
    };
    let hi = (lo + rng.range(0, 5) as u64).min(cap);
    Dom { var, lo, hi, incl: hi == cap || rng.chance(50) }
}

/// The ranges of the operands the index uses (and `a` when the place reads it), narrowed so that the form runs at most 80 tuples.
fn doms_for(rng: &mut Rng, used: &BTreeSet<usize>) -> Vec<Dom> {
    let mut doms: Vec<Dom> = used.iter().map(|&i| draw_dom(rng, i)).collect();
    while doms.iter().map(|d| d.hi - d.lo + 1).product::<u64>() > 80 {
        let i = (0..doms.len()).max_by_key(|&i| doms[i].hi - doms[i].lo).unwrap();
        doms[i].hi -= 1;
        doms[i].incl = doms[i].incl || doms[i].hi == u32::MAX as u64;
    }
    doms
}

#[derive(Clone, Debug)]
struct Case {
    form: Form,
    runs: Vec<(u64, Out)>,
}

/// `want` forms of the family from the seed (fewer if the generator does not find that many in the attempts).
fn draw_family(seed: u64, fam: Fam, want: usize) -> Vec<Case> {
    let mut rng = Rng::new(seed);
    let mut out = Vec::new();
    for _ in 0..want * 60 {
        if out.len() == want {
            break;
        }
        let mut g = Gen { rng: &mut rng, fam, next_id: 0, locals: Vec::new() };
        let depth = 1 + g.rng.below(3) as u32;
        let idx = if fam.guarded { g.guarded_root(depth) } else { g.u32e(depth) };
        let pos = match g.rng.below(14) {
            0..=3 => Pos::Read,
            4 => Pos::LetRead,
            5 => Pos::IfCond,
            6 => Pos::AndRhs(0),
            7 => Pos::WhileCond,
            8 => Pos::Dest,
            9 => Pos::DestBump,
            10 => Pos::FieldDest,
            11 => Pos::MatchArm,
            12 => Pos::ForEnd,
            _ => Pos::ForEndIncl,
        };
        let mut used = BTreeSet::new();
        idx.vars(&mut used);
        if matches!(pos, Pos::AndRhs(_) | Pos::MatchArm) {
            used.insert(0);
        }
        // a divisor that can be 0 is guarded
        let guard = idx_guard(&idx);
        if let Some(gd) = &guard {
            gd.vars(&mut used);
        }
        if used.is_empty() {
            continue;
        }
        let doms = doms_for(g.rng, &used);
        let pos = match pos {
            Pos::AndRhs(_) => {
                let d = doms.iter().find(|d| d.var == 0).unwrap();
                Pos::AndRhs(d.lo + (d.hi - d.lo) / 2 + 1)
            }
            p => p,
        };
        let cap = if matches!(pos, Pos::ForEnd | Pos::ForEndIncl) { 24 } else { 300 };
        let form = Form { doms, guard, idx, pos };
        if let Some(runs) = form.runs(cap) {
            out.push(Case { form, runs });
        }
    }
    out
}

/// `(x / d)`, `(x % d)` (possibly plus a literal or under `min`) with a divisor from the operands.
impl Gen<'_> {
    fn guarded_root(&mut self, depth: u32) -> Ex {
        let x = self.u32e(depth);
        let d = match self.rng.below(6) {
            0 => v(1),
            1 => b("&", v(1), l(*self.rng.pick(&[1, 3, 7]))),
            2 => b("-", v(1), l(*self.rng.pick(&[1, 2]))),
            3 => u(v(2)),
            4 => b("%", v(1), l(*self.rng.pick(&[3, 4, 5]))),
            _ => b("+%", v(1), l(*self.rng.pick(&[1, 255]))),
        };
        let op = if self.rng.chance(50) { "/" } else { "%" };
        let q = b(op, x, d);
        match self.rng.below(4) {
            0 => b("+", q, l(1)),
            1 => call("min", q, l(*self.rng.pick(&[7, 15, 200]))),
            _ => q,
        }
    }
}

/// The divisor of the root division of `idx`, when there is one: the guard of a form is `d != 0`.
fn idx_guard(idx: &Ex) -> Option<Ex> {
    match idx {
        Ex::Bin(op, _, d) if (*op == "/" || *op == "%") && !matches!(**d, Ex::Lit(_)) => Some((**d).clone()),
        Ex::Bin("+", q, _) | Ex::Call("min", q, _) => idx_guard(q),
        _ => None,
    }
}

// ---- the forms written by hand: the edges of the narrow types, and one of each operator

fn dom(var: usize, lo: u64, hi: u64) -> Dom {
    Dom { var, lo, hi, incl: true }
}

fn form(doms: Vec<Dom>, idx: Ex) -> Form {
    let (mut used, looped): (BTreeSet<usize>, BTreeSet<usize>) =
        (BTreeSet::new(), doms.iter().map(|d| d.var).collect());
    idx.vars(&mut used);
    assert_eq!(used, looped, "a form written by hand loops over the operands it uses: {idx:?}");
    Form { doms, guard: None, idx, pos: Pos::Read }
}

fn fixed() -> Vec<Case> {
    let big = 4294967290;
    let mut forms: Vec<Form> = vec![
        // min and max, nested
        form(vec![dom(0, 0, 20)], call("min", v(0), l(7))),
        form(vec![dom(0, 0, 6), dom(1, 10, 16)], call("max", call("min", v(0), l(9)), call("min", v(1), l(12)))),
        form(vec![dom(0, 0, 9), dom(1, 250, 255)], call("min", call("max", v(0), l(3)), call("min", v(1), l(8)))),
        form(vec![dom(0, big, 4294967295)], call("min", v(0), l(15))),
        // the product, the quotient, the remainder
        form(vec![dom(0, 0, 3), dom(1, 0, 5)], b("*", v(0), v(1))),
        form(vec![dom(0, 250, 255), dom(1, 1, 3)], b("/", b("*", v(0), l(2)), b("+", v(1), l(7)))),
        form(vec![dom(0, big, 4294967295)], b("/", v(0), l(16777216))),
        form(vec![dom(0, 0, 10), dom(1, 1, 3)], b("/", v(0), v(1))),
        form(vec![dom(0, 0, 30), dom(1, 1, 6)], b("%", v(0), v(1))),
        form(vec![dom(0, big, 4294967295)], b("%", v(0), l(8))),
        form(vec![dom(0, 2147483645, 2147483650)], b("%", v(0), l(1000))),
        // the bit operators and the shifts
        form(vec![dom(0, big, 4294967295)], b("&", v(0), l(15))),
        form(vec![dom(0, 0, 7), dom(1, 0, 7)], b("^", v(0), v(1))),
        form(vec![dom(0, 0, 7), dom(1, 8, 12)], b("|", v(0), v(1))),
        form(vec![dom(0, 4294967293, 4294967295)], b(">>", v(0), l(28))),
        form(vec![dom(0, 0, 9)], b("<<", v(0), l(3))),
        form(vec![dom(0, 65534, 65537)], b(">>", v(0), l(16))),
        // the sum and the difference
        form(vec![dom(0, 5, 9), dom(1, 0, 5)], b("-", v(0), v(1))),
        form(vec![dom(0, 127, 128), dom(1, 254, 255)], b("+", v(0), v(1))),
        // the operators that wrap and saturate, on U32 and on the narrow types
        form(vec![dom(0, big, 4294967295)], b("+%", v(0), l(8))),
        form(vec![dom(0, 0, 3)], b("&", b("-%", v(0), l(1)), l(7))),
        form(vec![dom(0, 4294967293, 4294967295)], call("min", b("+|", v(0), l(9)), l(20))),
        form(vec![dom(0, 0, 3)], b("-|", v(0), l(2))),
        form(vec![dom(0, 65535, 65537)], b("%", b("*%", v(0), l(65537)), l(100))),
        // U8 and U16: the edges where the operation wraps, as the C of the build is run on them
        form(vec![dom(2, 250, 255)], u(b("+%", v(2), l(1)))),
        form(vec![dom(2, 0, 3)], u(Ex::Not(Box::new(v(2))))),
        form(vec![dom(2, 0, 3)], u(b("-%", v(2), l(1)))),
        form(vec![dom(0, 510, 520)], u(Ex::Trunc(Ty::U8, Box::new(v(0)), 0.5, 3.0))),
        form(vec![dom(0, 100, 109)], u(Ex::Trunc(Ty::U8, Box::new(v(0)), 2.0, 100.0))),
        form(vec![dom(2, 80, 90)], u(b("*|", v(2), l(3)))),
        form(vec![dom(2, 250, 255)], u(b("+|", v(2), l(9)))),
        form(vec![dom(3, 65530, 65535)], u(b(">>", v(3), l(8)))),
        form(vec![dom(3, 65534, 65535)], u(b(">>", b("+%", v(3), l(1)), l(8)))),
        form(vec![dom(2, 253, 255), dom(3, 65530, 65535)], b("%", b("+", u(b("&", v(3), l(255))), u(v(2))), l(300))),
        form(vec![dom(2, 125, 130)], u(b("<<", v(2), l(1)))),
        form(vec![dom(3, 65535, 65535), dom(2, 254, 255)], b("+", u(b("%", v(3), l(256))), u(v(2)))),
    ];
    // the shapes: an `if` value (an arm that returns, an arm that panics, nested), a `match` value, a block value that writes a variable, the length of a table, a function that returns a constant, the tables
    let ifv = Ex::If(Box::new(Cond("<", v(0), v(1))), Box::new(v(0)), Box::new(b("&", v(1), l(3))));
    forms.push(form(vec![dom(0, 0, 9), dom(1, 4, 8)], ifv));
    forms.push(form(
        vec![dom(0, 0, 9)],
        Ex::If(Box::new(Cond(">=", v(0), l(100))), Box::new(Ex::Boom), Box::new(b("%", v(0), l(6)))),
    ));
    // the arm that returns is not taken, then taken at the last tuple (the function returns there)
    forms.push(form(
        vec![dom(0, 0, 9)],
        Ex::If(Box::new(Cond("<", v(0), l(100))), Box::new(b("%", v(0), l(6))), Box::new(Ex::Ret)),
    ));
    forms.push(form(
        vec![dom(0, 0, 9)],
        Ex::If(Box::new(Cond("<", v(0), l(9))), Box::new(b("%", v(0), l(6))), Box::new(Ex::Ret)),
    ));
    forms.push(form(
        vec![dom(0, 0, 8)],
        Ex::Match(Box::new(v(0)), vec![b("&", v(0), l(3)), call("min", v(0), l(5)), b("%", v(0), l(2))], false),
    ));
    forms.push(form(
        vec![dom(0, 0, 8)],
        Ex::Match(Box::new(v(0)), vec![b("&", v(0), l(3)), call("min", v(0), l(5)), b("%", v(0), l(2))], true),
    ));
    forms.push(form(
        vec![dom(0, 0, 9)],
        Ex::Block(false, vec![(0, b("&", v(0), l(3)))], Box::new(Ex::Local(0, Ty::U32))),
    ));
    forms.push(form(vec![dom(0, 0, 5)], Ex::Block(true, Vec::new(), Box::new(b("+", b("%", v(0), l(3)), l(2))))));
    forms.push(form(vec![dom(0, 0, 40)], b("%", v(0), Ex::Len(Len::Own(false)))));
    forms.push(form(vec![dom(0, 0, 40)], b("%", v(0), Ex::Len(Len::Own(true)))));
    forms.push(form(vec![dom(0, 0, 40)], call("min", v(0), b("-", Ex::Len(Len::Own(false)), l(1)))));
    forms.push(form(vec![dom(0, 0, 12)], call("min", v(0), Ex::Len(Len::Own(false)))));
    forms.push(form(vec![dom(0, 0, 40)], b("%", v(0), Ex::Len(Len::Ys))));
    forms.push(form(vec![dom(0, 0, 40)], b("%", v(0), Ex::Len(Len::Size))));
    forms.push(form(vec![dom(0, 0, 40)], call("min", v(0), b("-", Ex::Len(Len::Ys), l(1)))));
    forms.push(form(vec![dom(0, 0, 40)], b("%", b("+", v(0), Ex::Len(Len::Size)), l(9))));
    // the tables of constants
    let tab = |t: usize, i: Ex| Ex::Tab(t, Box::new(i));
    forms.push(form(vec![dom(0, 0, 7)], tab(0, v(0))));
    forms.push(form(vec![dom(0, 0, 11)], tab(1, b("%", v(0), l(6)))));
    forms.push(form(vec![dom(0, 0, 5)], tab(2, call("min", v(0), l(2)))));
    forms.push(form(vec![dom(0, 0, 5)], tab(3, b("&", v(0), l(3)))));
    forms.push(form(vec![dom(0, 0, 5)], tab(4, b("%", v(0), l(3)))));
    forms.push(form(vec![dom(0, 0, 9)], tab(5, b("%", v(0), l(6)))));
    forms.push(form(vec![dom(0, 0, 5)], u(tab(6, b("&", v(0), l(3))))));
    forms.push(form(vec![dom(0, 0, 7)], tab(0, tab(0, v(0)))));
    forms.push(form(vec![dom(0, 0, 7)], tab(1, call("min", tab(0, v(0)), l(5)))));
    forms.push(form(
        vec![dom(0, 0, 5), dom(1, 0, 5)],
        Ex::Tab2(Box::new(b("%", v(0), l(2))), Box::new(b("%", v(1), l(3)))),
    ));
    forms.push(form(vec![dom(0, 0, 5)], b("+", tab(3, b("%", v(0), l(4))), tab(2, b("%", v(0), l(3))))));
    let bad: Vec<&Form> = forms.iter().filter(|f| f.runs(1000).is_none()).collect();
    assert!(bad.is_empty(), "forms written by hand must run: {bad:?}");
    forms.into_iter().map(fixed_case).collect()
}

fn fixed_case(form: Form) -> Case {
    let runs = form.runs(1000).expect("a form written by hand runs");
    Case { form, runs }
}

/// The positions the forms written by hand are put in too (each form of `fixed()` once in each place that reads it).
fn fixed_in_places() -> Vec<Case> {
    let mut out = Vec::new();
    let places = [Pos::LetRead, Pos::IfCond, Pos::WhileCond, Pos::Dest, Pos::DestBump, Pos::FieldDest, Pos::ForEnd];
    for (i, c) in fixed().into_iter().enumerate() {
        let used: BTreeSet<usize> = c.form.doms.iter().map(|d| d.var).collect();
        for (j, pos) in places.iter().chain([&Pos::PastDead]).cloned().enumerate() {
            // a form is put in the places that are (form number + place number) divisible by 7: each place gets a seventh of the forms (`PastDead`, the eighth, those of `LetRead`)
            if (i + j) % 7 != 0 || c.form.guard.is_some() {
                continue;
            }
            let cap = if matches!(pos, Pos::ForEnd) { 24 } else { 300 };
            let form = Form { pos, ..c.form.clone() };
            if let Some(runs) = form.runs(cap) {
                out.push(Case { form, runs });
            }
        }
        if used.contains(&0) && i % 4 == 0 {
            let lim = c.form.doms.iter().find(|d| d.var == 0).map(|d| d.lo + (d.hi - d.lo) / 2 + 1).unwrap();
            for pos in [Pos::AndRhs(lim), Pos::MatchArm] {
                let form = Form { pos, ..c.form.clone() };
                if let Some(runs) = form.runs(300) {
                    out.push(Case { form, runs });
                }
            }
        }
    }
    out
}

/// An index of a level of length `n` of a table of tables ([`naming`]) of the kind `kind`: of no effect, an arithmetic that may panic, a call, a
/// call that writes a variable.
fn level(kind: usize, n: u64) -> Ex {
    let x = match kind {
        0 => v(0),
        1 => b("*", v(0), l(3)),
        2 => Ex::Fn1("id32", Box::new(v(1))),
        _ => Ex::Bump,
    };
    b("%", x, l(n))
}

/// The forms of the bases the normal form names (W8-19 U4: a row of a table of tables named by a `let` or by a read alias has the facts of the
/// table, before and after the normalization): of the root `GRID` or `CUBE` or of a copy of it, each level an index of one of the kinds of
/// [`level`], the kind of level `d` the digit `d` of `k` in base 4. `pick(cube, copy, k)` chooses the forms (all 160 of them, or a part).
fn naming(pick: &mut dyn FnMut(bool, bool, usize) -> bool) -> Vec<Case> {
    let mut out = Vec::new();
    for (cube, copy) in [(false, false), (false, true), (true, false), (true, true)] {
        let lens: &[u64] = if cube { &[2, 3, 2] } else { &[2, 3] };
        for k in (0..4usize.pow(lens.len() as u32)).filter(|&k| pick(cube, copy, k)) {
            let at = (0..).zip(lens).map(|(d, &n)| level(k / 4usize.pow(d) % 4, n)).collect();
            let idx = Ex::Nest { cube, copy, at };
            let mut used = BTreeSet::new();
            idx.vars(&mut used);
            let form = Form { doms: used.iter().map(|&i| dom(i, 0, 5)).collect(), guard: None, idx, pos: Pos::Read };
            out.extend(form.runs(300).map(|runs| Case { form, runs }));
        }
    }
    out
}

/// The forms of [`naming`] where the normal form names a row the stage read through (advisor of W8-19 H-1, 1.5): of a copy of `GRID`, a first
/// index that may panic or calls and a second of an effect; of `CUBE` or its copy, three levels of calls and effects.
const NAMING_HAND: [(bool, bool, usize); 8] = [
    (false, true, 13),
    (false, true, 14),
    (false, true, 9),
    (false, true, 10),
    (true, false, 42),
    (true, false, 9),
    (true, false, 27),
    (true, true, 30),
];

/// The forms of [`naming`] of the gate: those of [`NAMING_HAND`] and about a fifth of the others, drawn from `seed`.
fn naming_gate(seed: u64) -> Vec<Case> {
    let mut rng = Rng::new(seed);
    naming(&mut |cube, copy, k| NAMING_HAND.contains(&(cube, copy, k)) || rng.chance(20))
}

/// The forms of a call of a function that is not a constant at the index: `twice` (an operation), `early` (a statement before its value), `id32`.
fn calls() -> Vec<Case> {
    let f = |name, x| Ex::Fn1(name, Box::new(x));
    let row = |i, j| Ex::Nest { cube: false, copy: true, at: vec![i, j] };
    let forms = vec![
        form(vec![dom(0, 0, 5)], f("twice", v(0))),
        form(vec![dom(0, 0, 9)], b("%", f("twice", v(0)), l(7))),
        form(vec![dom(0, 0, 3)], f("early", v(0))),
        form(vec![dom(0, 0, 9)], f("early", v(0))),
        form(vec![dom(0, 2, 6)], call("min", f("early", v(0)), l(50))),
        form(vec![dom(0, 0, 9)], b("%", f("early", v(0)), l(7))),
        form(vec![dom(0, 0, 5), dom(1, 0, 5)], b("+", f("twice", v(0)), f("early", v(1)))),
        form(vec![dom(0, 0, 9)], Ex::Tab(0, Box::new(b("%", f("twice", v(0)), l(8))))),
        form(vec![dom(0, 0, 5), dom(1, 0, 5)], row(b("%", f("early", v(0)), l(2)), b("%", f("twice", v(1)), l(3)))),
        form(vec![dom(0, 0, 3)], f("id32", v(0))),
    ];
    forms.into_iter().map(fixed_case).collect()
}

// ---- running a set of forms

/// The sources of the cases of a family: for each case and length a function and a test of its name.
fn family_source(cases: &[Case]) -> String {
    let mut text = HEAD.to_string();
    for (i, c) in cases.iter().enumerate() {
        for (size, out) in &c.runs {
            let name = format!("f{i}_{size}");
            text.push_str(&c.form.source(&name, *size));
            match out {
                Out::Pass(n) => {
                    let _ = writeln!(text, "test \"{name}\" {{ assert {name}() == {n} }}");
                }
                _ => {
                    let _ = writeln!(text, "test \"{name}\" {{ let _ = {name}() }}");
                }
            }
        }
    }
    text
}

fn has_internal_error(out: &crate::test_support::Out) -> bool {
    out.code == 101 || out.stderr.contains("internal error")
}

/// The problems of running the cases: each a description with the source of the form that shows it.
fn problems(label: &str, cases: &[Case]) -> Vec<String> {
    let text = family_source(cases);
    let out = run_texts(&["test", "--json"], &text);
    let mut bad = Vec::new();
    if has_internal_error(&out) {
        // find the forms that end with an internal error, one run each
        for (i, c) in cases.iter().enumerate() {
            let alone = family_source(std::slice::from_ref(c));
            let one = run_texts(&["test", "--json"], &alone);
            if has_internal_error(&one) {
                bad.push(format!(
                    "{label} form {i}: an internal error ({}): {:?}\n{alone}\nforms: {:?}",
                    one.stderr.lines().next().unwrap_or(""),
                    c.form,
                    c.runs
                ));
            }
        }
        if bad.is_empty() {
            bad.push(format!(
                "{label}: an internal error in the family run ({}), alone no form shows it\n{text}",
                out.stderr
            ));
        }
        return bad;
    }
    if out.code == 2 || out.stdout.is_empty() {
        return vec![format!("{label}: the run did not load: {}\n{}\n{text}", out.code, out.stderr)];
    }
    let doc = doc_of(&out);
    let diags = diagnostics(&doc);
    if !diags.is_empty() {
        let first = &diags[0];
        let line = first["span"]["line"].as_u64().unwrap_or(0) as usize;
        let at: String = text.lines().skip(line.saturating_sub(4)).take(8).collect::<Vec<_>>().join("\n");
        return vec![format!("{label}: a diagnostic {} {} at line {line}:\n{at}", first["code"], first["message"])];
    }
    let records = tests_of(&doc);
    for (i, c) in cases.iter().enumerate() {
        for (size, expected) in &c.runs {
            let name = format!("f{i}_{size}");
            let Some(rec) = records.iter().find(|r| str_of(r, "name") == name) else {
                bad.push(format!("{label}: no record of {name}"));
                continue;
            };
            let status = str_of(rec, "status");
            let kind = rec["failure"]["kind"].as_str().unwrap_or("");
            let ok = match expected {
                Out::Pass(_) => status == "ok",
                _ => status == "failed" && kind == "panic",
            };
            if !ok {
                let alone = family_source(&[Case { runs: vec![(*size, expected.clone())], ..c.clone() }]);
                bad.push(format!(
                    "{label} form {i} with {size} elements: the model says {expected:?}, the run says {status} {kind} {}\nform: {:?}\n{alone}",
                    rec["failure"]["message"].as_str().unwrap_or(""),
                    c.form
                ));
            }
        }
    }
    bad.extend(claims(label, cases, &text));
    bad
}

/// The Core of the source: a function the model says reads out of range has no index of its table whose check the compiler took away (`xs[known ...]`): the compiler claims an index is in range for
/// every run of the function, and the model has a run that is not. (The tables of constants inside the index are `REV[known ...]`, in range or a panic of their own, and are not looked at.)
fn claims(label: &str, cases: &[Case], text: &str) -> Vec<String> {
    let mut bad = Vec::new();
    let core = run_texts(&["dump", "--core"], text);
    if core.code != 0 {
        return vec![format!("{label}: dump --core ends with {}: {}", core.code, core.stderr)];
    }
    for (i, c) in cases.iter().enumerate() {
        for (size, expected) in &c.runs {
            if *expected != Out::Range {
                continue;
            }
            let name = format!("f{i}_{size}");
            let head = format!("fn m.{name}(");
            let start = core.stdout.find(&head).unwrap_or_else(|| panic!("no function {name} in the Core"));
            let rest = &core.stdout[start + 1..];
            let end = ["\nfn ", "\nrt fn ", "\nconst "].iter().filter_map(|m| rest.find(m)).min().unwrap_or(rest.len());
            let body = &rest[..end];
            if body.contains("xs[known") || body.contains("ws[known") {
                bad.push(format!(
                    "{label} form {i} with {size} elements: the model has a run out of range, and the Core says the index is known to be in range:\n{body}\nform: {:?}",
                    c.form
                ));
            }
        }
    }
    bad
}

fn report(bad: &[String]) -> String {
    format!("{} problem(s):\n{}", bad.len(), bad[..bad.len().min(2)].join("\n----\n"))
}

fn known_of(text: &str) -> usize {
    let out = run_texts(&["dump", "--core"], text);
    assert_eq!(out.code, 0, "dump --core: {}\n{}", out.stderr, &text[..text.len().min(3000)]);
    out.stdout.matches("[known").count()
}

/// The sets: a family from the seed, the forms by hand, and the forms by hand in the places.
fn sets(seed: u64, per_family: usize) -> Vec<(String, Vec<Case>)> {
    let mut v: Vec<(String, Vec<Case>)> = FAMS
        .iter()
        .enumerate()
        .map(|(i, f)| (f.name.to_string(), draw_family(seed.wrapping_add(i as u64 * 7919), *f, per_family)))
        .collect();
    v.push(("fixed".into(), fixed()));
    v.push(("fixed_places".into(), fixed_in_places()));
    v.push(("naming".into(), naming_gate(seed)));
    v.push(("calls".into(), calls()));
    v
}

/// The sources of the gate set, by name (for the count of `[known` and for `ONSA_INDEX_SWEEP_SAMPLES`).
fn gate_sources() -> Vec<(String, String)> {
    sets(0x0819_0001, GATE_PER_FAMILY).into_iter().map(|(n, c)| (n, family_source(&c))).collect()
}

const GATE_PER_FAMILY: usize = 100;

fn run_sets(sets: &[(String, Vec<Case>)]) -> Vec<String> {
    let mut bad = Vec::new();
    for (name, cases) in sets {
        bad.extend(problems(name, cases));
    }
    bad
}

#[test]
fn an_index_is_in_range_or_a_panic_whatever_the_operands_and_the_shape() {
    let sets = sets(0x0819_0001, GATE_PER_FAMILY);
    let bad = run_sets(&sets);
    assert!(bad.is_empty(), "{}", report(&bad));
}

/// The sweep is not empty: forms, tuples, families, and the indexes whose check the compiler took away (`[known`) in the Core of its sources.
#[test]
fn the_sweep_runs_forms_and_the_compiler_takes_checks_away_in_them() {
    let sets = sets(0x0819_0001, GATE_PER_FAMILY);
    let forms: usize = sets.iter().map(|(_, c)| c.len()).sum();
    let runs: usize = sets.iter().flat_map(|(_, c)| c).map(|c| c.runs.len()).sum();
    let tuples: usize = sets.iter().flat_map(|(_, c)| c).map(|c| c.form.tuples() * c.runs.len()).sum();
    let counts: Vec<String> = sets.iter().map(|(n, c)| format!("{n} {}", c.len())).collect();
    for (name, cases) in &sets[..FAMS.len()] {
        assert!(cases.len() >= GATE_PER_FAMILY / 2, "family {name} has {} forms: {counts:?}", cases.len());
    }
    let naming = sets.iter().find(|(n, _)| n == "naming").map_or(0, |(_, c)| c.len());
    assert!((30..=48).contains(&naming), "{naming} forms of the names: {counts:?}");
    let panics =
        sets.iter().flat_map(|(_, c)| c).flat_map(|c| &c.runs).filter(|(_, o)| !matches!(o, Out::Pass(_))).count();
    assert!(forms >= FORMS_FLOOR && tuples >= TUPLES_FLOOR, "{forms} forms, {runs} runs, {tuples} tuples");
    assert!(panics >= forms / 2 - 5, "{panics} runs of a table too short, {forms} forms");
    let known: usize = sets.iter().map(|(_, c)| known_of(&family_source(c))).sum();
    println!(
        "index_range_sweep: {forms} forms, {runs} runs, {tuples} tuples, {panics} panics, {known} `[known`; {counts:?}"
    );
    assert!(known >= KNOWN_FLOOR, "{known} `[known` in the Core of the sources, below the floor {KNOWN_FLOOR}");
}

/// With `ONSA_INDEX_SWEEP_SAMPLES=<directory>` set: the sources of the gate set, one file for each family, written to the directory (to run `onsa dump --core` on them). Nothing is written otherwise.
#[test]
fn the_sources_of_the_gate_set_are_written_when_asked() {
    if let Ok(dir) = std::env::var("ONSA_INDEX_SWEEP_SAMPLES") {
        for (name, text) in gate_sources() {
            std::fs::write(format!("{dir}/{name}.onsa"), text).expect("write a sample");
        }
    }
}

#[test]
#[ignore = "heavy: the gate item `heavy` runs it"]
fn heavy_an_index_is_in_range_or_a_panic_for_many_drawn_forms() {
    for seed in 1..=4u64 {
        let sets = sets(seed * 104729, 400);
        let bad = run_sets(&sets);
        assert!(bad.is_empty(), "seed {seed}: {}", report(&bad));
    }
    let all = naming(&mut |_, _, _| true);
    assert_eq!(all.len(), 160, "every form of the names runs");
    let bad = run_sets(&[("naming_all".into(), all)]);
    assert!(bad.is_empty(), "{}", report(&bad));
}

/// The harness is not blind: a form run with the wrong expectation is a problem (a value that is not the model's, a panic where the model returns, a return where the model panics).
#[test]
fn a_wrong_expectation_is_a_problem() {
    let cases = draw_family(7, FAMS[0], 6);
    assert!(problems("control", &cases).is_empty());
    let flip = |o: &Out| if matches!(o, Out::Pass(_)) { Out::Range } else { Out::Pass(1) };
    let wrong: Vec<Case> =
        cases.iter().map(|c| Case { runs: c.runs.iter().map(|(s, o)| (*s, flip(o))).collect(), ..c.clone() }).collect();
    // A run the compiler knows to be in range is also a wrong claim of the Core (`claims`); count the runs alone.
    let bad: Vec<String> =
        problems("control", &wrong).into_iter().filter(|p| !p.contains("the Core says the index is known")).collect();
    assert_eq!(bad.len(), cases.iter().map(|c| c.runs.len()).sum::<usize>(), "every flipped run is a problem");
}

/// The check of the claims of the Core is not blind: with the runs that the model says return taken for runs that read out of range, the functions whose index the compiler knows to be in range are claims that are wrong.
#[test]
fn a_known_index_in_a_run_that_reads_out_of_range_is_a_wrong_claim() {
    let cases = draw_family(11, FAMS[1], 40);
    let text = family_source(&cases);
    assert!(claims("control", &cases, &text).is_empty());
    let wrong: Vec<Case> = cases
        .iter()
        .map(|c| Case { runs: c.runs.iter().map(|(s, _)| (*s, Out::Range)).collect(), ..c.clone() })
        .collect();
    let bad = claims("control", &wrong, &text);
    assert!(bad.len() >= 3, "{} wrong claims in {} runs", bad.len(), wrong.iter().map(|c| c.runs.len()).sum::<usize>());
}
