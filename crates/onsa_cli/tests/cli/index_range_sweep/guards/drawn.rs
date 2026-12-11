//! The drawn forms of the guards (W8-20 U1-2/t2; spec §9.2, §3.4, §3.5, §13.4, as `guards.rs`): a function of two `U32` (`i0`, `j0`) drawn from a generator with a fixed seed, in the model of `guards.rs` (`E`, `C`, `S`: the model is
//! the tree that the source is printed from, so there is nothing to keep in step). It reads a table `xs` (the element at `t` is `100 + t`; an array of 7, 8 or 9, or a `Span`) with the index `i`, `j`, `p.a`, `p.b` or `c` under chains
//! of guards: comparisons of a key with the bound (8, 7, 9, 4, 1 around the length, or `xs.len()` of a `Span`), `+`, `+%` and `+|` of a key and a literal, `&&`, `||`, `!`, `pos(..)`, `g(..)`, `step(inout ..)`; the guards are the
//! conditions of `if` (with an arm that leaves by `return`, `panic`, `break` or `continue`), `assert`, `while`, `for`, `match` with a guard arm, the value of an `if`, `match` or block, a `let` condition; the kills between a guard
//! and a read are an assignment, a call with `inout` of a key, of the whole struct `p`, a whole assignment of `p`, a write of another variable. The reads are `s = s + xs[idx]` and a read through a `let`; the index is a key, a key
//! plus 1 or 2, `% 8`, `+% 1`, an `if` value, or a literal. The model says for each `(l, i0, j0)` the value or a panic (`return`, an overflow of a `+`, a read out of range; values and panics only).
//!
//! The families (`FAMS`) are the kinds of statements a form draws: chains of `if` and the arms that leave, with `let`; the same with loops (`for`, `while`); with the values (`if`, `match`, block); all of them.

use super::{ACC, C, CNT, E, Form, KEY, M, Nm, OTH, PA, PB, S, TOP, X, add, lines, plus, run};
use crate::test_support::sweep::Rng;

const IF: u8 = 1;
const LEAVE: u8 = 2;
const LOOP: u8 = 4;
const EXPR: u8 = 8;
const LETS: u8 = 16;

pub(super) struct Fam {
    pub(super) name: &'static str,
    kinds: u8,
}

pub(super) const FAMS: [Fam; 4] = [
    Fam { name: "chains", kinds: IF | LEAVE | LETS },
    Fam { name: "loops", kinds: IF | LEAVE | LOOP },
    Fam { name: "values", kinds: IF | LEAVE | EXPR | LETS },
    Fam { name: "mixed", kinds: IF | LEAVE | LOOP | EXPR | LETS },
];

const KEYS: [usize; 5] = [KEY, OTH, PA, PB, CNT];
const LITS: [u64; 8] = [0, 1, 2, 4, 6, 7, 8, 9];
const ARGS: [u64; 9] = [0, 1, 3, 6, 7, 8, 9, TOP - 1, TOP];
const OPS: [&str; 4] = ["<", "<=", ">", ">="];
const DEPTH: usize = 3;

fn v(k: usize) -> E {
    E::V(k)
}

fn cmp(op: &'static str, a: E, b: E) -> C {
    C::Cmp(op, a, b)
}

fn bx<T>(x: T) -> Box<T> {
    Box::new(x)
}

fn blk(e: E) -> E {
    E::Blk(vec![], bx(e))
}

struct Gen<'a> {
    r: &'a mut Rng,
    kinds: u8,
    /// The key most guards and reads are about, the bound of the guards (a literal, or `xs.len()`).
    key: usize,
    bound: E,
    uid: usize,
    /// No `step(inout ..)` in the conditions drawn (the guard of a `match` arm).
    pure: bool,
}

impl Gen<'_> {
    fn key(&mut self) -> usize {
        if self.r.chance(70) {
            self.key
        } else if self.r.chance(90) {
            *self.r.pick(&KEYS[..4])
        } else {
            *self.r.pick(&KEYS)
        }
    }

    /// A literal near the bound, or any of the literals.
    fn lit(&mut self) -> E {
        if self.r.chance(60) {
            match self.r.below(4) {
                0 => E::Lit(7),
                1 | 2 => self.bound.clone(),
                _ => plus(self.bound.clone(), 1),
            }
        } else {
            E::Lit(*self.r.pick(&LITS))
        }
    }

    fn op(&mut self) -> &'static str {
        OPS[self.r.below(4)]
    }

    fn atom(&mut self) -> C {
        let k = self.key();
        let n = self.r.range(1, 2) as u64;
        let roll = self.r.below(100);
        let roll = if self.pure && (60..63).contains(&roll) { 63 } else { roll };
        match roll {
            0..=11 => cmp("!=", v(k), self.lit()),
            12..=19 => cmp("==", v(k), self.lit()),
            20..=29 => cmp(self.op(), plus(v(k), n), self.lit()),
            30..=33 => cmp(["<", "<="][self.r.below(2)], E::AddW(bx(v(k)), n), self.lit()),
            34..=36 => cmp(["<", "<="][self.r.below(2)], E::AddS(bx(v(k)), n), self.lit()),
            37..=42 => cmp(self.op(), self.lit(), v(k)),
            43..=49 => cmp(self.op(), v(k), v(self.key())),
            50..=53 => cmp("<", v(k), E::G(bx(v(*self.r.pick(&[KEY, OTH]))))),
            54..=56 => C::Pos(v(*self.r.pick(&KEYS))),
            57..=59 => cmp("<", v(k), plus(v(*self.r.pick(&[KEY, OTH, PA])), 1)),
            60..=62 => C::Step(*self.r.pick(&[KEY, OTH, PA])),
            _ => cmp(self.op(), v(k), self.lit()),
        }
    }

    fn cond(&mut self, d: usize) -> C {
        let roll = self.r.below(100);
        if d < 2 && roll < 25 {
            C::And(bx(self.cond(d + 1)), bx(self.cond(d + 1)))
        } else if d < 2 && roll < 50 {
            C::Or(bx(self.cond(d + 1)), bx(self.cond(d + 1)))
        } else if d < 2 && roll < 58 {
            C::Not(bx(self.cond(d + 1)))
        } else {
            self.atom()
        }
    }

    fn pure_cond(&mut self) -> C {
        self.pure = true;
        let c = self.cond(0);
        self.pure = false;
        c
    }

    fn idx(&mut self) -> E {
        let k = self.key();
        let roll = self.r.below(100);
        match roll {
            0..=59 => v(k),
            60..=74 => plus(v(k), self.r.range(1, 2) as u64),
            75..=79 => E::Rem(bx(v(k)), 8),
            80..=84 => E::AddW(bx(v(k)), 1),
            85..=89 => {
                let c = self.cond(2);
                let lit = self.lit();
                E::IfVal(bx(c), bx(blk(v(k))), bx(blk(lit)))
            }
            90..=92 => E::IfVal(bx(self.atom()), bx(blk(v(k))), bx(blk(E::Lit(7)))),
            _ => self.lit(),
        }
    }

    fn id(&mut self) -> usize {
        self.uid += 1;
        self.uid
    }

    fn read(&mut self) -> S {
        let idx = self.idx();
        if self.r.chance(88) && self.r.chance(80) { S::Add(E::Idx(bx(idx))) } else { S::LetRead(self.id(), idx) }
    }

    fn kill(&mut self) -> S {
        let k = *self.r.pick(&[KEY, OTH, PA, PB]);
        let n = self.r.range(1, 3) as u64;
        match self.r.below(100) {
            0..=29 => S::Set(k, plus(v(k), n)),
            30..=39 => S::Set(k, E::Lit(*self.r.pick(&LITS))),
            40..=49 => S::Bump(k),
            50..=57 => S::PSet(plus(v(PA), 2), v(PB)),
            58..=62 => S::CallP(0, PA),
            63..=66 => S::CallP(1, PB),
            67..=71 => S::Set(CNT, plus(v(CNT), 1)),
            72..=75 => S::Set(PB, plus(v(PB), 1)),
            76..=79 => S::Set(KEY, v(OTH)),
            80..=83 => S::Set(OTH, v(KEY)),
            84..=87 => S::PSet(v(OTH), v(KEY)),
            _ => S::Set(k, plus(v(k), 1)),
        }
    }

    fn block(&mut self, d: usize, lp: bool) -> Vec<S> {
        let n = *self.r.pick(&[1, 1, 2, 3]);
        (0..n).map(|_| self.stmt(d, lp)).collect()
    }

    fn stmt(&mut self, d: usize, lp: bool) -> S {
        let roll = self.r.below(1000);
        if d >= DEPTH || roll < 300 {
            return match self.r.below(100) {
                0..=54 => self.read(),
                55..=79 => self.kill(),
                _ if self.kinds & LETS != 0 => {
                    let (id, k) = (self.id(), self.key());
                    let idx = if self.r.chance(50) { v(k) } else { E::Rem(bx(v(k)), 8) };
                    S::LetRead(id, idx)
                }
                _ => self.read(),
            };
        }
        let kinds = self.kinds;
        match roll {
            300..=499 => {
                let c = self.cond(0);
                let a = self.block(d + 1, lp);
                let b = if self.r.chance(60) { self.block(d + 1, lp) } else { vec![] };
                S::If(c, a, b)
            }
            500..=619 if kinds & LEAVE != 0 => {
                let mut leaves = vec![S::Ret(7), S::Panic, S::RetAcc];
                if lp {
                    leaves.extend([S::Break, S::Cont]);
                }
                let leave = self.r.pick(&leaves).clone();
                let c = self.cond(0);
                if self.r.chance(70) {
                    S::If(c, vec![leave], vec![])
                } else {
                    S::If(c, self.block(d + 1, lp), vec![leave])
                }
            }
            620..=669 if kinds & LEAVE != 0 => S::Assert(self.cond(0)),
            670..=799 if kinds & LOOP != 0 => S::For(E::Lit(self.r.below(4) as u64), self.block(d + 1, true)),
            800..=899 if kinds & LOOP != 0 => {
                // the turns are counted by `c`: a turn adds 1 to it and the fourth ends the loop
                let mut body =
                    vec![S::Set(CNT, plus(v(CNT), 1)), S::If(cmp(">", v(CNT), E::Lit(3)), vec![S::Break], vec![])];
                body.extend(self.block(d + 1, true));
                S::While(self.cond(0), body)
            }
            900..=929 if kinds & EXPR != 0 => {
                let (c, idx, lit) = (self.cond(0), self.idx(), self.lit());
                S::Add(E::IfVal(bx(c), bx(blk(E::Idx(bx(idx)))), bx(blk(lit))))
            }
            930..=944 if kinds & EXPR != 0 => {
                let (k, g) = (self.key(), self.pure_cond());
                S::Match(v(k), g, self.block(d + 1, lp), self.block(d + 1, lp), self.block(d + 1, lp))
            }
            945..=959 if kinds & EXPR != 0 => {
                let (k, g) = (self.key(), self.pure_cond());
                let (a, b, lit) = (self.idx(), self.idx(), self.lit());
                S::Add(E::MatchVal(bx(v(k)), bx(g), bx(E::Idx(bx(a))), bx(E::Idx(bx(b))), bx(lit)))
            }
            960..=974 if kinds & EXPR != 0 => {
                let ss = self.block(d + 1, false);
                S::Add(E::Blk(ss, bx(E::Idx(bx(self.idx())))))
            }
            975..=999 if kinds & LETS != 0 => {
                let (id, c) = (self.id(), self.cond(0));
                S::LetCond(id, c, self.block(d + 1, lp))
            }
            _ => self.read(),
        }
    }
}

/// The value the function returns at the end of its body (`s + i + j + c + p.a + p.b + xs[0]`), or a panic.
fn tail(m: &M) -> Option<u64> {
    [KEY, OTH, CNT, PA, PB]
        .iter()
        .try_fold(m.v[ACC], |s, &k| add(s, m.v[k]).ok())
        .and_then(|s| add(s, 100 + m.base).ok())
}

/// `per` forms of each family from the seed: a function, the model of its calls (every `i0` of `ARGS` with three of `j0`).
pub(super) fn forms(seed: u64, per: usize) -> Vec<Form> {
    let mut out = Vec::new();
    for (f, fam) in FAMS.iter().enumerate() {
        let mut r = Rng::new(seed.wrapping_add(f as u64 * 7919));
        for _ in 0..per {
            let key = *r.pick(&[KEY, KEY, PA, OTH, PB]);
            let (l, span) = (*r.pick(&[7u64, 8, 9]), r.chance(15));
            let pb = *r.pick(&[8u64, 8, 7, 9, 4, 1]);
            let bound = if span && r.chance(40) { E::Len } else { E::Lit(pb) };
            let mut g = Gen { r: &mut r, kinds: fam.kinds, key, bound, uid: 0, pure: false };
            let body = g.block(0, false);
            let nm = Nm { key: "i", oth: "j", tab: "xs" };
            let mut text =
                String::from("var i = i0\nvar j = j0\nvar c: U32 = 0\nvar s: U32 = 0\nvar p = P { a: i0, b: j0 }\n");
            text += &lines(&body, &nm);
            text += "s + i + j + c + p.a + p.b + xs[0]\n";
            let mut calls = Vec::new();
            let mut js = ARGS;
            r.shuffle(&mut js);
            for &i in &ARGS {
                for &j in &js[..3] {
                    let mut m = M { v: [i, j, 0, 0, i, j], j0: j, len: l, base: 0, fuel: 1000 };
                    let out = match run(&body, &mut m) {
                        Ok(()) => tail(&m),
                        Err(X::Ret(n)) => Some(n),
                        Err(X::Panic) => None,
                        Err(_) => panic!("a `break` or `continue` outside a loop"),
                    };
                    calls.push((l, i, j, out));
                }
            }
            out.push(Form {
                shape: "drawn",
                kill: fam.name,
                key: "drawn",
                span,
                inout: false,
                notab: false,
                extra: 0,
                body: text,
                calls,
            });
        }
    }
    out
}
