//! W8-04 U1b (R-554): V-21 on the flow of control, in a Core made by hand
//! from a small text: the code no path reaches, the merges of the paths
//! that leave a loop or an `Exits`, and the back edge of a loop. A table
//! of the forms accepted and rejected, and a comparison with a reference
//! that counts the paths of small bodies made from a fixed seed, each loop
//! run up to twice each time it is entered.
//!
//! The text: `u` a use of the alias `q` of `t.0`, `w` a write of `t.0`
//! (not through `q`), `x` one of `t.1`; `b`, `c`, `r`, `p` a `break`, a
//! `continue`, a `return`, a `panic`; `b1`, `c1` a `break 1`, a `continue 1`
//! (past the body of one loop, as the normal form of a jump in a condition
//! of a loop); `a` the `Alias` of `q` (else it is
//! the first statement); `if {…} {…}`; `wh {…}` a `while` of a condition
//! that may leave, `wt {…}` a `while true`, `wc {…} {…}` a `while` whose
//! condition runs the statements of its first block, `fo {…}` a `for`;
//! `ex [ ? {…} _ {…} ]` an `Exits` whose arm `?` runs if its test holds and
//! `_` always, each left at its end, and whose arm `| {…}` is the statements
//! as they are; `lv` a `Leave`; `ifc {…} {…} {…}` an `if` whose condition
//! runs the statements of its first block; `lg {…}` the right operand of a
//! `&&`. V-07 on where a `Leave` stands, in the same text. The text is
//! read by the tests of V-11 too (`owned_tests.rs`), with the forms of
//! its locals: `m`, `d`, `i`, `s`, `l`, `ps` (a `panic` that shows it),
//! and of a second local `m2`, …, `l2`, `u2`, `ps2` ([`N::O`]), and the
//! jumps past more bodies `b2`, `c2`, `b3`, `c3` ([`N::J`]).

use onsa_diag::{FileId, Span};

use crate::ir::*;
use crate::{Rule, verify};

#[derive(Debug, Clone)]
pub(super) enum N {
    U,
    W,
    X,
    B,
    C,
    B1,
    C1,
    R,
    P,
    A,
    Lv,
    If(Vec<N>, Vec<N>),
    IfC(Vec<N>, Vec<N>, Vec<N>),
    Wh(Vec<N>),
    Wt(Vec<N>),
    Wc(Vec<N>, Vec<N>),
    Fo(Vec<N>),
    Ex(Vec<Vec<N>>),
    Lg(Vec<N>),
    /// Of V-11, of the local 0 or 1: `m` a `Move`, `d` a `Drop`, `i` a
    /// `Drop` if live, `s` an assignment, `l` a `Let`, `p` a `panic` that
    /// shows it, `u` a read (of the local 1; of the local 0, [`N::U`]).
    O(char, u8),
    /// Of V-11: a `break` (or a `continue`) past `n` bodies, `n` 2 or 3.
    J(bool, u8),
}

pub(super) fn parse(text: &str) -> Vec<N> {
    let spaced = text.replace('{', " { ").replace('}', " } ").replace('[', " [ ").replace(']', " ] ");
    let mut t = spaced.split_whitespace().peekable();
    let ns = list(&mut t);
    assert!(t.next().is_none(), "{text}");
    ns
}

fn list<'t>(t: &mut std::iter::Peekable<impl Iterator<Item = &'t str>>) -> Vec<N> {
    let mut out = Vec::new();
    while let Some(&w) = t.peek() {
        if matches!(w, "}" | "]" | "?" | "_" | "|") {
            break;
        }
        t.next();
        out.push(match w {
            "u" => N::U,
            "w" => N::W,
            "x" => N::X,
            "b" => N::B,
            "c" => N::C,
            "b1" => N::B1,
            "c1" => N::C1,
            "r" => N::R,
            "p" => N::P,
            "a" => N::A,
            "lv" => N::Lv,
            "if" => N::If(group(t), group(t)),
            "ifc" => N::IfC(group(t), group(t), group(t)),
            "wh" => N::Wh(group(t)),
            "wt" => N::Wt(group(t)),
            "wc" => N::Wc(group(t), group(t)),
            "fo" => N::Fo(group(t)),
            "lg" => N::Lg(group(t)),
            "ex" => {
                assert_eq!(t.next(), Some("["));
                let mut arms = Vec::new();
                while let Some(k) = t.next().filter(|&k| k != "]") {
                    let a = group(t);
                    arms.push(match k {
                        "?" => vec![N::If([a, vec![N::Lv]].concat(), Vec::new())],
                        "_" => [a, vec![N::Lv]].concat(),
                        "|" => a,
                        _ => panic!("no arm `{k}`"),
                    });
                }
                N::Ex(arms)
            }
            "m" | "d" | "i" | "s" | "l" | "ps" => N::O(w.as_bytes()[0] as char, 0),
            "m2" | "d2" | "i2" | "s2" | "l2" | "u2" | "ps2" => N::O(w.as_bytes()[0] as char, 1),
            "b2" | "b3" | "c2" | "c3" => N::J(w.starts_with('b'), w.as_bytes()[1] - b'0'),
            _ => panic!("no form `{w}`"),
        });
    }
    out
}

fn group<'t>(t: &mut std::iter::Peekable<impl Iterator<Item = &'t str>>) -> Vec<N> {
    assert_eq!(t.next(), Some("{"));
    let ns = list(t);
    assert_eq!(t.next(), Some("}"));
    ns
}

fn sp() -> Span {
    Span::new(FileId(0), 0, 0)
}

fn n(v: i128) -> Expr {
    Expr::new(Types::U32, sp(), ExprKind::Lit(Lit::Int(v)))
}

fn yes() -> Expr {
    Expr::new(Types::BOOL, sp(), ExprKind::Lit(Lit::Bool(true)))
}

/// A condition that may not hold: not the literal `true`.
fn some() -> Expr {
    Expr::new(Types::BOOL, sp(), ExprKind::Cmp { op: CmpOp::Eq, lhs: Box::new(n(0)), rhs: Box::new(n(0)) })
}

fn st(kind: StmtKind) -> Stmt {
    Stmt { span: sp(), kind }
}

fn blk(stmts: Vec<Stmt>) -> Block {
    Block { stmts, value: None }
}

/// `t: (U32, U32)`, the `inout` parameter, and `q: U32` the alias of `t.0`.
const T: LocalId = LocalId(0);
const Q: LocalId = LocalId(1);

/// The Core of a text: its locals, the variables of the `for`s added.
struct Build {
    locals: Vec<Local>,
}

impl Build {
    fn stmts(&mut self, ns: &[N]) -> Vec<Stmt> {
        ns.iter().map(|x| self.stmt(x)).collect()
    }

    fn stmt(&mut self, x: &N) -> Stmt {
        let field = |i| Place::Field(Box::new(Place::Local(T)), i);
        st(match x {
            N::U => StmtKind::Expr(Expr::new(Types::U32, sp(), ExprKind::Local(Q))),
            N::W => StmtKind::Assign(field(0), n(1)),
            N::X => StmtKind::Assign(field(1), n(1)),
            N::B => StmtKind::Break(0),
            N::C => StmtKind::Continue(0),
            N::B1 => StmtKind::Break(1),
            N::C1 => StmtKind::Continue(1),
            N::R => StmtKind::Return(None),
            N::P => {
                let panic = ExprKind::Panic { msg: MsgId(0), origin: PanicOrigin::Panic, shown: Vec::new() };
                StmtKind::Expr(Expr::new(Types::UNIT, sp(), panic))
            }
            N::A => StmtKind::Alias(Q, field(0)),
            N::Lv => StmtKind::Leave(None),
            N::If(a, b) => StmtKind::If(some(), blk(self.stmts(a)), blk(self.stmts(b))),
            N::IfC(c, a, b) => {
                let cond = Block { stmts: self.stmts(c), value: Some(Box::new(some())) };
                StmtKind::If(
                    Expr::new(Types::BOOL, sp(), ExprKind::Block(cond)),
                    blk(self.stmts(a)),
                    blk(self.stmts(b)),
                )
            }
            N::Wh(b) => StmtKind::While(some(), blk(self.stmts(b))),
            N::Wt(b) => StmtKind::While(yes(), blk(self.stmts(b))),
            N::Wc(c, b) => {
                let cond = Block { stmts: self.stmts(c), value: Some(Box::new(some())) };
                StmtKind::While(Expr::new(Types::BOOL, sp(), ExprKind::Block(cond)), blk(self.stmts(b)))
            }
            N::Fo(b) => {
                let local = LocalId(self.locals.len() as u32);
                self.locals.push(Local::value("i", Types::U32));
                StmtKind::for_excluded(local, n(0), n(2), blk(self.stmts(b)))
            }
            N::Ex(arms) => StmtKind::exits(sp(), arms.iter().map(|a| blk(self.stmts(a))).collect()),
            N::O(..) | N::J(..) => panic!("no form of V-21 `{x:?}`"),
            N::Lg(a) => {
                let rhs = Expr::new(
                    Types::BOOL,
                    sp(),
                    ExprKind::Block(Block { stmts: self.stmts(a), value: Some(Box::new(yes())) }),
                );
                let and = ExprKind::Logic { op: LogicOp::And, lhs: Box::new(some()), rhs: Box::new(rhs) };
                StmtKind::Expr(Expr::new(Types::BOOL, sp(), and))
            }
        })
    }
}

/// `g(inout t: (U32, U32))` of the body `ns`, the `Alias` of `q` first when
/// `ns` has none.
fn module(ns: &[N]) -> Module {
    let mut m = Module::default();
    let pair = m.tys.intern(TyKind::Tuple(vec![Types::U32, Types::U32].into_boxed_slice()));
    let q = Local { name: "q".into(), ty: Types::U32, kind: LocalKind::Alias { write: false } };
    let mut b = Build { locals: vec![Local::value("t", pair), q] };
    let mut stmts = b.stmts(ns);
    if !has_alias(ns) {
        stmts.insert(0, b.stmt(&N::A));
    }
    m.messages.push("x".into());
    m.fns.push(FnDef {
        env: 0,
        wrapper: false,
        name: "g".into(),
        params: vec![Param { local: T, mode: Mode::Inout, ty: pair }],
        ret: Types::UNIT,
        sret: false,
        rt: false,
        locals: b.locals,
        body: Some(blk(stmts)),
        span: sp(),
        fp_relaxed: false,
        test: None,
        decl: None,
        hoisted: Vec::new(),
        ret_local: None,
        reuse: None,
        homes: Vec::new(),
        no_fill: Vec::new(),
    });
    m.fill_all_facts();
    m
}

fn has_alias(ns: &[N]) -> bool {
    ns.iter().any(|x| match x {
        N::A => true,
        N::If(a, b) | N::Wc(a, b) => has_alias(a) || has_alias(b),
        N::IfC(c, a, b) => has_alias(c) || has_alias(a) || has_alias(b),
        N::Wh(a) | N::Wt(a) | N::Fo(a) | N::Lg(a) => has_alias(a),
        N::Ex(arms) => arms.iter().any(|a| has_alias(a)),
        N::U | N::W | N::X | N::B | N::C | N::B1 | N::C1 | N::R | N::P | N::Lv | N::O(..) | N::J(..) => false,
    })
}

/// Whether V-21 accepts the body; another rule broken is the text's error.
fn accepted(text: &str, ns: &[N]) -> bool {
    let m = module(ns);
    match verify(&m) {
        Ok(()) => {
            assert_eq!(leaves_apart(&m), 0, "`{text}`");
            true
        }
        Err(e) if e.rule == Rule::V21 => false,
        Err(e) => panic!("`{text}`: {e}"),
    }
}

/// The forms of the advisor's table (W8-04 U1/adv, 3): accepted and rejected.
#[test]
fn v21_reads_the_paths_that_reach_a_use() {
    let rows: &[(&str, bool)] = &[
        // No path reaches past a way out (class A of R-554).
        ("w r u", true),
        ("if { w r } { } u", true),
        ("if { w p } { } u", true),
        ("if { w r } { w r } u", true),
        ("ex [ ? { w r } _ { w r } ] u", true),
        ("lg { w p } u", true),
        ("lg { w } u", false),
        ("w lg { p } u", false),
        ("w if { r } { p } u", true),
        ("w u", false),
        ("if { w } { } u", false),
        // A loop: its back edge, its exits.
        ("wh { u w b }", true),
        ("wh { u if { w b } { } }", true),
        ("wh { u if { w r } { } }", true),
        ("wh { a if { w c } { } u }", true),
        ("wt { if { b } { } w r } u", true),
        ("if { wt { w if { r } { } } } { } u", true),
        ("wh { wh { u w b } b }", true),
        ("fo { x u }", true),
        ("wh { u if { w c } { } }", false),
        ("wh { if { w c } { } u }", false),
        ("wh { if { w b } { } } u", false),
        ("wh { w } u", false),
        ("wt { u if { b } { } w }", false),
        ("wh { if { u } { } w }", false),
        ("wh { wh { u w } b }", false),
        ("wh { wh { u b } w }", false),
        // The arms in a loop, in either order (1.3 of the advisor).
        ("fo { if { w } { u } }", false),
        ("fo { if { u } { w } }", false),
        // A jump out of a condition is of the loop around, in a later turn with the back edge.
        ("wh { wc { if { b } { } } { x } } u", true),
        ("wh { wc { if { b } { } } { w } } u", false),
        ("wh { wc { if { c } { } } { w } u }", false),
        ("wt { wc { if { b } { } } { w } } u", false),
        ("wt { wc { if { b } { } } { w } r } u", false),
        ("wh { u wc { if { c } { } } { w } r }", false),
        // `Exits`: the arms apart (class B), the paths that leave.
        ("ex [ ? { w } _ { u } ]", true),
        ("ex [ ? { w r } _ { u } ]", true),
        ("ex [ ? { x } ? { w } _ { u } ]", true),
        ("wh { ex [ ? { u b } _ { w b } ] }", true),
        ("ex [ ? { w } _ { x } ] u", false),
        ("ex [ ? { w } ] u", false),
        // An `Exits` in an arm that ends reached, of no `Leave`: the outer one is left by its own.
        ("ex [ | { if { w lv } { } } | { ex [ | { } ] p } ] u", false),
        ("wh { ex [ ? { u } _ { w } ] }", false),
        ("wh { ex [ ? { w c } _ { } ] u }", false),
        // A jump past a body, as the normal form of one in a condition (class C).
        ("wh { wt { if { w b1 } { } if { b } { } u } }", true),
        ("wh { wt { if { x b1 } { } if { b } { } } u }", true),
        ("fo { ex [ ? { wt { if { w b1 } { } if { b } { } } } _ { u } ] }", true),
        ("wh { wt { if { w b1 } { } if { b } { } u } } u", false),
        ("wh { wt { if { w c1 } { } if { b } { } } u }", false),
        ("wh { u wt { if { w c1 } { } if { b } { } } }", false),
        ("fo { ex [ ? { wt { if { w b1 } { } if { b } { } } } _ { u } ] } u", false),
    ];
    for &(text, want) in rows {
        assert_eq!(accepted(text, &parse(text)), want, "`{text}`");
    }
}

/// The possible states of the alias, not lost (0) and lost (1), at a point.
type St = [bool; 2];

fn or(a: St, b: St) -> St {
    [a[0] || b[0], a[1] || b[1]]
}

const NONE: St = [false, false];

/// The states of the paths that go on, that break and that continue (by
/// the bodies of loops they are past), and that leave.
#[derive(Default)]
struct Out {
    on: St,
    brk: [St; 2],
    cont: [St; 2],
    lv: St,
}

fn ors(a: [St; 2], b: [St; 2]) -> [St; 2] {
    [or(a[0], b[0]), or(a[1], b[1])]
}

/// The paths of `ns` from the states `s`, each loop run up to twice each
/// time it is entered: `bad` if one uses the alias lost. As the conditions
/// are of no state and a state only grows (but at an `Alias`), a use lost
/// in a later turn is so in the second.
fn run(ns: &[N], s: St, bad: &mut bool) -> Out {
    let mut o = Out { on: s, ..Out::default() };
    for x in ns {
        let r = step(x, o.on, bad);
        (o.on, o.brk, o.cont, o.lv) = (r.on, ors(o.brk, r.brk), ors(o.cont, r.cont), or(o.lv, r.lv));
    }
    o
}

fn step(x: &N, s: St, bad: &mut bool) -> Out {
    let any = s[0] || s[1];
    let on = |on| Out { on, ..Out::default() };
    match x {
        N::U => {
            *bad |= s[1];
            on(s)
        }
        N::W => on([false, any]),
        N::A => on([any, false]),
        N::X => on(s),
        N::B => Out { brk: [s, NONE], ..Out::default() },
        N::C => Out { cont: [s, NONE], ..Out::default() },
        N::B1 => Out { brk: [NONE, s], ..Out::default() },
        N::C1 => Out { cont: [NONE, s], ..Out::default() },
        N::R | N::P => on(NONE),
        N::Lv => Out { lv: s, ..Out::default() },
        N::If(a, b) => {
            let (a, b) = (run(a, s, bad), run(b, s, bad));
            Out { on: or(a.on, b.on), brk: ors(a.brk, b.brk), cont: ors(a.cont, b.cont), lv: or(a.lv, b.lv) }
        }
        N::IfC(c, a, b) => {
            let rc = run(c, s, bad);
            let (a, b) = (run(a, rc.on, bad), run(b, rc.on, bad));
            Out {
                on: or(a.on, b.on),
                brk: ors(rc.brk, ors(a.brk, b.brk)),
                cont: ors(rc.cont, ors(a.cont, b.cont)),
                lv: or(rc.lv, or(a.lv, b.lv)),
            }
        }
        N::Lg(a) => {
            let r = run(a, s, bad);
            Out { on: or(s, r.on), ..r }
        }
        N::Ex(arms) => {
            let (mut o, mut rest) = (Out::default(), s);
            for a in arms {
                let r = run(a, rest, bad);
                (o.brk, o.cont, o.lv, rest) = (ors(o.brk, r.brk), ors(o.cont, r.cont), or(o.lv, r.lv), r.on);
            }
            Out { on: or(o.lv, rest), brk: o.brk, cont: o.cont, lv: NONE }
        }
        N::Wh(b) | N::Wt(b) | N::Fo(b) => looped(x, &[], b, s, bad),
        N::Wc(c, b) => looped(x, c, b, s, bad),
        N::O(..) | N::J(..) => panic!("no form of V-21 `{x:?}`"),
    }
}

/// A loop `x` of the condition statements `c` and the body `b`.
fn looped(x: &N, c: &[N], b: &[N], s: St, bad: &mut bool) -> Out {
    let mut o = Out::default();
    let mut head = s;
    for turn in 0..3 {
        let r = run(c, head, bad);
        (o.brk, o.cont) = (ors(o.brk, r.brk), ors(o.cont, r.cont));
        if !matches!(x, N::Wt(_)) {
            o.on = or(o.on, r.on);
        }
        if turn == 2 {
            break;
        }
        let r = run(b, r.on, bad);
        o.on = or(o.on, r.brk[0]);
        // Past this body: of the loop around.
        (o.brk[0], o.cont[0]) = (or(o.brk[0], r.brk[1]), or(o.cont[0], r.cont[1]));
        head = or(r.on, r.cont[0]);
    }
    o
}

/// A small linear congruential generator, of a fixed seed.
pub(super) struct Gen(pub(super) u64);

impl Gen {
    pub(super) fn below(&mut self, n: u64) -> u64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (self.0 >> 33) % n
    }

    /// Up to 3 statements, of depth up to `depth`; a `break` or a
    /// `continue` when `looped`, `Exits` and `Logic` in no condition; in a
    /// loop, a `while true` of the normal form of a head that jumps.
    fn stmts(&mut self, depth: u32, looped: bool) -> Vec<N> {
        (0..self.below(4)).map(|_| self.stmt(depth, looped)).collect()
    }

    fn stmt(&mut self, depth: u32, looped: bool) -> N {
        let leaves = [N::U, N::U, N::U, N::W, N::W, N::X, N::R, N::P, N::B, N::C];
        let k = self.below(if depth == 0 { 10 } else { 25 });
        match k {
            0..10 => match &leaves[k as usize] {
                N::B | N::C if !looped => N::U,
                x => x.clone(),
            },
            10 => N::If(self.stmts(depth - 1, looped), self.stmts(depth - 1, looped)),
            11 => N::IfC(self.cond(looped, 0), self.stmts(depth - 1, looped), self.stmts(depth - 1, looped)),
            12 | 13 => N::Wh(self.stmts(depth - 1, true)),
            14 => N::Wt(self.stmts(depth - 1, true)),
            15 => N::Fo(self.stmts(depth - 1, true)),
            16 => N::Wc(self.cond(looped, 0), self.stmts(depth - 1, true)),
            17..21 => {
                let arms = (0..1 + self.below(3)).map(|_| self.arm(depth - 1, looped));
                N::Ex(arms.collect())
            }
            // `while true { head; if !c { break }; body }`, its jumps past it (`order/cond.rs`).
            21..24 if looped => {
                let head = [self.cond(true, 1), vec![N::If(vec![N::B], Vec::new())]];
                N::Wt([head.concat(), self.stmts(depth - 1, true)].concat())
            }
            _ => N::Lg((0..self.below(3)).map(|_| [N::U, N::W, N::X, N::P][self.below(4) as usize].clone()).collect()),
        }
    }

    /// An arm as the lowering makes it: a test, a guard (a condition of
    /// statements), a body that leaves at its end unless it jumps; or one
    /// that falls through to the next arm (past the last, the `Exits`).
    fn arm(&mut self, depth: u32, looped: bool) -> Vec<N> {
        let body = self.stmts(depth, looped);
        let with = |mut b: Vec<N>| {
            if !matches!(b.last(), Some(N::R | N::P | N::B | N::C | N::B1 | N::C1)) {
                b.push(N::Lv);
            }
            b
        };
        match self.below(5) {
            4 => body,
            0 => with(body),
            1 => vec![N::If(with(body), Vec::new())],
            2 => {
                let (pre, g) = (self.stmts(0, looped), self.cond(looped, 0));
                vec![N::If([pre, vec![N::IfC(g, with(body), Vec::new())]].concat(), Vec::new())]
            }
            _ => vec![N::IfC(self.cond(looped, 0), with(body), Vec::new())],
        }
    }

    /// The statements of a condition: of the loop around, its `break`s and
    /// `continue`s, past `past` bodies of loops.
    fn cond(&mut self, looped: bool, past: usize) -> Vec<N> {
        (0..self.below(3))
            .map(|_| match self.below(5) {
                0 if looped => N::If(vec![[N::B, N::B1][past].clone()], Vec::new()),
                1 if looped => N::If(vec![[N::C, N::C1][past].clone()], Vec::new()),
                2 => N::W,
                3 => N::X,
                _ => N::U,
            })
            .collect()
    }
}

/// V-21 against the reference of the paths ([`run`]), on 1000 bodies of a
/// fixed seed: each accepted exactly when no path uses the alias lost.
#[test]
fn v21_is_the_reference_of_the_paths() {
    let mut g = Gen(0x5eed_0554);
    let (mut rejected, mut total, mut past) = (0, 0, [0, 0]);
    while total < 1000 {
        let ns: Vec<N> = (0..1 + g.below(4)).map(|_| g.stmt(3, false)).collect();
        let mut bad = false;
        run(&ns, [true, false], &mut bad);
        let text = format!("{ns:?}");
        assert_eq!(accepted(&text, &ns), !bad, "{ns:?}");
        (rejected, total) = (rejected + u32::from(bad), total + 1);
        if text.contains("B1") || text.contains("C1") {
            past[usize::from(bad)] += 1;
        }
    }
    // Both answers are met, of bodies with a jump past a body too.
    assert!((100..900).contains(&rejected), "{rejected} of {total} rejected");
    assert!(past.iter().all(|&n| n >= 20), "of a jump past a body, {past:?} accepted and rejected");
}

/// Whether V-07 rejects the body; another rule broken is the text's error.
/// Of an `Exits`, `walk::leaving` gives its `Leave`s where V-07 lets them
/// stand (W8-06 U3, D-15): all when V-07 accepts, not all when it rejects
/// one in an `Exits`.
fn v07(text: &str) -> bool {
    let m = module(&parse(text));
    let rejected = match verify(&m) {
        Err(e) if e.rule == Rule::V07 => true,
        Ok(()) => false,
        Err(e) => panic!("`{text}`: {e}"),
    };
    assert_eq!(leaves_apart(&m) > 0, rejected && text.starts_with("ex"), "`{text}`");
    rejected
}

/// Of each `Exits` in `m`, its `Leave`s (not of an `Exits` in it) that
/// `walk::leaving` does not give.
fn leaves_apart(m: &Module) -> usize {
    use crate::walk::{
        Child, Eval, Part, Role, Scope, block_children, expr_children, leaving, stmt_children, walk_block,
    };
    fn count(c: Child<'_>) -> usize {
        let mut n = 0;
        match c {
            Child::Expr(x, ..) if matches!(x.kind, ExprKind::Exits { .. }) => {}
            Child::Expr(x, ..) => expr_children(x, &mut |c| n += count(c)),
            Child::Block(b, ..) => block_children(b, Role::Read, &mut |p| {
                n += match p {
                    Part::Stmt(s) => {
                        let mut k = usize::from(matches!(s.kind, StmtKind::Leave(_)));
                        stmt_children(s, &mut |c| k += count(c));
                        k
                    }
                    Part::Value(v, r) => count(Child::Expr(v, Eval::Always, r)),
                }
            }),
            Child::Place(..) => {}
        }
        n
    }
    let mut apart = 0;
    for b in m.fns.iter().filter_map(|f| f.body.as_ref()) {
        walk_block(b, &mut |e| {
            if let ExprKind::Exits { arms } = &e.kind {
                let mut given = 0;
                leaving(arms, &mut |_| given += 1);
                apart +=
                    arms.iter().map(|a| count(Child::Block(a, Scope::Opens, Eval::Conditional))).sum::<usize>() - given;
            }
        });
    }
    apart
}

/// A `Leave` stands at the end of an arm of an `Exits`: the last statement
/// of the arm, or of a block of an `if` that so stands; no loop between.
#[test]
fn v07_reads_where_a_leave_stands() {
    let rejected = [
        "lv",
        "ex [ | { x lv x } ]",
        "ex [ | { wh { lv } } ]",
        "ex [ | { if { lv x } { } } ]",
        "ex [ | { ifc { lv } { } { } } ]",
        "ex [ | { if { lv } { } x } ]",
        "lg { lv }",
        "ex [ | { lg { lv } lv } ]",
        "ex [ | { fo { lv } lv } ]",
        "if { lv } { }",
        "ex [ | { wc { lv } { } lv } ]",
    ];
    for t in rejected {
        assert!(v07(t), "`{t}`");
    }
    let accepted = [
        "ex [ | { if { lv } { lv } } ]",
        "ex [ | { x lv } | { ex [ | { lv } ] lv } ]",
        "ex [ | { if { if { lv } { } } { lv } } ]",
        "ex [ | { wh { ex [ | { lv } ] } lv } ]",
        "ex [ | { r } | { lv } ]",
    ];
    for t in accepted {
        assert!(!v07(t), "`{t}`");
    }
}
