//! W8-04 U3a1: V-11, its first part, in a Core made by hand: each rule
//! broken alone (the design memo of U3a, 6.1, 1 to 13, and a `__drop`
//! that reads a part of its value dropped), the forms it accepts (6.2, but
//! the turns of a loop past the first: U3a2), and the Core lowered from
//! sources of every kind of owned local, each function of which passes, in
//! both forms (the net of U3 to U5, which place the `Move`s and `Drop`s).

use onsa_diag::{FileId, Span};

use crate::ir::*;
use crate::{Rule, verify};

const SRC: &str = "pub struct H {\n  b: Buf[F32],\n  n: U32,\n}\n\
pub flow cnt() -> F32 at sample {\n  let n = prev~(^n) + 1.0\n  n\n}\n\
pub fn bump(inout n: U32) {\n  n = n + 1\n}\n\
pub enum Two {\n  P,\n  Q,\n}\n\
pub fn kinds(move h: H, st: cnt.State, w: Two) -> U32 uses {Alloc} {\n  0\n}\n";

fn module() -> &'static Module {
    use std::sync::OnceLock;
    static M: OnceLock<Module> = OnceLock::new();
    M.get_or_init(|| super::core_opts(SRC, crate::LowerOptions { drop_params: true, ..Default::default() }))
}

fn fn_id(m: &Module, name: &str) -> FnId {
    FnId(m.fns.iter().position(|f| f.name == name).unwrap_or_else(|| panic!("no {name}")) as u32)
}

fn sp() -> Span {
    Span::new(FileId(0), 0, 0)
}

/// The locals of `g`: `h`, `x`, `r` its parameters of `H` (`move`,
/// `inout`, borrowed), `a` and `z` locals of `H`, `t` one that owns nothing,
/// `y` an alias of a `Buf`, `st` the state of a flow (not Copy, of no kind
/// of drop), `k` a `U32`.
const H_: u32 = 0;
const X: u32 = 1;
const R_: u32 = 2;
const A: u32 = 3;
const T: u32 = 4;
const Y: u32 = 5;
const ST: u32 = 6;
const Z: u32 = 7;
const K: u32 = 8;

/// The types `H`, `Buf[F32]`, the state, and the `__drop` of `H`.
struct Tys {
    h: CTy,
    buf: CTy,
    st: CTy,
    drop_h: FnId,
    two: CTy,
}

fn tys() -> Tys {
    let m = module();
    let kinds = m.fn_(fn_id(m, "t.kinds"));
    let h = kinds.params[0].ty;
    let TypeDefKind::Struct { fields } = &m.types[m.types.iter().position(|d| d.name == "t.H").expect("H")].kind else {
        panic!("H")
    };
    Tys { h, buf: fields[0].1, st: kinds.params[1].ty, drop_h: fn_id(m, "__drop.t_H"), two: kinds.params[2].ty }
}

fn ty_of(l: u32) -> CTy {
    let t = tys();
    match l {
        Y => t.buf,
        ST => t.st,
        K => Types::U32,
        _ => t.h,
    }
}

fn st(kind: StmtKind) -> Stmt {
    Stmt { span: sp(), kind }
}

fn blk(stmts: Vec<Stmt>) -> Block {
    Block { stmts, value: None }
}

fn whole(l: u32) -> Place {
    Place::Local(LocalId(l))
}

/// `l.i`: `.0` the `Buf`, `.1` the `U32`.
fn part(l: u32, i: u32) -> Place {
    Place::Field(Box::new(whole(l)), i)
}

fn ty_at(p: &Place) -> CTy {
    match p {
        Place::Field(_, 0) => tys().buf,
        Place::Field(..) => Types::U32,
        p => ty_of(p.root().0),
    }
}

fn local(l: u32) -> Expr {
    Expr::new(ty_of(l), sp(), ExprKind::Local(LocalId(l)))
}

fn u(l: u32) -> Stmt {
    st(StmtKind::Expr(local(l)))
}

fn m(p: Place) -> Stmt {
    st(StmtKind::Expr(Expr::new(ty_at(&p), sp(), ExprKind::Move(p))))
}

fn drop_(p: Place, when: DropWhen) -> Stmt {
    let via = matches!(p, Place::Local(_)).then(|| tys().drop_h);
    st(StmtKind::Drop { place: p, when, via })
}

fn d(p: Place) -> Stmt {
    drop_(p, DropWhen::Sure)
}

fn i(p: Place) -> Stmt {
    drop_(p, DropWhen::IfLive)
}

fn made(l: u32) -> Expr {
    Expr::new(ty_of(l), sp(), ExprKind::Zeroed)
}

fn l(x: u32) -> Stmt {
    st(StmtKind::Let(LocalId(x), made(x)))
}

fn s(p: Place) -> Stmt {
    let ty = ty_at(&p);
    st(StmtKind::Assign(p, Expr::new(ty, sp(), ExprKind::Zeroed)))
}

fn n(v: i128) -> Expr {
    Expr::new(Types::U32, sp(), ExprKind::Lit(Lit::Int(v)))
}

/// A condition that may not hold.
fn some() -> Expr {
    Expr::new(Types::BOOL, sp(), ExprKind::Cmp { op: CmpOp::Eq, lhs: Box::new(n(0)), rhs: Box::new(n(0)) })
}

fn yes() -> Expr {
    Expr::new(Types::BOOL, sp(), ExprKind::Lit(Lit::Bool(true)))
}

fn if_(a: Vec<Stmt>, b: Vec<Stmt>) -> Stmt {
    st(StmtKind::If(some(), blk(a), blk(b)))
}

fn wh(b: Vec<Stmt>) -> Stmt {
    st(StmtKind::While(some(), blk(b)))
}

fn wt(b: Vec<Stmt>) -> Stmt {
    st(StmtKind::While(yes(), blk(b)))
}

fn ex(arms: Vec<Vec<Stmt>>) -> Stmt {
    st(StmtKind::Exits(arms.into_iter().map(blk).collect()))
}

/// `some() && { stmts; true }`.
fn lg(stmts: Vec<Stmt>) -> Stmt {
    let rhs = Expr::new(Types::BOOL, sp(), ExprKind::Block(Block { stmts, value: Some(Box::new(yes())) }));
    let and = ExprKind::Logic { op: LogicOp::And, lhs: Box::new(some()), rhs: Box::new(rhs) };
    st(StmtKind::Expr(Expr::new(Types::BOOL, sp(), and)))
}

fn alias(p: Place) -> Stmt {
    st(StmtKind::Alias(LocalId(Y), p))
}

/// The `Let` of `t`, which owns nothing, of `e`.
fn lt(e: Expr) -> Stmt {
    st(StmtKind::Let(LocalId(T), e))
}

/// The module with `g` of the body `stmts`, of the `hoisted` locals `hoisted`.
fn g(stmts: Vec<Stmt>, hoisted: &[u32]) -> Module {
    let mut m = module().clone();
    m.messages.push("x".into());
    let names = ["h", "x", "r", "a", "t", "y", "st", "z", "k"];
    let locals = names.iter().enumerate().map(|(i, name)| {
        let kind = match i as u32 {
            T => LocalKind::Unowned,
            Y => LocalKind::Alias { write: false },
            _ => LocalKind::Value,
        };
        Local { name: (*name).into(), ty: ty_of(i as u32), kind }
    });
    let params = [(H_, Mode::Move), (X, Mode::Inout), (R_, Mode::Borrow)];
    m.fns.push(FnDef {
        name: "g".into(),
        params: params.iter().map(|&(l, mode)| Param { local: LocalId(l), mode, ty: ty_of(l) }).collect(),
        ret: Types::UNIT,
        sret: false,
        rt: false,
        locals: locals.collect(),
        body: Some(blk(stmts)),
        span: sp(),
        fp_relaxed: false,
        test: None,
        decl: None,
        hoisted: hoisted.iter().map(|&h| LocalId(h)).collect(),
    });
    m
}

/// `m` is rejected by V-11 with `message`, at a node.
fn rejected(m: &Module, message: &str) {
    let err = verify(m).expect_err(message);
    assert!(err.rule == Rule::V11 && err.message == message && err.span.is_some(), "{message}: {err}");
}

fn ret() -> Stmt {
    st(StmtKind::Return(None))
}

/// Each rule broken alone (memo 6.1, 1 to 13).
#[test]
fn v11_rejects_each_rule_broken_alone() {
    let lv = || st(StmtKind::Leave);
    let cases: Vec<(Vec<Stmt>, &str)> = vec![
        // 1 to 3: a read, a second move, a drop past a move (R1, R3).
        (vec![l(A), m(whole(A)), u(A)], "the local `a` read after a move or a drop"),
        (vec![l(A), m(whole(A)), m(whole(A))], "the local `a` moved after a move or a drop"),
        (vec![l(A), m(whole(A)), d(whole(A))], "the local `a` dropped after a move or a drop"),
        (vec![l(A), d(whole(A)), u(A)], "the local `a` read after a move or a drop"),
        // 4, 5: moved on a path (an arm, the right operand of a `&&`).
        (
            vec![l(A), if_(vec![m(whole(A))], vec![]), u(A)],
            "the local `a` read where a path may have moved or dropped it",
        ),
        (vec![l(A), lg(vec![m(whole(A))]), u(A)], "the local `a` read where a path may have moved or dropped it"),
        // 6, 7: an `Exits`: its arm falls through to the next; past it, the `Leave`s.
        (
            vec![l(A), ex(vec![vec![m(whole(A)), if_(vec![lv()], vec![])], vec![u(A), lv()]])],
            "the local `a` read after a move or a drop",
        ),
        (
            vec![l(A), ex(vec![vec![if_(vec![m(whole(A)), lv()], vec![])], vec![lv()]]), u(A)],
            "the local `a` read where a path may have moved or dropped it",
        ),
        // 8: what owns no value (R6).
        (vec![m(whole(R_))], "the local `r` moved owns no value (a borrowed parameter, an `Unowned`, an alias)"),
        (
            vec![lt(local(H_)), m(whole(T))],
            "the local `t` moved owns no value (a borrowed parameter, an `Unowned`, an alias)",
        ),
        (
            vec![alias(part(H_, 0)), d(whole(Y))],
            "the local `y` dropped owns no value (a borrowed parameter, an `Unowned`, an alias)",
        ),
        // 9: `IfLive` of a path (R5).
        (vec![l(A), i(part(A, 0))], "a `drop if_live` of a path, not of a local whole"),
        // 10: a `let` of a local live (R7).
        (vec![l(A), l(A)], "the local `a` defined by a `let` while it is live"),
        (
            vec![l(A), if_(vec![m(whole(A))], vec![]), l(A)],
            "the local `a` defined by a `let` where a path may leave it live",
        ),
        // 11: the root of a place past a move (R2).
        (vec![l(A), m(whole(A)), s(part(A, 1))], "the local `a` the root of a write after a move or a drop"),
        (vec![l(A), m(whole(A)), alias(part(A, 0))], "the local `a` named by an alias after a move or a drop"),
        (vec![l(A), m(whole(A)), d(part(A, 0))], "the local `a` dropped after a move or a drop"),
        (vec![l(A), m(whole(A)), m(part(A, 0))], "the local `a` moved after a move or a drop"),
        // 12: an `inout` parameter gone where the function returns (R11).
        (vec![m(whole(X)), ret()], "the local `x` given back `inout` after a move or a drop"),
        (
            vec![if_(vec![d(whole(X))], vec![])],
            "the local `x` given back `inout` where a path may have moved or dropped it",
        ),
        // 13: a `let` of what owns nothing of a value made (R12).
        (vec![lt(made(T))], "the local `t` that owns nothing is of a value not of places"),
        // A `while` may leave by its condition, so a move in it may be undone past it.
        (
            vec![l(A), m(whole(A)), wh(vec![s(whole(A)), st(StmtKind::Break(0))]), u(A)],
            "the local `a` read where a path may have moved or dropped it",
        ),
    ];
    for (stmts, message) in cases {
        rejected(&g(stmts, &[]), message);
    }
    // 11: an `inout` argument is read.
    let bump = fn_id(module(), "t.bump");
    let field = Expr::new(Types::U32, sp(), ExprKind::Field { base: Box::new(local(A)), index: 1 });
    let call = ExprKind::Call { fn_: bump, args: vec![Arg { mode: Mode::Inout, expr: field }] };
    let stmts = vec![l(A), m(whole(A)), st(StmtKind::Expr(Expr::new(Types::UNIT, sp(), call)))];
    rejected(&g(stmts, &[]), "the local `a` read after a move or a drop");
    // 13: what owns nothing is no parameter and of a type not Copy.
    let mut m = g(vec![], &[]);
    m.fns.last_mut().expect("g").locals[R_ as usize].kind = LocalKind::Unowned;
    rejected(&m, "the local `r` that owns nothing is a parameter");
    let mut m = g(vec![], &[]);
    m.fns.last_mut().expect("g").locals[K as usize].kind = LocalKind::Unowned;
    rejected(&m, "the local `k` that owns nothing is of a type Copy");
}

/// A `__drop` that reads a part of its value past a drop of the whole (memo 6.4).
#[test]
fn v11_rejects_a_drop_of_parts_that_reads_its_value_dropped() {
    let mut m = module().clone();
    let id = fn_id(&m, "__drop.t_H");
    let h = m.fn_(id).params[0].ty;
    let x = Expr::new(h, sp(), ExprKind::Local(LocalId(0)));
    let read = Expr::new(tys().buf, sp(), ExprKind::Field { base: Box::new(x), index: 0 });
    let drop_x = StmtKind::Drop { place: whole(0), when: DropWhen::Sure, via: Some(id) };
    m.fns[id.0 as usize].body = Some(blk(vec![st(drop_x), st(StmtKind::Expr(read))]));
    let err = verify(&m).expect_err("read");
    assert!(err.rule == Rule::V11 && err.message == "the local `x` read after a move or a drop", "{err}");
}

/// The forms V-11 accepts (memo 6.2 but the turns past the first; the
/// opaque root of a path moved; a local of no kind of drop and a `hoisted`
/// one defined again live).
#[test]
fn v11_accepts_the_paths_that_leave_a_local_live_where_it_is_used() {
    let lv = || st(StmtKind::Leave);
    let brk = || st(StmtKind::Break(0));
    let tail = |p: u32| Block { stmts: vec![], value: Some(Box::new(local(p))) };
    let tails = Expr::new(tys().h, sp(), ExprKind::IfExpr { cond: Box::new(some()), then: tail(H_), else_: tail(R_) });
    let block = Expr::new(tys().h, sp(), ExprKind::Block(tail(X)));
    let tag = Box::new(Expr::new(tys().two, sp(), ExprKind::Zeroed));
    let arms = vec![(0, tail(H_)), (1, tail(R_))];
    let switch = Expr::new(tys().h, sp(), ExprKind::Switch { scrutinee: tag, arms, default: None });
    let accepted: Vec<Vec<Stmt>> = vec![
        // A drop `IfLive` of a local some paths moved; a move, an assignment, a read.
        vec![l(A), if_(vec![m(whole(A))], vec![]), i(whole(A))],
        vec![l(A), m(whole(A)), s(whole(A)), u(A)],
        vec![l(A), d(whole(A)), l(A), u(A)],
        // No path reaches past a `return` or a `panic`; an arm that leaves an `Exits`.
        vec![l(A), if_(vec![m(whole(A)), ret()], vec![]), u(A)],
        vec![l(A), wh(vec![m(whole(A)), ret()]), u(A)],
        vec![l(A), ex(vec![vec![if_(vec![m(whole(A)), lv()], vec![])], vec![u(A), lv()]])],
        vec![l(A), ex(vec![vec![m(whole(A)), lv()], vec![u(A), lv()]]), s(whole(A)), u(A)],
        // A local defined in a scope is undefined past it, also out of a jump.
        vec![if_(vec![l(A)], vec![]), l(A), d(whole(A))],
        vec![wh(vec![l(A), if_(vec![brk()], vec![])]), l(A)],
        vec![ex(vec![vec![l(A), lv()]]), l(A)],
        // A move before a `break`; a `while true` leaves by its `break`s alone (decision 1, 8).
        vec![l(A), wh(vec![if_(vec![m(whole(A)), brk()], vec![])]), i(whole(A))],
        vec![l(A), m(whole(A)), wt(vec![s(whole(A)), brk()]), u(A)],
        // Of several tails, places: what owns nothing.
        vec![lt(tails), u(T)],
        vec![lt(block), u(T)],
        vec![lt(switch), u(T)],
        // The root of a path moved or dropped is opaque: assigned whole again, read (U6 reads the parts).
        vec![l(A), m(part(A, 0)), s(whole(A)), u(A)],
        vec![l(A), d(part(A, 0)), u(A), m(whole(A))],
        // Of no kind of drop (the state of a flow), defined again live.
        vec![l(ST), l(ST), s(whole(ST)), u(ST)],
        // An `inout` parameter assigned again past a move.
        vec![m(whole(X)), s(whole(X))],
    ];
    for stmts in accepted {
        let text = format!("{stmts:?}");
        assert_eq!(verify(&g(stmts, &[])), Ok(()), "{text}");
    }
    // A `hoisted` local of a kind of drop is defined again live till U4 drops it.
    let twice = vec![if_(vec![l(Z), l(Z)], vec![]), if_(vec![l(Z)], vec![])];
    assert_eq!(verify(&g(twice.clone(), &[Z])), Ok(()));
    rejected(&g(twice, &[]), "the local `z` defined by a `let` while it is live");
}

/// The Core lowered from sources of each kind of owned local (the probes
/// of the design of U3a and of its advisor) passes V-11 in both forms.
#[test]
fn v11_accepts_the_core_lowered_of_every_kind_of_owned_local() {
    for src in [PROBE_K, PROBE_B, PROBE_C, PROBE_E] {
        for m in [super::core(src), super::core_unnormalized(src)] {
            let form = m.form;
            assert_eq!(crate::verify::verify_form(&m, form), Ok(()), "{form:?}");
        }
    }
}

/// The probe of the design: each kind of owned local (memo 1.1).
const PROBE_K: &str = r#"pub struct H {
  b: Buf[F32],
  n: U32,
}

fn take(move b: Buf[F32]) -> U32 uses {Alloc} {
  b.len()
}

fn mk(n: U32) -> Buf[F32] uses {Alloc} {
  Buf.zeroed(n)
}

fn mkh(n: U32) -> H uses {Alloc} {
  H { b: mk(n), n: n }
}

fn eat_ref(h: H) -> U32 {
  h.n
}

fn param_move(move b: Buf[F32]) -> U32 uses {Alloc} {
  take(move b)
}

fn owned_let(n: U32) -> U32 uses {Alloc} {
  let a = mk(n)
  let b = move a
  b.len()
}

fn arm_temp(c: Bool, n: U32, xs: Span[F32]) -> U32 uses {Alloc} {
  len_of(if c { mk(n) } else { xs })
}

fn len_of(s: Span[F32]) -> U32 {
  s.len()
}

fn mixed(c: Bool, n: U32, h2: H) -> U32 uses {Alloc} {
  eat_ref(if c { mkh(n) } else { h2 })
}

fn two_tails(c: Bool, h1: H, h2: H) -> U32 {
  let t = if c { h1.b } else { h2.b }
  t.len()
}

fn borrow_bind(h: H) -> U32 {
  let y = h.b
  y.len()
}

fn hoist(c: Bool, n: U32) -> U32 uses {Alloc} {
  (if c { mkh(n).b } else { Buf.zeroed(2) }).len()
}

fn cond_move(c: Bool, n: U32) -> U32 uses {Alloc} {
  let b = mk(n)
  var r: U32 = 0
  if c {
    r = take(move b)
  }
  r
}

fn loop_remake(n: U32) -> U32 uses {Alloc} {
  var b = mk(n)
  var i = take(move b)
  while i < n {
    b = mk(i)
    i = i + take(move b)
  }
  i
}

fn lit_true(n: U32) -> U32 uses {Alloc} {
  let b = mk(n)
  var r: U32 = 0
  while true {
    r = take(move b)
    break
  }
  r
}

fn temp_arg(n: U32) -> U32 uses {Alloc} {
  mk(n).len()
}

fn norm_temp(n: U32) -> U32 uses {Alloc} {
  take(mk(n)) + take(mk(n + 1))
}

test "t" {
  assert owned_let(3) == 3
}

fn hoist_loop(n: U32, xs: Span[F32]) -> U32 uses {Alloc} {
  var t: U32 = 0
  for i in 0..<n {
    t = t + len_of(if i > 2 { mk(n) } else { xs })
  }
  t
}
"#;

/// The advisor's probe: `hoisted` and owned arms, a guard, jumps of a condition, a reassignment.
const PROBE_B: &str = r#"pub struct H { b: Buf[F32], n: U32 }
fn mk(n: U32) -> Buf[F32] uses {Alloc} { Buf.zeroed(n) }
fn take(move b: Buf[F32]) -> U32 uses {Alloc} { b.len() }
fn mkh(n: U32) -> H uses {Alloc} { H { b: Buf.zeroed(n), n: n } }
fn eat(move h: H) -> Bool uses {Alloc} { h.n > 0 }
fn eat_ref(h: H) -> U32 { h.n }
fn eatn(move h: H) -> U32 uses {Alloc} { h.n }
fn len_of(xs: Span[F32]) -> U32 { xs.len() }
fn keep[T: ?Dup](move a: T, c: Bool) -> U32 uses {Alloc} { if c { 1 } else { 0 } }

pub fn hoist_loop(c: Bool, n: U32, xs: [F32; 4]) -> U32 uses {Alloc} {
  var s: U32 = 0
  for _ in 0..<3 {
    s = s + len_of(if c { mk(n) } else { xs })
  }
  s
}

pub fn hoist_buf(c: Bool, n: U32) -> U32 uses {Alloc} {
  var s: U32 = 0
  for _ in 0..<3 {
    s = s + (if c { mkh(n).b } else { Buf.zeroed(2) }).len()
  }
  s
}

pub fn owned_arm(c: Bool, n: U32, h2: H) -> U32 uses {Alloc} {
  var s: U32 = 0
  while s < n {
    s = s + eat_ref(if c { mkh(n) } else { h2 }) + 1
  }
  s
}

pub fn shown(n: U32) uses {Alloc} {
  let h = mkh(n)
  assert h.n == eatn(move h)
}

pub fn shown2(n: U32) uses {Alloc} {
  let h = mkh(n)
  let k = mk(n)
  assert h.b.len() == take(move k)
  assert eat(move h)
}

pub fn andmove(c: Bool, n: U32) -> Bool uses {Alloc} {
  let h = mkh(n)
  c && eat(move h)
}

pub fn guard(n: U32) -> U32 uses {Alloc} {
  let o = Some(mk(n))
  var r: U32 = 0
  match move o {
    Some(b) if n > 2 => { r = take(move b) },
    Some(b) => { r = take(move b) + 1 },
    None => { r = 0 },
  }
  r
}

pub fn while_cond(c: Bool, n: U32, xs: [F32; 4]) -> U32 uses {Alloc} {
  var i: U32 = 0
  while len_of(if c { mk(n) } else { xs }) > i {
    i = i + 1
    if i > 7 { continue }
    let t = mk(i)
    if t.len() > 5 { break }
  }
  i
}

pub fn reassign(n: U32) -> U32 uses {Alloc} {
  var b = mk(n)
  var i = take(move b)
  while i < n {
    b = mk(i)
    i = i + take(move b)
    b = mk(i)
  }
  i
}

pub fn generic(n: U32) -> U32 uses {Alloc} {
  keep(mk(n), true) + keep(n, false)
}

pub fn two_tails(c: Bool, h1: H, h2: H) -> U32 {
  let t = if c { h1.b } else { h2.b }
  t.len()
}
"#;

/// The advisor's probe: a read before a move in one expression, a return, a `let` of a move, `inout`.
const PROBE_C: &str = r#"pub struct H { b: Buf[F32], n: U32 }
pub struct G { h: H, k: U32 }
fn mkh(n: U32) -> H uses {Alloc} { H { b: Buf.zeroed(n), n: n } }
fn eatn(move h: H) -> U32 uses {Alloc} { h.n }
fn two(a: U32, b: U32) -> U32 { a + b }
fn three(h: H, b: U32) -> U32 { h.n + b }
fn mk(n: U32) -> Buf[F32] uses {Alloc} { Buf.zeroed(n) }
fn take(move b: Buf[F32]) -> U32 uses {Alloc} { b.len() }

pub fn bin(n: U32) -> U32 uses {Alloc} {
  let h = mkh(n)
  h.n + eatn(move h)
}

pub fn lit(n: U32) -> (U32, U32) uses {Alloc} {
  let h = mkh(n)
  (h.n, eatn(move h))
}

pub fn idx(n: U32, xs: [U32; 4]) -> U32 uses {Alloc} {
  let h = mkh(n)
  xs[h.n] + eatn(move h)
}

pub fn cmp(n: U32) -> Bool uses {Alloc} {
  let h = mkh(n)
  h.b.len() == eatn(move h)
}

pub fn ret_local(n: U32) -> H uses {Alloc} {
  let h = mkh(n)
  if n > 3 { return h }
  let g = mkh(n + 1)
  g
}

pub fn letmove(n: U32) -> U32 uses {Alloc} {
  let a = mk(n)
  let b = move a
  let c = if n > 2 { move b } else { mk(1) }
  take(move c)
}

pub fn arr(n: U32) -> U32 uses {Alloc} {
  var hs = [mkh(n), mkh(n)]
  hs[0] = mkh(3)
  hs[1].b = mk(2)
  hs[0].n + hs[1].b.len()
}

pub fn inout_field(inout h: H, n: U32) uses {Alloc} {
  h.b = mk(n)
  h = mkh(n)
}

pub fn labeled(n: U32) -> U32 uses {Alloc} {
  let b = mk(n)
  var r: U32 = 0
  var i: U32 = 0
  while i < n {
    var j: U32 = 0
    while j < n {
      if j == 2 {
        r = take(move b)
        return r
      }
      j = j + 1
    }
    i = i + 1
  }
  r
}
"#;

/// The advisor's probe: the state of a flow and a value moved by a `match` or a `for`, assigned again.
const PROBE_E: &str = r#"flow cnt() -> F32 at sample {
  let n = prev~(^n) + 1.0
  n
}
fn mk(n: U32) -> Buf[F32] uses {Alloc} { Buf.zeroed(n) }
fn take(move b: Buf[F32]) -> U32 uses {Alloc} { b.len() }

fn ticks(st: cnt.State) -> U32 { 1 }

pub fn state_reassign(n: U32) -> U32 {
  var st = cnt.init(8.0)
  var i: U32 = 0
  while i < n {
    st = cnt.init(16.0)
    i = i + 1
  }
  st = cnt.init(4.0)
  i + ticks(st)
}

pub fn match_reassign(n: U32) -> U32 uses {Alloc} {
  var o = Some(mk(n))
  var r: U32 = 0
  match move o {
    Some(b) => { r = take(move b) },
    None => { r = 0 },
  }
  o = Some(mk(2))
  match move o {
    Some(b) => { r = r + take(move b) },
    None => {},
  }
  r
}

pub fn for_reassign(n: U32) -> U32 uses {Alloc} {
  var xs = [mk(n), mk(n)]
  var r: U32 = 0
  for b in move xs {
    r = r + take(move b)
  }
  xs = [mk(1), mk(2)]
  for b in move xs {
    r = r + take(move b)
  }
  r
}
"#;
