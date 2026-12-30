//! The facts of the conditions (`bounds/facts.rs`, W8-20 U1-1b): facts put
//! by hand in an `Env` of a body in the normal form, walked as the stage and
//! the verifier tell theirs (`Env::open`, `child`, `child_done`, `close`).
//! A write ends the facts of what it writes, and no more; a part not always
//! evaluated ends the facts put in it; the entry of a loop ends those of
//! what it writes; a fact a write ended is not made again.

use onsa_diag::{FileId, Span};

use crate::bounds::{Env, Iv, Key, tables};
use crate::ir::*;
use crate::walk::{Child, Of, Part, Role, block_children, expr_children, place_children, stmt_children};

fn sp() -> Span {
    Span::new(FileId(0), 0, 0)
}

fn stmt(kind: StmtKind) -> Stmt {
    Stmt { span: sp(), kind }
}

fn expr(ty: CTy, kind: ExprKind) -> Expr {
    Expr::new(ty, sp(), kind)
}

fn u32_(n: i128) -> Expr {
    expr(Types::U32, ExprKind::Lit(Lit::Int(n)))
}

fn local(ty: CTy, l: u32) -> Expr {
    expr(ty, ExprKind::Local(LocalId(l)))
}

/// The statement `n;`, where the walk calls its `at` with `n`.
pub(super) fn at(n: i128) -> Stmt {
    stmt(StmtKind::Expr(u32_(n)))
}

pub(super) fn block(stmts: Vec<Stmt>) -> Block {
    Block { stmts, value: None }
}

const I: u32 = 0;
const J: u32 = 1;
const P: u32 = 2;
const Q: u32 = 3;
/// An alias written through of `p`, and of `p.0`.
const A: u32 = 4;
const B: u32 = 5;
/// A local of one `let`, nothing writing it.
const T: u32 = 6;
const XS: u32 = 7;
const C: u32 = 8;
const K: u32 = 9;
const K2: u32 = 10;
/// The first of 17 more locals of `U32`.
const U: u32 = 11;

/// `p` and `q`: of `(U32, U32, (U32, [U32; 4]))`.
fn pair(m: &mut Module) -> CTy {
    let xs = m.tys.intern(TyKind::Array(Types::U32, 4));
    let inner = m.tys.intern(TyKind::Tuple(vec![Types::U32, xs].into()));
    m.tys.intern(TyKind::Tuple(vec![Types::U32, Types::U32, inner].into()))
}

fn field(p: Place, i: u32) -> Place {
    Place::Field(Box::new(p), i)
}

fn var(l: u32) -> Place {
    Place::Local(LocalId(l))
}

fn cond() -> Expr {
    local(Types::BOOL, C)
}

/// The keys the tests put a fact of, by name.
const KEYS: [&str; 8] = ["i", "j", "p.0", "p.1", "p.2.0", "q.0", "t", "k"];

fn key(name: &str) -> Key {
    let (root, fields) = match name {
        "i" => (I, vec![]),
        "j" => (J, vec![]),
        "p.0" => (P, vec![0]),
        "p.1" => (P, vec![1]),
        "p.2.0" => (P, vec![2, 0]),
        "q.0" => (Q, vec![0]),
        "t" => (T, vec![]),
        _ => (K, vec![]),
    };
    Key { root: LocalId(root), fields, len: false }
}

const IV: Iv = Iv { lo: 0, hi: 7 };

fn put(env: &mut Env<'_>, names: &[&str]) {
    names.iter().for_each(|n| env.put(key(n), IV, None));
}

/// The keys of a fact here.
fn live(env: &Env<'_>) -> Vec<&'static str> {
    KEYS.into_iter().filter(|n| env.fact(&key(n)).is_some()).collect()
}

/// A module of the function of the body `stmts`, of the locals above, in
/// the normal form (of the facts) or not.
fn module(stmts: impl FnOnce(&mut Module) -> Vec<Stmt>, normal: bool) -> Module {
    let mut m = Module::default();
    let (t, xs) = (pair(&mut m), m.tys.intern(TyKind::Array(Types::U32, 4)));
    let value = |name: &str, ty| Local::value(name, ty);
    let alias = |name: &str, ty| Local { kind: LocalKind::Alias { write: true }, ..Local::value(name, ty) };
    let mut locals = vec![value("i", Types::U32), value("j", Types::U32), value("p", t), value("q", t)];
    locals.extend([alias("a", t), alias("b", Types::U32), value("t", Types::U32), value("xs", xs)]);
    locals.extend([value("c", Types::BOOL), value("k", Types::U32), value("k2", Types::U32)]);
    locals.extend((0..17).map(|_| value("u", Types::U32)));
    let body = Some(block(stmts(&mut m)));
    m.fns.push(FnDef {
        env: 0,
        wrapper: false,
        name: "g".into(),
        params: Vec::new(),
        ret: Types::UNIT,
        sret: false,
        rt: false,
        locals,
        body,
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
    m.form = if normal { crate::verify::Form::Normal } else { crate::verify::Form::Lowered };
    m.fill_all_facts();
    m
}

/// Walks `walked` (the body of `m`'s function, or a copy) with an `Env` of
/// `m`'s, as the walks tell theirs, calling `at` at each `n;`; the number
/// of those met.
fn walk_with(m: &Module, walked: &Block, at: &mut At<'_>) -> usize {
    let tables = tables(m);
    let mut env = Env::new(Parts { tys: &m.tys, types: &m.types }, &tables, Some((FnId(0), &m.fns[0])), None);
    let mut met = 0;
    walk(&mut env, walked, &mut |env, n| {
        met += 1;
        at(env, n)
    });
    met
}

pub(super) fn walk(env: &mut Env<'_>, b: &Block, at: &mut At<'_>) {
    block_children(b, Role::Read, &mut |p| match p {
        Part::Stmt(s) => {
            if let StmtKind::Expr(Expr { kind: ExprKind::Lit(Lit::Int(n)), .. }) = s.kind {
                at(env, n);
            }
            node(env, Of::Stmt(s), &|f| stmt_children(s, f), at);
        }
        Part::Value(v, _) => node(env, Of::Expr(v), &|f| expr_children(v, f), at),
    });
}

/// The children of a node, given each.
type List<'a, 'b> = dyn Fn(&mut dyn FnMut(Child<'a>)) + 'b;

/// What the walk calls at `n;`.
type At<'b> = dyn FnMut(&mut Env<'_>, i128) + 'b;

fn node<'a>(env: &mut Env<'_>, of: Of<'a>, list: &List<'a, '_>, at: &mut At<'_>) {
    let mut fr = env.open(of);
    list(&mut |c| {
        env.child(&mut fr, &c);
        match c {
            Child::Expr(x, ..) => node(env, Of::Expr(x), &|f| expr_children(x, f), at),
            Child::Block(b, ..) => walk(env, b, at),
            Child::Place(p, role) => node(env, Of::Place, &|f| place_children(p, role, f), at),
        }
        env.child_done(&mut fr, &c);
    });
    env.close(fr, of);
}

/// The keys of a fact past `write`, of all put before (at `1;`), checked at
/// `2;`; `before`, the statements before both.
fn past(before: Vec<Stmt>, write: impl FnOnce(&mut Module) -> Stmt) -> Vec<&'static str> {
    let m = module(|m| [before, vec![at(1), write(m), at(2)]].concat(), true);
    let mut seen = Vec::new();
    let met = walk_with(&m, m.fns[0].body.as_ref().unwrap(), &mut |env, n| match n {
        1 => put(env, &KEYS),
        _ => seen = live(env),
    });
    assert_eq!(met, 2);
    seen
}

fn assign(p: Place) -> impl FnOnce(&mut Module) -> Stmt {
    move |_| stmt(StmtKind::Assign(p, u32_(1)))
}

/// `g(inout x)`, `x` of the type `ty` gives.
fn inout(ty: impl FnOnce(&mut Module) -> CTy, x: impl FnOnce(CTy) -> Expr) -> impl FnOnce(&mut Module) -> Stmt {
    move |m| {
        let arg = Arg { mode: Mode::Inout, expr: x(ty(m)) };
        stmt(StmtKind::Expr(expr(Types::UNIT, ExprKind::Call { callee: Callee::Fn(FnId(0)), args: vec![arg] })))
    }
}

fn u32_ty(_: &mut Module) -> CTy {
    Types::U32
}

fn array(m: &mut Module) -> CTy {
    m.tys.intern(TyKind::Array(Types::U32, 4))
}

fn place(ty: CTy, p: &Place) -> Expr {
    match p {
        Place::Local(l) => expr(ty, ExprKind::Local(*l)),
        Place::Field(b, i) => expr(ty, ExprKind::Field { base: Box::new(place(ty, b)), index: *i }),
        _ => unreachable!("of locals and fields only"),
    }
}

fn all_but(gone: &[&str]) -> Vec<&'static str> {
    KEYS.into_iter().filter(|k| !gone.contains(k)).collect()
}

#[test]
fn a_write_ends_the_facts_of_its_root_or_its_field() {
    assert_eq!(past(vec![], assign(var(I))), all_but(&["i"]));
    // The root whole: the facts of its fields.
    assert_eq!(past(vec![], assign(var(P))), all_but(&["p.0", "p.1", "p.2.0"]));
    // A field: those through it, not those of another.
    assert_eq!(past(vec![], assign(field(var(P), 0))), all_but(&["p.0"]));
    assert_eq!(past(vec![], assign(field(var(P), 1))), all_but(&["p.1"]));
    // A `let` of a local again.
    assert_eq!(past(vec![], |_| stmt(StmtKind::Let(LocalId(I), u32_(2)))), all_but(&["i"]));
}

#[test]
fn a_write_through_an_index_ends_no_fact() {
    let index = |b: Place| Place::Index(Box::new(b), Box::new(local(Types::U32, I)), sp(), Bounds::Checked);
    // Of `p.2.1[i]`: not `p.2.0`, of the same first field.
    assert_eq!(past(vec![], assign(index(field(field(var(P), 2), 1)))), KEYS);
    assert_eq!(past(vec![], assign(index(var(XS)))), KEYS);
}

#[test]
fn an_inout_argument_ends_the_facts_of_what_it_writes() {
    assert_eq!(past(vec![], inout(u32_ty, |t| place(t, &var(I)))), all_but(&["i"]));
    assert_eq!(past(vec![], inout(u32_ty, |t| place(t, &field(var(P), 1)))), all_but(&["p.1"]));
    assert_eq!(past(vec![], inout(pair, |t| place(t, &var(P)))), all_but(&["p.0", "p.1", "p.2.0"]));
    // Of an array, its elements: no key, not `p.2.0` of the same first field.
    assert_eq!(past(vec![], inout(array, |t| place(t, &field(field(var(P), 2), 1)))), KEYS);
    // Of no place: all.
    let sum = |t| {
        expr(
            t,
            ExprKind::Binary {
                op: BinOp::Add,
                overflow: Overflow::Checked,
                lhs: Box::new(local(t, I)),
                rhs: Box::new(u32_(1)),
            },
        )
    };
    assert_eq!(past(vec![], inout(u32_ty, sum)), Vec::<&str>::new());
}

#[test]
fn a_write_through_an_alias_ends_the_facts_of_its_place() {
    let named = || vec![stmt(StmtKind::Alias(LocalId(A), var(P))), stmt(StmtKind::Alias(LocalId(B), field(var(P), 0)))];
    assert_eq!(past(named(), assign(var(B))), all_but(&["p.0"]));
    assert_eq!(past(named(), assign(field(var(A), 1))), all_but(&["p.1"]));
    assert_eq!(past(named(), assign(var(A))), all_but(&["p.0", "p.1", "p.2.0"]));
    assert_eq!(past(named(), inout(u32_ty, |t| place(t, &var(B)))), all_but(&["p.0"]));
}

#[test]
fn a_write_of_a_pick_ends_the_facts_of_each_alt() {
    let pick = Place::Pick { choice: Box::new(cond()), alts: vec![var(P), var(Q)] };
    assert_eq!(past(vec![], assign(field(pick, 0))), all_but(&["p.0", "q.0"]));
}

/// Of `make(arm, other)`, the keys of a fact past it, of `i` put before and
/// `j` put in `arm` (where it holds); `other`, another part, has none of `j`.
fn region(make: impl FnOnce(Vec<Stmt>, Vec<Stmt>) -> Stmt) -> Vec<&'static str> {
    let m = module(|_| vec![at(1), make(vec![at(3)], vec![at(4)]), at(2)], true);
    let (mut seen, mut met) = (Vec::new(), [0; 5]);
    walk_with(&m, m.fns[0].body.as_ref().unwrap(), &mut |env, n| {
        met[n as usize] += 1;
        match n {
            1 => put(env, &["i"]),
            3 => {
                put(env, &["j"]);
                assert_eq!(live(env), ["i", "j"]);
            }
            4 => assert_eq!(live(env), ["i"]),
            _ => seen = live(env),
        }
    });
    assert_eq!((met[1], met[2], met[3]), (1, 1, 1));
    seen
}

fn value_block(stmts: Vec<Stmt>, value: Expr) -> Expr {
    expr(value.ty, ExprKind::Block(Block { stmts, value: Some(Box::new(value)) }))
}

fn of_expr(kind: ExprKind) -> Stmt {
    stmt(StmtKind::Expr(expr(Types::UNIT, kind)))
}

#[test]
fn the_facts_put_in_a_part_not_always_evaluated_end_past_it() {
    let r = region(|a, b| stmt(StmtKind::If(cond(), block(a), block(b))));
    assert_eq!(r, ["i"]);
    let r = region(|a, b| of_expr(ExprKind::IfExpr { cond: Box::new(cond()), then: block(a), else_: block(b) }));
    assert_eq!(r, ["i"]);
    let arms = |a, b| vec![(0, block(a)), (1, block(b))];
    let r = region(|a, b| {
        of_expr(ExprKind::Switch { scrutinee: Box::new(local(Types::U32, I)), arms: arms(a, b), default: None })
    });
    assert_eq!(r, ["i"]);
    let r = region(|a, b| of_expr(ExprKind::Exits { arms: vec![block(a), block(b)] }));
    assert_eq!(r, ["i"]);
    let rhs = |a| Box::new(value_block(a, cond()));
    let r = region(|a, _| of_expr(ExprKind::Logic { op: LogicOp::And, lhs: Box::new(cond()), rhs: rhs(a) }));
    assert_eq!(r, ["i"]);
    // The condition of a `while`, then its body.
    let r = region(|a, b| stmt(StmtKind::While(value_block(a, cond()), block(b))));
    assert_eq!(r, ["i"]);
    let r = region(|a, _| {
        let body = block(a);
        stmt(StmtKind::ForRange { local: LocalId(K), lo: u32_(0), hi: u32_(4), body, inclusive: false })
    });
    assert_eq!(r, ["i"]);
    let r = region(|a, _| {
        let body = Block { stmts: a, value: Some(Box::new(u32_(0))) };
        of_expr(ExprKind::Build { var: LocalId(K), n: 4, body, call: false })
    });
    assert_eq!(r, ["i"]);
}

#[test]
fn the_facts_put_in_a_part_always_evaluated_hold_past_it() {
    // A block expression, and the condition of an `if`.
    assert_eq!(region(|a, _| stmt(StmtKind::Expr(value_block(a, u32_(0))))), ["i", "j"]);
    assert_eq!(region(|a, _| stmt(StmtKind::If(value_block(a, cond()), block(vec![]), block(vec![])))), ["i", "j"]);
}

/// The keys of a fact at the start of the body of the loop `make(body)`,
/// all put before it (at `1;`), checked at `3;` in `body`; `before`, the
/// statements before; `copy`: the walk is of a copy of the body, of loops
/// at other places than the scan met.
fn entry(before: Vec<Stmt>, make: impl FnOnce(Vec<Stmt>) -> Stmt, copy: bool) -> Vec<&'static str> {
    let m = module(|_| [before, vec![at(1), make(vec![at(3)])]].concat(), true);
    let walked = m.fns[0].body.clone().unwrap();
    let walked = if copy { &walked } else { m.fns[0].body.as_ref().unwrap() };
    let mut seen = Vec::new();
    let met = walk_with(&m, walked, &mut |env, n| match n {
        1 => put(env, &KEYS),
        _ => seen = live(env),
    });
    assert_eq!(met, 2);
    seen
}

fn for_(l: u32, mut stmts: Vec<Stmt>, more: Vec<Stmt>) -> Stmt {
    stmts.extend(more);
    let body = block(stmts);
    stmt(StmtKind::ForRange { local: LocalId(l), lo: u32_(0), hi: u32_(4), body, inclusive: false })
}

fn set(l: u32) -> Stmt {
    stmt(StmtKind::Assign(var(l), u32_(1)))
}

#[test]
fn the_entry_of_a_loop_ends_the_facts_of_what_it_writes() {
    let writes = || vec![set(I), stmt(StmtKind::Assign(field(var(P), 0), u32_(1)))];
    // Its variable too.
    assert_eq!(entry(vec![], |a| for_(K, a, writes()), false), ["j", "p.1", "p.2.0", "q.0", "t"]);
    assert_eq!(entry(vec![], |a| for_(K, a, vec![]), false), all_but(&["k"]));
    // Of a `while`, before its condition.
    let w = |a| stmt(StmtKind::While(value_block(a, cond()), block(vec![set(J)])));
    assert_eq!(entry(vec![], w, false), all_but(&["j"]));
    // What a loop in it writes.
    let nested = |a| for_(K, a, vec![for_(K2, vec![], vec![set(J)])]);
    assert_eq!(entry(vec![], nested, false), all_but(&["j", "k"]));
    // Of a `Build`.
    let build = |a: Vec<Stmt>| {
        let body = Block { stmts: [a, vec![set(J)]].concat(), value: Some(Box::new(u32_(0))) };
        of_expr(ExprKind::Build { var: LocalId(K2), n: 4, body, call: false })
    };
    assert_eq!(entry(vec![], build, false), all_but(&["j"]));
}

#[test]
fn the_let_of_a_local_of_one_let_is_not_a_write_of_a_loop() {
    // `t` of one `let`, in the loop: its facts are put past it.
    let lets = |l| vec![stmt(StmtKind::Let(LocalId(l), u32_(1)))];
    assert_eq!(entry(vec![], |a| for_(K, a, lets(T)), false), all_but(&["k"]));
    // `j` of two.
    assert_eq!(entry(lets(J), |a| for_(K, a, lets(J)), false), all_but(&["j", "k"]));
}

#[test]
fn a_loop_of_more_than_sixteen_writes_ends_all() {
    let writes = |n: u32| (U..U + n).map(set).collect::<Vec<_>>();
    assert_eq!(entry(vec![], |a| for_(K2, a, writes(16)), false), KEYS);
    assert_eq!(entry(vec![], |a| for_(K2, a, writes(17)), false), Vec::<&str>::new());
}

/// A write and a loop entry that ends all facts cannot revive a path.
/// The marker is undone along with the facts of the arm.
#[test]
fn writes_do_not_revive_a_contradictory_arm() {
    let m = module(
        |_| {
            let cmp = ExprKind::Cmp { op: CmpOp::Lt, lhs: Box::new(local(Types::U32, I)), rhs: Box::new(u32_(0)) };
            let lp = for_(K, vec![at(1)], (U..U + 17).map(set).collect());
            let arm = block(vec![set(I), lp, at(2)]);
            vec![stmt(StmtKind::If(expr(Types::BOOL, cmp), arm, block(vec![at(3)]))), at(4)]
        },
        true,
    );
    let mut seen = Vec::new();
    walk_with(&m, m.fns[0].body.as_ref().unwrap(), &mut |env, n| seen.push((n, env.runs())));
    assert_eq!(seen, [(1, false), (2, false), (3, true), (4, true)]);
}

#[test]
fn a_loop_the_scan_did_not_meet_ends_all() {
    assert_eq!(entry(vec![], |a| for_(K2, a, vec![]), true), Vec::<&str>::new());
}

#[test]
fn each_loop_ends_the_facts_of_its_own_writes() {
    // The facts put again past the first loop, of `i`: the second writes `j` only.
    let m = module(|_| vec![for_(K, vec![], vec![set(I)]), at(1), for_(K2, vec![at(3)], vec![set(J)])], true);
    let mut seen = Vec::new();
    walk_with(&m, m.fns[0].body.as_ref().unwrap(), &mut |env, n| match n {
        1 => put(env, &KEYS),
        _ => seen = live(env),
    });
    assert_eq!(seen, all_but(&["j"]));
}

#[test]
fn a_fact_a_write_ended_is_not_put_back() {
    // `i` put before the `if`, put again in its arm and then written there:
    // past the arm, the fact of before is put back, but ended.
    let arm = |write: bool| {
        let mut a = vec![at(5)];
        a.extend(write.then(|| set(I)));
        vec![at(1), stmt(StmtKind::If(cond(), block(a), block(vec![]))), at(2)]
    };
    for write in [false, true] {
        let m = module(|_| arm(write), true);
        let mut seen = None;
        walk_with(&m, m.fns[0].body.as_ref().unwrap(), &mut |env, n| match n {
            1 => put(env, &["i"]),
            5 => env.put(key("i"), Iv { lo: 0, hi: 3 }, None),
            _ => seen = Some(env.fact(&key("i"))),
        });
        assert_eq!(seen, Some((!write).then_some(IV)), "written in the arm: {write}");
    }
}

#[test]
fn a_body_not_of_the_normal_form_has_no_facts() {
    let m = module(|_| vec![at(1)], false);
    let mut seen = None;
    walk_with(&m, m.fns[0].body.as_ref().unwrap(), &mut |env, _| {
        put(env, &KEYS);
        seen = Some(live(env));
    });
    assert_eq!(seen, Some(vec![]));
}

/// The bounds of the indexes of the body of `m`'s function past the stage,
/// in order (each read by a `let`, which the stage does not drop).
fn staged(mut m: Module) -> Vec<Bounds> {
    crate::bounds::module(&mut m);
    let mut out = Vec::new();
    crate::walk::walk_block(m.fns[0].body.as_ref().unwrap(), &mut |e| {
        if let ExprKind::Index { bounds, .. } = e.kind {
            out.push(bounds);
        }
    });
    out
}

/// W8-20 U1-2 of the stage (A3, A1), on Core made by hand (its locals are
/// not set, so the verifier is not asked): under `if p.0 < 4`, `xs[p.0]` in
/// the body of a loop (a `for`, a `Build`) is proved; not of a write past
/// it in the body through an alias named outside the loop (`alias b = p.0`,
/// `b = 1`: the entry of the loop ends the fact). And a guard `if i >= 4 {
/// panic }` in the body of a `Build` does not hold past it (A1).
#[test]
fn the_entry_of_a_loop_ends_a_fact_its_alias_writes_and_a_build_its_own() {
    let looped = |write: bool, build: bool| {
        staged(module(
            |m| {
                let (t, xs) = (pair(m), m.tys.intern(TyKind::Array(Types::U32, 4)));
                let p0 = || expr(Types::U32, ExprKind::Field { base: Box::new(local(t, P)), index: 0 });
                let at =
                    ExprKind::Index { base: Box::new(local(xs, XS)), index: Box::new(p0()), bounds: Bounds::Checked };
                let mut body = vec![stmt(StmtKind::Let(LocalId(T), expr(Types::U32, at)))];
                if write {
                    body.push(stmt(StmtKind::Assign(var(B), u32_(1))));
                }
                let lp = match build {
                    true => {
                        let body = Block { stmts: body, value: Some(Box::new(u32_(0))) };
                        stmt(StmtKind::Expr(expr(xs, ExprKind::Build { var: LocalId(K2), n: 4, body, call: false })))
                    }
                    false => stmt(StmtKind::ForRange {
                        local: LocalId(K2),
                        lo: u32_(0),
                        hi: u32_(4),
                        body: block(body),
                        inclusive: false,
                    }),
                };
                let lt = ExprKind::Cmp { op: CmpOp::Lt, lhs: Box::new(p0()), rhs: Box::new(u32_(4)) };
                let guard = stmt(StmtKind::If(expr(Types::BOOL, lt), block(vec![lp]), block(vec![])));
                vec![stmt(StmtKind::Alias(LocalId(B), field(var(P), 0))), guard]
            },
            true,
        ))
    };
    for build in [false, true] {
        assert_eq!(looped(false, build), [Bounds::Known], "{build}");
        assert_eq!(looped(true, build), [Bounds::Checked], "{build}");
    }
    let guarded = |inside: bool| {
        staged(module(
            |m| {
                let xs = m.tys.intern(TyKind::Array(Types::U32, 4));
                let ge = ExprKind::Cmp { op: CmpOp::Ge, lhs: Box::new(local(Types::U32, I)), rhs: Box::new(u32_(4)) };
                let panic = ExprKind::Panic { msg: MsgId(0), origin: PanicOrigin::Panic, shown: Vec::new() };
                let guard = stmt(StmtKind::If(
                    expr(Types::BOOL, ge),
                    block(vec![stmt(StmtKind::Expr(expr(Types::U32, panic)))]),
                    block(vec![]),
                ));
                let body =
                    Block { stmts: if inside { vec![guard.clone()] } else { vec![] }, value: Some(Box::new(u32_(0))) };
                let build =
                    stmt(StmtKind::Expr(expr(xs, ExprKind::Build { var: LocalId(K2), n: 4, body, call: false })));
                let at = ExprKind::Index {
                    base: Box::new(local(xs, XS)),
                    index: Box::new(local(Types::U32, I)),
                    bounds: Bounds::Checked,
                };
                let read = stmt(StmtKind::Let(LocalId(T), expr(Types::U32, at)));
                if inside { vec![build, read] } else { vec![guard, build, read] }
            },
            true,
        ))
    };
    assert_eq!((guarded(false), guarded(true)), (vec![Bounds::Known], vec![Bounds::Checked]));
}

/// U2/f2: the key of a length is not that of the value of its root of the
/// same local and no fields, either way (a key of a place is of a value).
#[test]
fn a_length_is_not_the_value_of_its_root() {
    let m = module(|_| vec![at(1)], true);
    let len = Key::len(LocalId(T));
    let met = walk_with(&m, m.fns[0].body.as_ref().unwrap(), &mut |env, _| {
        env.put(len.clone(), Iv { lo: 2, hi: 2 }, None);
        assert!(live(env).is_empty());
        put(env, &["t"]);
        assert_eq!((live(env), env.fact(&len)), (vec!["t"], Some(Iv { lo: 2, hi: 2 })));
    });
    assert_eq!(met, 1);
}

/// Under `if i < 4`, the value of `i = xs[i]` still sees the fact. The
/// following statement cannot use it (V-25).
#[test]
fn the_fact_of_the_target_holds_until_the_write() {
    let mut m = module(
        |m| {
            let xs = array(m);
            let i = || Box::new(local(Types::U32, I));
            let read = || {
                expr(Types::U32, ExprKind::Index { base: Box::new(local(xs, XS)), index: i(), bounds: Bounds::Checked })
            };
            let lt = ExprKind::Cmp { op: CmpOp::Lt, lhs: i(), rhs: Box::new(u32_(4)) };
            let set = stmt(StmtKind::Assign(var(I), read()));
            let after = stmt(StmtKind::Let(LocalId(T), read()));
            vec![stmt(StmtKind::If(expr(Types::BOOL, lt), block(vec![set, after]), block(vec![])))]
        },
        true,
    );
    let f = &mut m.fns[0];
    f.params.push(Param { local: LocalId(I), mode: Mode::Inout, ty: Types::U32 });
    f.params.push(Param { local: LocalId(XS), mode: Mode::Borrow, ty: f.locals[XS as usize].ty });
    m.writes = crate::writes::module(&m);
    assert_eq!(staged(m.clone()), [Bounds::Known, Bounds::Checked]);
    crate::bounds::module(&mut m);
    crate::verify::verify_form(&m, m.form).unwrap();
    super::bounds_tests::each_index(&mut m, &mut |b| *b = Bounds::Known);
    assert_eq!(crate::verify::verify_form(&m, m.form).unwrap_err().rule, crate::Rule::V25);
}
