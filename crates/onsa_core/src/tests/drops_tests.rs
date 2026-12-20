//! W8-04 U2: the nodes `Move`, `Dup` and `Drop`, the kind of drop of each
//! type (`TyFacts::drop`), the generated `__drop.<T>` (made of the type of
//! each `move` parameter, which the end of the body drops, U4-1), and V-12
//! broken alone in a Core made by hand; V-06 of a `Drop` (U4-1).

use crate::ir::*;
use crate::layout::DropKind;
use crate::{Rule, verify};

const SRC: &str = "pub struct H {\n  b: Buf[F32],\n  n: U32,\n}\n\
pub struct Two {\n  n: U32,\n  h: H,\n  c: Buf[I32],\n}\n\
pub struct W[T: ?Dup] {\n  x: T,\n}\n\
pub enum E {\n  Nil,\n  One(U32, H),\n  Raw(Buf[F32]),\n}\n\
pub fn take(move t: Two, move p: (U32, Buf[F32]), move e: E, move xs: [H; 2], move o: Option[H], \
move w: W[Buf[F32]], move b: Buf[F32], move k: U32, move wu: W[U32], s: Span[F32]) -> U32 uses {Alloc} {\n  0\n}\n";

fn module() -> &'static Module {
    use std::sync::OnceLock;
    static M: OnceLock<Module> = OnceLock::new();
    M.get_or_init(|| super::core(SRC))
}

/// The Core of the function `name`, its lines trimmed and joined by `; `.
fn body(name: &str) -> String {
    let d = crate::dump::dump_item(module(), name);
    assert!(!d.is_empty(), "no function {name}:\n{}", crate::dump::dump(module()));
    d.lines().skip(1).map(str::trim).filter(|l| !l.is_empty() && *l != "}").collect::<Vec<_>>().join("; ")
}

fn sp() -> onsa_diag::Span {
    onsa_diag::Span::new(onsa_diag::FileId(0), 0, 0)
}

fn fn_id(m: &Module, name: &str) -> FnId {
    FnId(m.fns.iter().position(|f| f.name == name).unwrap_or_else(|| panic!("no {name}")) as u32)
}

/// `TyFacts::drop`: a `Buf` is freed; a Copy type, a view and a type of
/// parts not to drop (`W[U32]`) have nothing to drop; an aggregate with a
/// part to drop (a struct, a tuple, an array, an enum by a variant, an
/// instance of a generic by its argument) is dropped by its parts.
#[test]
fn the_kind_of_drop_of_a_type_is_of_its_parts() {
    let m = module();
    let f = m.fn_(fn_id(m, "t.take"));
    let kinds: Vec<DropKind> = f.params.iter().map(|p| m.facts(p.ty).drop).collect();
    use DropKind::{Free, None, Parts};
    assert_eq!(kinds, [Parts, Parts, Parts, Parts, Parts, Parts, Free, None, None, None], "t p e xs o w b k wu s");
}

/// `__drop.<T>(move x: T)`: of a struct and a tuple, a `Drop` of each field
/// to drop in the order of the declaration (a `Buf` freed, a part of parts
/// by its own `__drop`), the others left; of an array, each element in a
/// `for`; of an enum, the payloads to drop in the arm of their variant.
#[test]
fn a_drop_of_parts_drops_each_part_to_drop_by_its_kind() {
    assert_eq!(body("__drop.N3_t.H"), "drop x.0");
    assert_eq!(body("__drop.N5_t.Two"), "drop x.1 via __drop.N3_t.H; drop x.2");
    assert_eq!(body("__drop.T2_U32_Buf_F32"), "drop x.1");
    assert_eq!(body("__drop.A2_N3_t.H"), "for i in 0:U32..2:U32 {; drop x[known i] via __drop.N3_t.H");
    assert_eq!(
        body("__drop.N3_t.E"),
        "switch x {; Nil => {; One => {; drop payload(x, One, 1) via __drop.N3_t.H; Raw => {; drop payload(x, Raw, 0)"
    );
    assert!(
        body("__drop.N23_std.core.Option__N3_t.H").contains("Some => {; drop payload(x, Some, 0) via __drop.N3_t.H")
    );
    assert_eq!(body("__drop.N12_t.W__Buf_F32"), "drop x.0");
    // One function of each type, taken by `move`, of `()`, made by the
    // lowering, no rt function (it frees, V-06).
    let m = module();
    let drops: Vec<&FnDef> = m.fns.iter().filter(|f| f.name.starts_with("__drop.")).collect();
    assert_eq!(drops.len(), 7, "{:?}", drops.iter().map(|f| &f.name).collect::<Vec<_>>());
    for f in drops {
        let one = matches!(&f.params[..], [p] if p.mode == Mode::Move && m.facts(p.ty).drop == DropKind::Parts);
        assert!(one && f.ret == Types::UNIT && f.decl.is_none() && !f.rt, "{}", f.name);
    }
}

/// `m` with the function `g` of the parameters `params` (each `move`) and
/// the statements `stmts`.
fn with_g(mut m: Module, params: &[CTy], stmts: Vec<Stmt>) -> Module {
    let at = sp();
    let locals = params.iter().enumerate().map(|(i, &t)| Local::value(format!("p{i}"), t)).collect();
    let params = params.iter().enumerate().map(|(i, &ty)| Param { local: LocalId(i as u32), mode: Mode::Move, ty });
    m.fns.push(FnDef {
        env: 0,
        wrapper: false,
        name: "g".into(),
        params: params.collect(),
        ret: Types::UNIT,
        sret: false,
        rt: false,
        locals,
        body: Some(Block { stmts, value: None }),
        span: at,
        fp_relaxed: false,
        test: None,
        decl: None,
        hoisted: Vec::new(),
        ret_local: None,
        reuse: None,
        homes: Vec::new(),
        no_fill: Vec::new(),
    });
    m
}

fn drop_(l: u32, via: Option<FnId>) -> Stmt {
    let place = Place::Local(LocalId(l));
    Stmt { span: sp(), kind: StmtKind::Drop { place, when: DropWhen::Sure, via } }
}

fn let_(l: u32, ty: CTy, kind: ExprKind) -> Stmt {
    let e = Expr::new(ty, sp(), kind);
    Stmt { span: sp(), kind: StmtKind::Let(LocalId(l), e) }
}

/// V-12, each broken alone: a drop of a type of no kind of drop, a drop of
/// parts with no `__drop` or with one of another type, a drop of a leaf
/// with a `__drop`, a `move` of a Copy value, a `dup` of a type of no
/// `RefCount` (Copy, or a `Buf`). The same drops and moves of their kinds pass.
#[test]
fn a_drop_or_a_move_not_of_the_kind_of_its_type_is_rejected() {
    let m = module().clone();
    let take = m.fn_(fn_id(&m, "t.take"));
    let ty = |i: usize| take.params[i].ty;
    let (h, buf, k) = (m.fn_(fn_id(&m, "__drop.N3_t.H")).params[0].ty, ty(6), ty(7));
    let (via_h, via_two) = (Some(fn_id(&m, "__drop.N3_t.H")), Some(fn_id(&m, "__drop.N5_t.Two")));
    let moved = |l: u32| ExprKind::Move(Place::Local(LocalId(l)));
    let duped = |l: u32| ExprKind::Dup(Place::Local(LocalId(l)));
    let params = [h, buf, k, h, buf, k];
    // Of locals dropped first, a `let` again of a value moved from one live,
    // dropped at the end (V-11, which leaves none live there).
    let ok = vec![drop_(0, via_h), drop_(1, None), let_(0, h, moved(3)), let_(1, buf, moved(4))];
    let ok = [ok, vec![drop_(0, via_h), drop_(1, None)]].concat();
    assert_eq!(verify(&with_g(m.clone(), &params, ok)), Ok(()));
    let cases: [(Vec<Stmt>, &str); 7] = [
        (vec![drop_(2, None)], "a drop of `U32`, of no kind of drop"),
        (vec![drop_(0, None)], "a drop of `t.H`, of parts, with no `__drop`"),
        (vec![drop_(0, via_two)], "a drop of `t.H`, of parts, by a function that drops no value of it"),
        (vec![drop_(1, via_h)], "a drop of `Buf[F32]`, of a leaf, with a `__drop`"),
        (vec![let_(5, k, moved(2))], "a `move` of `U32`, which is Copy"),
        (vec![let_(5, k, duped(2))], "a `dup` of `U32`, of no `RefCount` type"),
        (vec![let_(4, buf, duped(1))], "a `dup` of `Buf[F32]`, of no `RefCount` type"),
    ];
    for (stmts, message) in cases {
        let err = verify(&with_g(m.clone(), &params, stmts)).expect_err(message);
        assert!(err.rule == Rule::V12 && err.message == message && err.span.is_some(), "{err}");
    }
    // A `move` is of the type of its place (V-01).
    let err = verify(&with_g(m, &params, vec![let_(4, buf, moved(0))])).expect_err("type");
    assert!(err.rule == Rule::V01 && err.message.contains("move: type mismatch"), "{err}");
}

/// V-06: an rt function has no `Drop` (it frees, §12.2); the same
/// function not rt passes.
#[test]
fn an_rt_function_drops_nothing() {
    let m = module().clone();
    let buf = m.fn_(fn_id(&m, "t.take")).params[6].ty;
    let mut m = with_g(m, &[buf], vec![drop_(0, None)]);
    assert_eq!(verify(&m), Ok(()));
    m.fns.last_mut().expect("g").rt = true;
    let err = verify(&m).expect_err("an rt drop");
    assert!(err.rule == Rule::V06 && err.message == "rt function drops a value", "{err}");
}

/// The dump of the nodes (`move p`, `drop p via f`, `drop if_live p`), what
/// they do (a `Move` takes a value, no effect to order, but neither pure
/// nor repeatable; a `Drop` acts), and
/// a call of a value moved stays one tree in the normal form, as verified.
#[test]
fn a_move_is_a_read_of_no_effect_and_a_drop_acts() {
    let m = module().clone();
    let (h, buf) = (m.fn_(fn_id(&m, "__drop.N3_t.H")).params[0].ty, m.fn_(fn_id(&m, "t.take")).params[6].ty);
    let via_h = fn_id(&m, "__drop.N3_t.H");
    let moved = Expr::new(h, sp(), ExprKind::Move(Place::Local(LocalId(0))));
    let call = ExprKind::Call { callee: Callee::Fn(via_h), args: vec![Arg { mode: Mode::Move, expr: moved.clone() }] };
    let if_live = StmtKind::Drop { place: Place::Local(LocalId(1)), when: DropWhen::IfLive, via: None };
    let stmts = vec![
        Stmt { span: sp(), kind: StmtKind::Expr(Expr::new(Types::UNIT, sp(), call)) },
        Stmt { span: sp(), kind: if_live },
        drop_(2, Some(via_h)),
    ];
    let m = with_g(m, &[h, buf, h], stmts);
    assert_eq!(crate::verify::with_item(&m).map_err(|e| e.0), Ok(()));
    let g = m.fns.last().expect("g");
    let (body, locals) = super::normalized_body(&m, g).expect("normalized");
    assert!(locals.is_empty());
    let mut normal = m.clone();
    normal.fns.last_mut().expect("g").body = body;
    assert_eq!(crate::verify::with_item(&normal).map_err(|e| e.0), Ok(()));
    let text = crate::dump::dump_item(&normal, "g");
    // The mode of the argument, then the node.
    let want = "  __drop.N3_t.H(move move p0)\n  drop if_live p1\n  drop p2 via __drop.N3_t.H\n";
    assert!(text.contains(want), "{text}");
    assert_eq!(crate::effects::own(&moved, &m.tys), crate::effects::Own::Pure);
    // Not to be dropped nor evaluated twice (`effects::takes`, W8-04 U3-0).
    assert!(!crate::effects::pure(&moved, &m.tys) && !crate::effects::repeatable(&moved, &m.tys));
    let s = &g.body.as_ref().expect("body").stmts;
    assert_eq!(crate::effects::stmt(&s[2]), crate::effects::Own::Effect);
}
