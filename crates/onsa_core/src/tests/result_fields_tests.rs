//! W8-07 U6: the local of the result made field by field
//! (`ResultBy::Fields`, D-03), in a Core made by hand: V-04 and V-11 take it
//! defined and live at the entry, and V-14 rejects each mismatch of the
//! record and the body alone.

use onsa_diag::{FileId, Span};

use crate::ir::*;
use crate::{Rule, verify};

fn sp() -> Span {
    Span::new(FileId(0), 0, 0)
}

fn st(kind: StmtKind) -> Stmt {
    Stmt { span: sp(), kind }
}

fn u32_(n: i128) -> Expr {
    Expr::new(Types::U32, sp(), ExprKind::Lit(Lit::Int(n)))
}

/// The local of the result of `g`, and another of its type.
const S: LocalId = LocalId(0);
const T: LocalId = LocalId(1);

/// `s.k = n`.
fn write(k: u32, n: i128) -> Stmt {
    st(StmtKind::Assign(Place::Field(Box::new(Place::Local(S)), k), u32_(n)))
}

/// The module of `g() -> S sret` of `stmts` and the value `move s`, its
/// result `s` made field by field; `S { a: U32, b: U32 }` is not Copy (as
/// the state of a flow), so V-11 follows `s`.
fn module(stmts: Vec<Stmt>) -> Module {
    let mut m = Module::default();
    let fields = vec![("a".into(), Types::U32), ("b".into(), Types::U32)];
    m.types.push(TypeDef { name: "S".into(), kind: TypeDefKind::Struct { fields } });
    m.facts.declare(TypeId(0), false);
    let s = m.tys.intern(TyKind::Struct(TypeId(0)));
    let value = Expr::new(s, sp(), ExprKind::Move(Place::Local(S)));
    m.fns.push(FnDef {
        env: 0,
        wrapper: false,
        name: "g".into(),
        params: Vec::new(),
        ret: s,
        sret: true,
        rt: false,
        locals: vec![Local::value("s", s), Local::value("t", s)],
        body: Some(Block { stmts, value: Some(Box::new(value)) }),
        span: sp(),
        fp_relaxed: false,
        test: None,
        decl: None,
        hoisted: Vec::new(),
        ret_local: Some(ResultLocal { local: S, by: ResultBy::Fields }),
        reuse: None,
        homes: Vec::new(),
        no_fill: Vec::new(),
    });
    m.fill_all_facts();
    m
}

/// `m` is rejected by V-14 with `message`.
fn rejected(m: &Module, message: &str) {
    let err = verify(m).expect_err(message);
    assert!(err.message.contains(message) && err.rule == Rule::V14, "{err}");
}

/// V-04 and V-11: `s` is defined and live at the entry, so its fields are
/// written with no `let`, and it is moved out whole; a function of no
/// fields written too (V-14 does not count the writes, V-17 does).
#[test]
fn the_local_of_the_result_made_by_field_is_defined_and_live_at_the_entry() {
    verify(&module(vec![write(0, 1), write(1, 2)])).expect("made field by field");
    verify(&module(Vec::new())).expect("no field written");
}

/// V-14: each mismatch alone: made field by field in a function of a
/// declaration, or with a `let`, or another value returned; a record of a
/// `let` of a body of none; of none, a body that names it.
#[test]
fn v14_rejects_a_record_the_body_does_not_match() {
    let fields = || vec![write(0, 1), write(1, 2)];
    let mut declared = module(fields());
    declared.fns[0].decl = Some(onsa_sema::DefId(0));
    rejected(&declared, "the local 0 of the result is made field by field in a function lowering does not make");
    let s = declared.fns[0].ret;
    let lit = Expr::new(s, sp(), ExprKind::Struct { ty: TypeId(0), fields: vec![(0, u32_(1)), (1, u32_(2))] });
    rejected(
        &module(vec![st(StmtKind::Let(S, lit.clone()))]),
        "the local 0 of the result is made field by field, and by a `let`",
    );
    let mut other = module(vec![st(StmtKind::Let(T, lit))]);
    other.fns[0].body.as_mut().unwrap().value = Some(Box::new(Expr::new(s, sp(), ExprKind::Move(Place::Local(T)))));
    rejected(&other, "the local 0 of the result is built (NRVO), and a value returned is another");
    let mut no_let = module(fields());
    no_let.fns[0].ret_local = Some(ResultLocal { local: S, by: ResultBy::Let });
    rejected(&no_let, "the local 0 of the result is made by a `let` the body does not have");
    let mut named = module(fields());
    named.fns[0].ret_local = Some(ResultLocal { local: S, by: ResultBy::Unnamed });
    rejected(&named, "the local 0 of the result is named by the body, and made by none");
}

/// `lower::result` records the `init` of a flow, a member a flow generates
/// though it has a declaration, as made field by field (no `let` of `s`).
#[test]
fn the_init_of_a_flow_makes_its_result_by_field() {
    let m = crate::tests::core("pub flow acc(x: F32 at sample) -> F32 at sample {\n  let y = x + prev~(^y)\n  y\n}\n");
    let init = m.fns.iter().find(|f| f.name == "t.acc.init").expect("the `init` of `acc`");
    assert_eq!((init.ret_local.map(|r| r.by), init.decl.is_some()), (Some(ResultBy::Fields), true));
    assert!(!crate::dump_item(&m, "t.acc.init").contains("zeroed"), "{}", crate::dump_item(&m, "t.acc.init"));
}
