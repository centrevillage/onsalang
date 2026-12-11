//! W8-06 U5f2 (R-572): V-21 writes the place of a `Move` that is a `move`
//! argument of a call once the call has evaluated all its arguments, as it
//! does those of its `inout` ones (§7: a binding derived from the place is
//! lost after the call). The Core of a source (`consume(move w, bb.len())`
//! with `bb` a borrowed binding of `w`) is accepted; made by hand from it,
//! a `Move` of an argument of a call in the argument (`pass(move w)`), and
//! a use of `bb` after the call, are rejected.
//!
//! W8-06 U8/f: of the Core not normalized, a `move` argument that takes a
//! field out is a block (`move { drop w.1; move w.0 }`): the `Move` at its
//! end is the call's too, its statements write where they are.

use super::{core, core_unnormalized};
use crate::ir::*;
use crate::verify::{Form, verify_form};
use crate::walk::{ChildMut, expr_children_mut, stmt_children_mut};
use crate::{Rule, dump_item};

const SRC: &str = "pub struct W {
  buf: Buf[F32],
  n: U32,
}
pub fn consume(move w: W, k: U32) uses {Alloc} {}
pub fn pass(move w: W) -> W uses {Alloc} {
  w
}
pub fn f(move w: W) uses {Alloc} {
  match w {
    W { buf: bb, n: _ } => {
      consume(move w, bb.len())
    },
  }
}
";

const LOST: &str = "used after a place it names was written not through it";

fn fn_id(m: &Module, name: &str) -> FnId {
    FnId(m.fns.iter().position(|f| f.name == name).unwrap_or_else(|| panic!("{name}")) as u32)
}

/// Each block of `b`, `b` first, given to `f`.
fn blocks(b: &mut Block, f: &mut dyn FnMut(&mut Block)) {
    f(b);
    for s in &mut b.stmts {
        stmt_children_mut(s, &mut |c| child(c, &mut *f));
    }
    if let Some(v) = b.value.as_deref_mut() {
        expr_children_mut(v, &mut |c| child(c, &mut *f));
    }
}

fn child(c: ChildMut<'_>, f: &mut dyn FnMut(&mut Block)) {
    match c {
        ChildMut::Expr(x, ..) => expr_children_mut(x, &mut |c| child(c, &mut *f)),
        ChildMut::Block(b, ..) => blocks(b, f),
        ChildMut::Place(..) => {}
    }
}

/// `t.f` of [`SRC`], with `edit` given the block of the statement of the
/// call of `consume`, its position and the id of `pass`.
fn edited(edit: &dyn Fn(&mut Block, usize, FnId)) -> Module {
    let mut m = core(SRC);
    let (consume, pass, f) = (fn_id(&m, "t.consume"), fn_id(&m, "t.pass"), fn_id(&m, "t.f"));
    let mut body = m.fns[f.0 as usize].body.take().expect("a body");
    let mut found = 0;
    blocks(&mut body, &mut |b| {
        let at = b.stmts.iter().position(|s| {
            matches!(&s.kind, StmtKind::Expr(Expr { kind: ExprKind::Call { callee: Callee::Fn(g), .. }, .. }) if *g == consume)
        });
        if let Some(k) = at {
            edit(b, k, pass);
            found += 1;
        }
    });
    assert_eq!(found, 1, "the call of `consume`");
    m.fns[f.0 as usize].body = Some(body);
    m
}

fn call_args(s: &mut Stmt) -> &mut Vec<Arg> {
    match &mut s.kind {
        StmtKind::Expr(Expr { kind: ExprKind::Call { args, .. }, .. }) => args,
        _ => unreachable!("the call of `consume`"),
    }
}

/// The source's Core keeps the `Move` before the read of `bb` in the
/// call, and is accepted (the lowering verified it).
#[test]
fn v21_writes_a_move_argument_at_the_call() {
    let m = core(SRC);
    let d = dump_item(&m, "t.f");
    assert!(d.contains("t.consume(move move w, len(span(bb)))"), "{d}");
    verify_form(&m, Form::Normal).expect("accepted");
}

/// Of a `Move` that is an argument of a call in an argument, the inner
/// call writes its place, before the read of `bb` in the outer one.
#[test]
fn v21_rejects_a_use_after_an_inner_call_that_takes_the_place() {
    let m = edited(&|b, k, pass| {
        let arg = &mut call_args(&mut b.stmts[k])[0];
        let unit = Expr::new(Types::UNIT, arg.expr.span, ExprKind::Lit(Lit::Unit));
        let moved = std::mem::replace(&mut arg.expr, unit);
        let (ty, span) = (moved.ty, moved.span);
        let inner = ExprKind::Call { callee: Callee::Fn(pass), args: vec![Arg { mode: Mode::Move, expr: moved }] };
        arg.expr = Expr::new(ty, span, inner);
    });
    let err = verify_form(&m, Form::Lowered).expect_err("rejected");
    assert!(err.rule == Rule::V21 && err.message.contains(LOST), "{err}");
}

/// After the call, the place its `move` argument took is written.
#[test]
fn v21_rejects_a_use_after_the_call() {
    let m = edited(&|b, k, _| {
        let read = call_args(&mut b.stmts[k])[1].expr.clone();
        b.stmts.insert(k + 1, Stmt { span: read.span, kind: StmtKind::Expr(read) });
    });
    let err = verify_form(&m, Form::Lowered).expect_err("rejected");
    assert!(err.rule == Rule::V21 && err.message.contains(LOST), "{err}");
}

const TAKEN: &str = "pub struct W2 {
  a: Buf[F32],
  b: Buf[F32],
}
pub fn consume_b(move b: Buf[F32], k: U32) -> U32 uses {Alloc} {
  k
}
pub fn g(move w: W2) -> U32 uses {Alloc} {
  match w {
    W2 { a: aa, b: _ } => consume_b(move w.a, aa.len()),
  }
}
";

/// Of the Core not normalized, the `Move` at the end of the block of a
/// `move` argument is written by the call, after the read of `aa` (of
/// `w.0`) in the later argument: accepted (the lowering verified it).
#[test]
fn v21_writes_the_move_at_the_end_of_a_block_argument_at_the_call() {
    let m = core_unnormalized(TAKEN);
    let d = dump_item(&m, "t.g");
    assert!(d.contains("drop w.1\n      move w.0\n    }, len(span(aa)))"), "{d}");
    verify_form(&m, Form::Lowered).expect("accepted");
}

/// A statement of that block writes where it is: of `aa` named `w.1`, the
/// `drop w.1` in the block is before its read in the later argument.
#[test]
fn v21_rejects_a_use_after_a_statement_of_a_block_argument() {
    let mut m = core_unnormalized(TAKEN);
    let g = fn_id(&m, "t.g");
    let mut body = m.fns[g.0 as usize].body.take().expect("a body");
    let mut found = 0;
    blocks(&mut body, &mut |b| {
        for s in &mut b.stmts {
            if let StmtKind::Alias(_, Place::Field(_, i)) = &mut s.kind {
                *i = 1;
                found += 1;
            }
        }
    });
    assert_eq!(found, 1, "the alias `aa = w.0`");
    m.fns[g.0 as usize].body = Some(body);
    let err = verify_form(&m, Form::Lowered).expect_err("rejected");
    assert!(err.rule == Rule::V21 && err.message.contains(LOST), "{err}");
}

const TAKEN_LET: &str = "pub struct W2 {
  a: Buf[F32],
  b: Buf[F32],
}
pub fn consume_b(move b: Buf[F32], k: U32) -> U32 uses {Alloc} {
  k
}
pub fn g(move w: W2) -> U32 uses {Alloc} {
  match w {
    W2 { a: aa, b: _ } => {
      let r = consume_b(move w.a, aa.len())
      r + 1
    },
  }
}
";

/// W8-06 U9g/t: of the Core not normalized, the `Move` at the end of the
/// block of a `move` argument (`move { drop w.1; move w.0 }`) is written by
/// the call, not where it stands: a read of `aa` (of `w.0`) after the call
/// is rejected, as one after the call of a direct `move w.a` is
/// ([`v21_rejects_a_use_after_the_call`]). The Core is accepted as it is,
/// and with the later argument copied as a statement after the call
/// (reading `aa` once the call has taken `w.0`) it is rejected.
#[test]
fn v21_rejects_a_use_after_the_call_of_the_move_at_the_end_of_a_block_argument() {
    let mut m = core_unnormalized(TAKEN_LET);
    let d = dump_item(&m, "t.g");
    assert!(d.contains("drop w.1\n      move w.0\n    }, len(span(aa)))"), "{d}");
    verify_form(&m, Form::Lowered).expect("accepted as it is");
    let (g, consume_b) = (fn_id(&m, "t.g"), fn_id(&m, "t.consume_b"));
    let mut body = m.fns[g.0 as usize].body.take().expect("a body");
    let mut found = 0;
    blocks(&mut body, &mut |b| {
        let call = |s: &Stmt| match &s.kind {
            StmtKind::Let(_, e) | StmtKind::Expr(e) => match &e.kind {
                ExprKind::Call { callee: Callee::Fn(f), args } if *f == consume_b => Some(args[1].expr.clone()),
                _ => None,
            },
            _ => None,
        };
        if let Some((k, read)) = b.stmts.iter().enumerate().find_map(|(k, s)| call(s).map(|r| (k, r))) {
            b.stmts.insert(k + 1, Stmt { span: read.span, kind: StmtKind::Expr(read) });
            found += 1;
        }
    });
    assert_eq!(found, 1, "the call of `consume_b`");
    m.fns[g.0 as usize].body = Some(body);
    let err = verify_form(&m, Form::Lowered).expect_err("rejected");
    assert!(err.rule == Rule::V21 && err.message.contains(LOST), "{err}");
}
