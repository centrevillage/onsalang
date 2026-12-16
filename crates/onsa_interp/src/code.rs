//! Flat instructions borrow a function's Core and are cached on first use.
//! Initializer expressions have local code. Translation preserves §3.5 order.
//! Execution charges calls and steps under §12.5 and records the calls a
//! failure leaves. Both walks keep pending work off the Rust call stack.
mod run;
mod translate;

use crate::place::{ArgVal as A, Frame};
use crate::{Interp, R, Value};
use onsa_core::{Block, Bounds, Expr, ExprKind as E, FnId, LocalId, Place, Stmt, StmtKind as S};
use onsa_diag::Span;

#[derive(Clone, Copy)]
pub(super) struct Loop {
    pub(super) next: usize,
    pub(super) end: usize,
}

#[derive(Clone, Copy)]
pub(super) enum Source {
    Stack,
    Leaf,
}

#[derive(Clone, Copy)]
pub(super) enum Operands {
    Stack,
    RightLeaf,
    BothLeaves,
}

pub(super) enum Op<'m> {
    Unit,
    Pop,
    End,
    Return,
    Leaf(&'m Expr),
    Unset(&'m Expr),
    Apply(&'m Expr),
    Two(&'m Expr, Operands),
    Let(LocalId),
    Set(LocalId, Span),
    Alias(LocalId),
    Addr(LocalId, Span),
    Constant(onsa_core::ConstId),
    Field(u32, Span),
    Payload(u32, u32, Span),
    Index(Bounds, Span, &'m Expr, Source),
    Pick(&'m Place, Span, Vec<usize>),
    Temporary(&'m Expr),
    Read(&'m Expr),
    Write(Span, bool),
    Discard(Span),
    Tag(&'m Expr),
    Sequence(Span),
    Unless(usize, Span),
    Jump(usize),
    Logic(&'m Expr, usize),
    Switch(&'m Expr, Vec<usize>, usize),
    While(Loop, Span),
    For(&'m Stmt, Loop),
    Next(usize, Span),
    JumpLoop(bool, u32),
    Exits(usize),
    Fallthrough(&'m Expr),
    Leave,
    Build(&'m Expr, usize),
    Append(usize),
    CheckDrop(&'m Stmt, usize),
    Drop(&'m Stmt, bool, usize),
    Finish(&'m Place, bool),
    Callable(Span),
    Call(Option<FnId>, usize, Span),
    Prim(&'m Expr),
    Pack(&'m Expr, usize),
    Show(&'m Expr),
    Panic(&'m Expr),
}
