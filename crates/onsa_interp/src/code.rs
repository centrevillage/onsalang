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
    End,
    Rendered(usize),
    Return,
    JumpLoop(bool, u32),
    Leave,
    Show(&'m Expr),
    Panic(&'m Expr),
    Value(ValueOp<'m>),
    Place(PlaceOp<'m>),
    Branch(BranchOp<'m>),
    Construct(ConstructOp<'m>),
    Invoke(InvokeOp<'m>),
}

pub(super) enum ValueOp<'m> {
    Unit,
    Pop,
    Leaf(&'m Expr),
    Unset(&'m Expr),
    Apply(&'m Expr),
    Two(&'m Expr, Operands),
}

pub(super) enum PlaceOp<'m> {
    Let(LocalId),
    Set(LocalId, Span),
    Alias(LocalId),
    Addr(LocalId, Span),
    Constant(onsa_core::ConstId),
    Replica(onsa_core::ConstId),
    Field(u32, Span),
    RefOf,
    Payload(u32, u32, Span),
    Index(Bounds, Span, &'m Expr, Source),
    Pick(&'m Place, Span, Vec<usize>),
    Temporary(&'m Expr),
    Read(&'m Expr),
    Write(Span, bool),
    Discard(Span),
    Tag(&'m Expr),
    Sequence(Span),
}

pub(super) enum BranchOp<'m> {
    Unless(usize, Span),
    Jump(usize),
    Logic(&'m Expr, usize),
    Switch(&'m Expr, Vec<usize>, usize),
    While(Loop, Span),
    For(&'m Stmt, Loop),
    Next(usize, Span),
    Exits(usize),
    Fallthrough(&'m Expr),
}

pub(super) enum ConstructOp<'m> {
    Build(&'m Expr, usize),
    Append(usize),
    CheckDrop(&'m Stmt, usize),
    Finish(&'m Place, bool),
    Pack(&'m Expr, usize),
}

pub(super) enum InvokeOp<'m> {
    Drop(&'m Stmt, bool, usize),
    Callable(Span),
    Call(Option<FnId>, usize, Span),
    Prim(&'m Expr),
    Check(&'m Expr),
}
