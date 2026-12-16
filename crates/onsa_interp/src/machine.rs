//! Evaluation on a stack of pending tasks. Only a mark can catch a signal.
mod expr;
mod place;
mod stmt;

use onsa_core::{Block, Expr, FnId, Stmt};
use onsa_diag::Span;

use crate::calls::out_of_call;
use crate::place::{ArgVal, Frame};
use crate::{Interp, R, Signal, Value, internal};
use expr::Building;
use place::{Pending, Use};
use stmt::{Cont, Next};

enum Task<'m> {
    Block(&'m Block, usize),
    Cont(Cont<'m>),
    Mark(Mark<'m>),
}

enum Mark<'m> {
    Entry(Option<FnId>),
    Call { base: usize, frames: usize, g: FnId, site: Span, counted: bool },
    Loop(usize, Next<'m>),
    Exits(usize, &'m Expr),
    Build(usize, Box<Building<'m>>),
}

enum Operand {
    Val(Value),
    Place(crate::place::PlaceRef),
    Shown(String),
}

struct Machine<'i, 'm> {
    it: &'i Interp<'m>,
    current: Option<&'m Expr>,
    tasks: Vec<Task<'m>>,
    ops: Vec<Operand>,
    frames: Vec<Frame>,
    // Reuse the storage of completed paths, especially in loops.
    links: Vec<place::Link<'m>>,
}

impl<'m> Interp<'m> {
    // Only for comparison in tests. W9-11 E3b removes the task machine.
    #[cfg_attr(not(test), allow(dead_code))]
    pub(super) fn machine_body(&self, g: FnId, args: Vec<ArgVal>) -> R<Value> {
        let mut m = Machine::new(self, Some(g));
        let first = m.body(g, args);
        m.run(first)
    }

    // Only for comparison in tests. W9-11 E3b removes the task machine.
    #[cfg_attr(not(test), allow(dead_code))]
    pub(super) fn machine_expr(&self, e: &'m Expr) -> R<Value> {
        let mut m = Machine::new(self, None);
        m.frames.push(Frame::new(vec![]));
        let first = m.child(e);
        m.run(first)
    }
}

impl<'i, 'm> Machine<'i, 'm> {
    fn new(it: &'i Interp<'m>, g: Option<FnId>) -> Self {
        Self { it, current: None, tasks: vec![Task::Mark(Mark::Entry(g))], ops: vec![], frames: vec![], links: vec![] }
    }

    fn frame(&mut self) -> &mut Frame {
        self.frames.last_mut().unwrap()
    }

    fn push(&mut self, v: Value) {
        self.ops.push(Operand::Val(v));
    }

    fn pop(&mut self) -> Value {
        let Operand::Val(v) = self.ops.pop().unwrap() else { unreachable!() };
        v
    }

    fn body(&mut self, g: FnId, args: Vec<ArgVal>) -> R<()> {
        let Some(b) = &self.it.m.fn_(g).body else { self.it.no_body(g) };
        self.frames.push(self.it.bind_params(g, args)?);
        self.tasks.push(Task::Block(b, 0));
        Ok(())
    }

    fn call(&mut self, g: FnId, args: Vec<ArgVal>, site: Span) -> R<()> {
        let counted = self.it.begin_call(g, site)?;
        // Save both heights before binding, which can itself fail.
        let mark = Mark::Call { base: self.ops.len(), frames: self.frames.len(), g, site, counted };
        self.tasks.push(Task::Mark(mark));
        self.body(g, args)
    }

    fn run(mut self, mut step: R<()>) -> R<Value> {
        let result = loop {
            if let Err(s) = step
                && let Err(s) = self.unwind(s)
            {
                break Err(s);
            }
            if let Some(e) = self.current.take() {
                step = self.eval(e);
                continue;
            }
            step = match self.tasks.pop().unwrap() {
                Task::Block(b, k) => self.block(b, k),
                Task::Cont(c) => self.resume(c),
                Task::Mark(Mark::Entry(_)) => {
                    self.frames.pop();
                    break Ok(self.pop());
                }
                Task::Mark(Mark::Call { g, counted, .. }) => {
                    self.frames.pop();
                    self.it.end_call(g, counted);
                    Ok(())
                }
                Task::Mark(Mark::Loop(_, next)) => {
                    self.pop();
                    self.next(next)
                }
                Task::Mark(Mark::Build(_, mut b)) => {
                    b.out.push(self.pop());
                    self.build_next(b);
                    Ok(())
                }
                Task::Mark(Mark::Exits(_, e)) => {
                    if e.ty != onsa_core::Types::UNIT {
                        internal(e.span, "a path fell through the last arm of an `Exits` of a value");
                    }
                    self.push(Value::Unit);
                    Ok(())
                }
            };
        };
        #[cfg(test)]
        assert!(self.tasks.is_empty() && self.ops.is_empty() && self.frames.is_empty());
        result
    }

    fn unwind(&mut self, mut s: Signal) -> R<()> {
        loop {
            let Task::Mark(mark) = self.tasks.pop().unwrap() else { continue };
            match mark {
                Mark::Loop(base, next) => {
                    self.ops.truncate(base);
                    match s {
                        Signal::Break(0) => return Ok(()),
                        Signal::Continue(0) => match self.next(next) {
                            Ok(()) => return Ok(()),
                            Err(e) => s = e,
                        },
                        _ => s = s.out_of_loop(),
                    }
                }
                Mark::Exits(base, _) => {
                    self.ops.truncate(base);
                    if let Signal::Leave(v) = s {
                        self.push(v);
                        return Ok(());
                    }
                }
                Mark::Build(base, b) => {
                    self.ops.truncate(base);
                    // V-36: no jump may leave the body. Discard the partial
                    // array with the mark, without running Onsa drops (§9.2).
                    match s {
                        Signal::Fail(e) if b.call => s = out_of_call(e, b.span, None),
                        Signal::Fail(_) => {}
                        _ => internal(b.span, "a way out of the body of a `Build`"),
                    }
                }
                Mark::Call { base, frames, g, site, counted } => {
                    self.ops.truncate(base);
                    self.frames.truncate(frames);
                    let callee = self.it.end_call(g, counted);
                    match s {
                        Signal::Return(v) => {
                            self.push(v);
                            return Ok(());
                        }
                        Signal::Fail(e) if counted => s = out_of_call(e, site, Some(callee)),
                        Signal::Fail(_) => {}
                        _ => escaped(self.it, g),
                    }
                }
                Mark::Entry(g) => {
                    self.ops.clear();
                    if let Some(g) = g {
                        match s {
                            Signal::Return(v) => {
                                self.push(v);
                                self.tasks.push(Task::Mark(Mark::Entry(Some(g))));
                                return Ok(());
                            }
                            Signal::Fail(_) => {}
                            _ => escaped(self.it, g),
                        }
                    }
                    self.frames.pop();
                    return Err(s);
                }
            }
        }
    }
}

fn escaped(it: &Interp, g: FnId) -> ! {
    internal(it.m.fn_(g).span, "a `break`, `continue` or `leave` outside its loop or `Exits`")
}
