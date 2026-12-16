//! Walk borrowed links from the root out. Expr::as_place would recursively
//! copy every index, including the expressions the machine is to evaluate.
use super::*;
use crate::numeric::int_of;
use crate::place::{Loc, PlaceRef};
use onsa_core::{Bounds, ExprKind, IntKind, Place, StmtKind};

#[derive(Clone, Copy)]
pub(super) enum Use<'m> {
    Read(&'m Expr),
    Statement(&'m Stmt, bool),
    Write,
    Argument(&'m Expr, usize),
}

pub(super) enum Link<'m> {
    Field(u32, Span),
    Payload(u32, u32, Span),
    Index(&'m Expr, Bounds, Span),
}

enum Waiting<'m> {
    Pick(&'m [Place]),
    Index(PlaceRef, Bounds, Span),
}

pub(super) struct Pending<'m> {
    links: Vec<Link<'m>>,
    waiting: Waiting<'m>,
    index: Span,
    span: Span,
    dest: Use<'m>,
}

impl<'m> Machine<'_, 'm> {
    pub(super) fn place(&mut self, p: &'m Place, span: Span, dest: Use<'m>) -> R<()> {
        let links = std::mem::take(&mut self.links);
        self.resolve(p, span, dest, links)
    }

    fn resolve(&mut self, mut p: &'m Place, span: Span, dest: Use<'m>, mut links: Vec<Link<'m>>) -> R<()> {
        loop {
            p = match p {
                Place::Local(l) => {
                    let r = self.it.local_place(self.frame(), *l, span)?;
                    return self.project(r, links, span, dest);
                }
                Place::Field(b, i) => {
                    links.push(Link::Field(*i, span));
                    b
                }
                Place::Payload(b, tag, i) => {
                    links.push(Link::Payload(*tag, *i, span));
                    b
                }
                Place::Index(b, x, at, bounds) => {
                    links.push(Link::Index(x, *bounds, *at));
                    b
                }
                Place::Pick { choice, alts } => {
                    let Some(v) = self.leaf(choice)? else {
                        let waiting = Waiting::Pick(alts);
                        return self.wait_index(choice, Pending { links, waiting, index: choice.span, span, dest });
                    };
                    Interp::pick(alts, int_of(&v, IntKind::U32, choice.span) as u32, span)
                }
            };
        }
    }

    // As Expr::as_place (local, fields, indices), or Expr::const_chain
    // (also payloads). Only reads may project into a constant's storage.
    pub(super) fn chain(&mut self, base: &'m Expr, dest: Use<'m>) -> R<()> {
        use ExprKind::*;
        let (span, read) = match dest {
            Use::Read(e) => (e.span, !matches!(e.kind, SpanOf(_))),
            Use::Argument(..) => (base.span, false),
            Use::Statement(..) | Use::Write => unreachable!(),
        };
        let mut root = base;
        let mut local = true;
        let r = loop {
            match &root.kind {
                Local(l) if local => break self.it.local_place(self.frame(), *l, span)?,
                Const(c) if read => break PlaceRef { root: self.it.const_slot(*c)?, projs: vec![] },
                Field { base, .. } | Index { base, .. } => root = base,
                Payload { base, .. } if read => {
                    local = false;
                    root = base;
                }
                _ => {
                    return match dest {
                        Use::Read(e) => self.after(Cont::Temporary(e), base),
                        Use::Argument(e, k) => {
                            self.child(base)?;
                            if self.current.is_some() {
                                self.tasks.push(Task::Cont(Cont::Children(e, k)));
                            }
                            Ok(())
                        }
                        Use::Statement(..) | Use::Write => unreachable!(),
                    };
                }
            }
        };
        let constant = matches!(root.kind, Const(_));
        let mut x = match dest {
            Use::Read(e) if !matches!(e.kind, Tag(_) | SpanOf(_)) => e,
            _ => base,
        };
        let mut links = std::mem::take(&mut self.links);
        loop {
            // Place carries a position only for indices, a constant for every link.
            let at = if constant { x.span } else { span };
            x = match &x.kind {
                Field { base, index } => {
                    links.push(Link::Field(*index, at));
                    base
                }
                Index { base, index, bounds } => {
                    links.push(Link::Index(index, *bounds, x.span));
                    base
                }
                Payload { base, tag, index } => {
                    links.push(Link::Payload(*tag, *index, at));
                    base
                }
                _ => break,
            };
        }
        self.project(r, links, span, dest)
    }

    fn project(&mut self, mut r: PlaceRef, mut links: Vec<Link<'m>>, span: Span, dest: Use<'m>) -> R<()> {
        while let Some(link) = links.pop() {
            r = match link {
                Link::Field(i, at) => self.it.project_field(r, i, at)?,
                Link::Payload(t, i, at) => self.it.project_payload(r, t, i, at)?,
                Link::Index(x, bounds, at) => {
                    let Some(v) = self.leaf(x)? else {
                        let waiting = Waiting::Index(r, bounds, at);
                        return self.wait_index(x, Pending { links, waiting, index: x.span, span, dest });
                    };
                    self.it.project_index(r, int_of(&v, IntKind::U32, x.span) as u32, bounds, at)?
                }
            };
        }
        self.links = links;
        match dest {
            Use::Write => return self.it.write(&r, self.pop(), span),
            Use::Argument(..) => self.ops.push(Operand::Place(r)),
            Use::Statement(s, paired) => match &s.kind {
                StmtKind::Alias(l, _) => self.frame().locals[l.0 as usize] = Some(Loc::Alias(r)),
                StmtKind::Assign(_, rhs) => {
                    self.ops.push(Operand::Place(r));
                    return self.after(Cont::Statement(s), rhs);
                }
                StmtKind::Drop { place, via, .. } => {
                    if let Some((g, v)) = self.it.start_drop(self.frame(), place, r, *via, span, paired)? {
                        self.tasks.push(Task::Cont(Cont::DropAfter(place, paired)));
                        return self.call(g, vec![ArgVal::Val(v)], span);
                    }
                }
                _ => unreachable!(),
            },
            Use::Read(e) => {
                let v = match &e.kind {
                    ExprKind::Tag(_) => self.it.tag_value(ArgVal::Place(r), e)?,
                    ExprKind::SpanOf(_) => Interp::span_value(self.it.seq_of_place(r, span)?),
                    _ => self.it.read(&r, span)?,
                };
                if let ExprKind::Move(p) = &e.kind {
                    Interp::finish_move(self.frame(), p);
                }
                self.push(v);
            }
        }
        Ok(())
    }

    fn wait_index(&mut self, x: &'m Expr, pending: Pending<'m>) -> R<()> {
        self.tasks.push(Task::Cont(Cont::Project(Box::new(pending))));
        self.current = Some(x);
        Ok(())
    }

    pub(super) fn indexed(&mut self, p: Pending<'m>) -> R<()> {
        let i = int_of(&self.pop(), IntKind::U32, p.index) as u32;
        match p.waiting {
            Waiting::Pick(alts) => self.resolve(Interp::pick(alts, i, p.span), p.span, p.dest, p.links)?,
            Waiting::Index(r, bounds, at) => {
                let r = self.it.project_index(r, i, bounds, at)?;
                self.project(r, p.links, p.span, p.dest)?;
            }
        }
        if let Use::Argument(e, k) = p.dest
            && self.current.is_none()
        {
            return self.children(e, k);
        }
        Ok(())
    }

    pub(super) fn temporary(&mut self, e: &'m Expr) -> R<()> {
        use ExprKind::*;
        if let Index { index, .. } = &e.kind {
            return self.after(Cont::Element(e), index);
        }
        let v = self.pop();
        let v = match &e.kind {
            Field { index, .. } => Interp::field_value(v, *index, e.span)?,
            Payload { tag, index, .. } => Interp::payload_value(v, *tag, *index, e.span)?,
            Tag(_) => self.it.tag_value(ArgVal::Val(v), e)?,
            SpanOf(_) => Interp::span_value(self.it.seq_of_value(v, e.span)?),
            _ => unreachable!(),
        };
        self.push(v);
        Ok(())
    }
}
