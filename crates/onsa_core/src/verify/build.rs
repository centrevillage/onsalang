//! V-36: an array built in place (`ExprKind::Build`). Checked as its body
//! is entered, before its children: its type, its variable, a local of
//! `U32` of its own, defined by it alone (by local, [`Built`]: so no
//! `for` around has it, nor is it an end of one, V-24) and seen in its
//! body alone (V-04), with its interval (V-25) and not written there
//! (V-28, `V::unwritten`); the ways out of its body are checked where they are
//! (`V::build_way`). That it stands where its value goes is V-09's.

use super::{R, Rule, V};
use crate::bounds::Saved;
use crate::ir::*;
use crate::walk::Of;

/// By local, how it is defined: by a `Build` (`BUILT`), by another node, by none.
#[derive(Default)]
pub(super) struct Built {
    defined: Vec<u8>,
    /// Of the innermost `Build` around the node, the loops around it
    /// ([`super::scope::Reach::depth`]): its body leaves none.
    pub(super) wall: Option<usize>,
}

const OTHER: u8 = 1;
const BUILT: u8 = 2;

impl Built {
    pub(super) fn new(locals: usize) -> Built {
        Built { defined: vec![0; locals], wall: None }
    }
}

/// What [`V::build_enter`] changed, which [`V::build_leave`] puts back.
pub(super) struct Entered(Option<(LocalId, Option<Saved>, Option<usize>)>);

impl V<'_> {
    /// Of a `Build`, its rules but those of its ways out, and its variable
    /// defined in its body.
    pub(super) fn build_enter(&mut self, e: &Expr) -> R<Entered> {
        let ExprKind::Build { var, n, body, .. } = &e.kind else { return Ok(Entered(None)) };
        let (&TyKind::Array(et, len), l) = (self.kind(e.ty)?, var.0 as usize) else {
            return Err(self.err(Rule::V36, "a `Build` of a type not an array"));
        };
        if len != *n {
            return Err(self.err(Rule::V36, format!("a `Build` of {n} elements of an array of {len}")));
        }
        if !body.diverges() && body.value.as_ref().is_none_or(|v| v.ty != et) {
            return Err(self.err(Rule::V36, "the value of the body of a `Build` not of its element"));
        }
        let f = self.f.ok_or_else(|| self.err(Rule::V36, "a `Build` outside a function"))?;
        let own = f.locals.get(l).is_some_and(|x| x.ty == Types::U32 && x.kind == LocalKind::Value)
            && !f.params.iter().any(|p| p.local == *var)
            && !f.hoisted.contains(var);
        if !own || self.built.defined[l] != 0 {
            return Err(self.err(Rule::V36, format!("the variable {l} of a `Build` not a local of its own")));
        }
        (self.built.defined[l], self.visible[l]) = (BUILT, true);
        let saved = self.env.variable(Of::Expr(e)).and_then(|v| self.env.enter(v));
        let loops = self.reach.depth();
        Ok(Entered(Some((*var, saved, self.built.wall.replace(loops)))))
    }

    /// Past the body of a `Build`: its variable is seen no more.
    pub(super) fn build_leave(&mut self, entered: Entered) {
        if let Entered(Some((var, saved, wall))) = entered {
            self.env.leave(saved);
            (self.visible[var.0 as usize], self.built.wall) = (false, wall);
        }
    }

    /// Of a local another node defines ([`V::define`]): no `Build` defines it.
    pub(super) fn build_defined(&mut self, l: LocalId) -> R<()> {
        match self.built.defined.get_mut(l.0 as usize) {
            Some(d) if *d == BUILT => {
                Err(self.err(Rule::V36, format!("the variable {} of a `Build` defined again", l.0)))
            }
            Some(d) => {
                *d = OTHER;
                Ok(())
            }
            None => Ok(()),
        }
    }
}
