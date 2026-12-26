//! The constant parts of what chooses a branch (§11.5, S-1555: "囲む分岐の選ぶ式の定数の部分だけで（定数でない部分を不明として）その枝を取らないと決まるときは、その枝の中の部品はどの段も動かず、その引数と修飾子の条件をコンパイル時にも評価しない"). A
//! plan has no values, so a step of a plan has a tree of what its choosing side holds that is constant (`Fold`), and a run asks it before the items under the step (`Frame::never`); what chooses is evaluated as it is written. The forms are the smallest
//! closed list of S-1564 (not decided yet): an expression of the constant clock, `&&`, `||`, `!`, `at`, and the patterns and guards of a `match` whose object is constant, from the top. A name of a `let` of the body is followed into its value by the same
//! tree (S-1561 (a), not decided yet); a `^name`, an input, the index of a `par` and a `let` that takes a value apart are unknown.

use std::collections::HashMap;
use std::rc::Rc;

use onsa_sema::{Target, Ty};
use onsa_syntax::ast::{BinOp, ExprId, ExprKind, PatKind, StmtKind, UnOp};

use super::expr::{Frame, Stop};
use super::flow::{Asked, Clock, Known};
use super::scalar::Fault;
use super::sema_view::Body;
use super::stage::cond_clock_in;
use super::value::Value;

/// What an expression of a choosing side is, its constant parts apart.
#[derive(Debug)]
pub(super) enum Fold {
    Unknown,
    /// An expression of the constant clock (§11.3). It is unknown when it panics: the fold gives no error.
    Const(ExprId),
    Not(Rc<Fold>),
    Short {
        or: bool,
        lhs: Rc<Fold>,
        rhs: Rc<Fold>,
    },
    /// The value of a `let` that a name reads, and its tree, asked once in a run.
    Let(ExprId, Rc<Fold>),
}

/// What says that the branch under a step is taken by no run.
#[derive(Debug)]
pub(super) enum Never {
    /// The branch of an `if` that is taken where the condition is `want`.
    If { cond: Rc<Fold>, want: bool },
    /// The last arm of `guards` of the `match` `m`: the object and the guards of the arms up to it.
    Arm { m: ExprId, object: Rc<Fold>, guards: Vec<Option<Rc<Fold>>> },
}

/// The trees of the values of the `let`s that a flow's plan has followed.
pub(super) type Lets = HashMap<ExprId, Rc<Fold>>;

/// The tree of `x`, a part of `root` (a `let` of the body or the output), with `known` the clocks of the names where it is.
pub(super) fn fold(
    (body, known, root): (&Body, &Known, ExprId),
    lets: &mut Lets,
    x: ExprId,
) -> Result<Rc<Fold>, Fault> {
    let at = (body, known, root);
    // The joins first: an operand of one is a part of its own, so a panic of it leaves the other to decide.
    Ok(Rc::new(match &body.ast.expr(x).kind {
        ExprKind::At { expr, .. } => return fold(at, lets, *expr),
        ExprKind::Unary { op: UnOp::Not, expr } if matches!(body.ty(x)?, Ty::Bool) => Fold::Not(fold(at, lets, *expr)?),
        ExprKind::Binary { op: op @ (BinOp::And | BinOp::Or), lhs, rhs, .. } => {
            Fold::Short { or: *op == BinOp::Or, lhs: fold(at, lets, *lhs)?, rhs: fold(at, lets, *rhs)? }
        }
        _ if cond_clock_in(&mut Asked::default(), body, known, root, x)? == Clock::Const => Fold::Const(x),
        ExprKind::Path(_) => match let_value(body, x)? {
            Some(init) => {
                let tree = match lets.get(&init) {
                    Some(t) => t.clone(),
                    None => {
                        let t = fold((body, known, init), lets, init)?;
                        lets.insert(init, t.clone());
                        t
                    }
                };
                Fold::Let(init, tree)
            }
            None => Fold::Unknown,
        },
        _ => Fold::Unknown,
    }))
}

/// The value of the `let` of the body that binds the name `x` alone, if one does.
fn let_value(body: &Body, x: ExprId) -> Result<Option<ExprId>, Fault> {
    let Ok(Target::Local(l)) = body.target(x) else { return Ok(None) };
    let ExprKind::Block(b) = &body.ast.expr(body.view.flow(body.def)?.body).kind else { return Ok(None) };
    for s in &b.stmts {
        if let StmtKind::Let { pat, init, .. } = &body.ast.stmt(*s).kind {
            if matches!(body.ast.pat(*pat).kind, PatKind::Bind(_)) && body.pat_local(*pat)? == *l {
                return Ok(Some(*init));
            }
        }
    }
    Ok(None)
}

impl Frame<'_> {
    /// Is the branch of `never` one that no run takes? For an arm, what the patterns of a constant object bind is bound on the way, for the constant parts under it (the steps that would bind them may not be read by this stage).
    pub(super) fn never(&mut self, never: &Never) -> Result<bool, Stop> {
        match never {
            Never::If { cond, want } => Ok(self.folded_bool(cond)?.is_some_and(|b| b != *want)),
            Never::Arm { m, object, guards } => {
                let Some(v) = self.folded(object)? else { return Ok(false) };
                for (n, guard) in guards.iter().enumerate() {
                    let last = n + 1 == guards.len();
                    let hit = self.takes(*m, n, &v, false)?;
                    let holds = match guard {
                        Some(g) if hit => self.folded_bool(g)?,
                        _ => Some(true),
                    };
                    if last {
                        return Ok(!hit || holds == Some(false));
                    }
                    if hit && holds == Some(true) {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
        }
    }

    fn folded_bool(&mut self, f: &Fold) -> Result<Option<bool>, Stop> {
        Ok(match self.folded(f)? {
            Some(Value::Bool(b)) => Some(b),
            _ => None,
        })
    }

    /// The value of the tree, or none when it is not known (three values: `false && x` is false whatever `x` is).
    fn folded(&mut self, f: &Fold) -> Result<Option<Value>, Stop> {
        Ok(match f {
            Fold::Unknown => None,
            Fold::Const(x) => match self.eval(*x) {
                Ok(v) => Some(v),
                Err(Stop { fault: Fault::Panic(_), .. }) => None,
                Err(stop) => return Err(stop),
            },
            Fold::Not(a) => self.folded_bool(a)?.map(|b| Value::Bool(!b)),
            Fold::Short { or, lhs, rhs } => {
                let a = self.folded_bool(lhs)?;
                if a == Some(*or) {
                    return Ok(Some(Value::Bool(*or)));
                }
                match (a, self.folded_bool(rhs)?) {
                    (_, Some(b)) if b == *or => Some(Value::Bool(b)),
                    (Some(_), Some(b)) => Some(Value::Bool(b)),
                    _ => None,
                }
            }
            Fold::Let(init, tree) => self.folded_once(*init, |f| f.folded(tree))?,
        })
    }
}
