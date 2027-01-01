//! The constant parts of what chooses a branch (§11.5, S-1555, S-1561, S-1564: "選ぶ側の定数の部分だけでその枝を取らないと決まるときは、その枝の中の部品はどの段も動かず、その引数と修飾子の条件をコンパイル時にも評価しない"). A
//! plan has no values, so a step of a plan has a tree of what its choosing side holds that is constant (`Fold`), and a run asks it before the items under the step (`Frame::never`); what chooses is evaluated as it is written. The forms are the closed
//! list of §11.5: an expression of the constant clock (the index of a `par` is one, S-1581), `&&`, `||`, `!`, `at`; a name of a `let` of the body is followed into its value, and a name that an arm binds alone (the whole object) into the object of its `match`
//! (S-1568), by the same tree; an arm is ruled out by the patterns and guards of a `match` whose object folds, from the top (a pattern binding in a guard takes the folded value), and by its own guard that folds to false whatever the object is. A `^name`,
//! an input and a name that a `let` or a pattern takes out of a value are unknown.
//!
//! The evaluator counts no steps of the compile time, so a leaf that the spec leaves unknown for that limit (§11.3) has a value here. Beside a condition of `param`, the run then differs from the spec where that value rules out a branch whose part
//! panics at `init`, or whose argument panics at `param`: keep that shape out of `ROOTS` of `tests/flow_ref.rs`.

use std::collections::HashMap;
use std::rc::Rc;

use onsa_sema::{LocalId, Target, Ty};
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
    /// The value of a `let`, or the object of a `match`, that a name stands for, and its tree, asked once in a run of each replica.
    Let(ExprId, Rc<Fold>),
    /// A name that the pattern of the arm binds, read in its guard: the folded object's value, or unknown where the object is.
    Binding(ExprId),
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

/// The tree of `x`, a part of `root` (a `let` of the body or the output), with `known` the clocks of the names where it is and `binds` the names that the pattern of the arm binds, when `x` is (part of) its guard.
pub(super) fn fold(
    (body, known, root): (&Body, &Known, ExprId),
    lets: &mut Lets,
    binds: &[LocalId],
    x: ExprId,
) -> Result<Rc<Fold>, Fault> {
    let at = (body, known, root);
    // The joins first: an operand of one is a part of its own, so a panic of it leaves the other to decide.
    Ok(Rc::new(match &body.ast.expr(x).kind {
        ExprKind::At { expr, .. } => return fold(at, lets, binds, *expr),
        ExprKind::Unary { op: UnOp::Not, expr } if matches!(body.ty(x)?, Ty::Bool) => {
            Fold::Not(fold(at, lets, binds, *expr)?)
        }
        ExprKind::Binary { op: op @ (BinOp::And | BinOp::Or), lhs, rhs, .. } => {
            Fold::Short { or: *op == BinOp::Or, lhs: fold(at, lets, binds, *lhs)?, rhs: fold(at, lets, binds, *rhs)? }
        }
        ExprKind::Path(_) if matches!(body.target(x), Ok(Target::Local(l)) if binds.contains(l)) => Fold::Binding(x),
        _ if cond_clock_in(&mut Asked::default(), body, known, root, x)? == Clock::Const => Fold::Const(x),
        ExprKind::Path(_) => match stands_for(body, root, x)? {
            Some((value, value_root)) => {
                let tree = match lets.get(&value) {
                    Some(t) => t.clone(),
                    None => {
                        // What a name stands for reads no binding of the guard it is in.
                        let t = fold((body, known, value_root), lets, &[], value)?;
                        lets.insert(value, t.clone());
                        t
                    }
                };
                Fold::Let(value, tree)
            }
            None => Fold::Unknown,
        },
        _ => Fold::Unknown,
    }))
}

/// What the name `x` (a part of `root`) stands for, with the expression it is clocked in: the value of the `let` of the body that binds it alone, or the object of the `match` whose arm binds it alone.
fn stands_for(body: &Body, root: ExprId, x: ExprId) -> Result<Option<(ExprId, ExprId)>, Fault> {
    let Ok(Target::Local(l)) = body.target(x) else { return Ok(None) };
    let top = body.view.flow(body.def)?.body;
    if let ExprKind::Block(b) = &body.ast.expr(top).kind {
        for s in &b.stmts {
            if let StmtKind::Let { pat, init, .. } = &body.ast.stmt(*s).kind {
                if matches!(body.ast.pat(*pat).kind, PatKind::Bind(_)) && body.pat_local(*pat)? == *l {
                    return Ok(Some((*init, *init)));
                }
            }
        }
    }
    Ok(bound_to(body, *l, top)?.map(|value| (value, root)))
}

/// The value of the `let` of a nested block of `e`, or the object of the `match` in it that has an arm, whose pattern is the name `l` alone.
fn bound_to(body: &Body, l: LocalId, e: ExprId) -> Result<Option<ExprId>, Fault> {
    if let ExprKind::Block(b) = &body.ast.expr(e).kind {
        for s in &b.stmts {
            if let StmtKind::Let { pat, init, .. } = &body.ast.stmt(*s).kind {
                if matches!(body.ast.pat(*pat).kind, PatKind::Bind(_)) && body.pat_local(*pat)? == l {
                    return Ok(Some(*init));
                }
            }
        }
    }
    if let ExprKind::Match { scrutinee, arms, .. } = &body.ast.expr(e).kind {
        for arm in arms {
            if matches!(body.ast.pat(arm.pat).kind, PatKind::Bind(_)) && body.pat_local(arm.pat)? == l {
                return Ok(Some(*scrutinee));
            }
        }
    }
    for x in body.ast.work_exprs(e) {
        if let Some(value) = bound_to(body, l, x)? {
            return Ok(Some(value));
        }
    }
    Ok(None)
}

impl Frame<'_> {
    /// Is the branch of `never` one that no run takes? For an arm, what the patterns of a constant object bind is bound on the way, for the constant parts under it (the steps that would bind them may not be read by this stage).
    pub(super) fn never(&mut self, never: &Never) -> Result<bool, Stop> {
        match never {
            Never::If { cond, want } => Ok(self.folded_bool(cond, false)?.is_some_and(|b| b != *want)),
            Never::Arm { m, object, guards } => {
                let Some(v) = self.folded(object, false)? else {
                    // The object is unknown: only a guard of this arm that folds to false rules it out (S-1564).
                    return Ok(match guards.last() {
                        Some(Some(g)) => self.folded_bool(g, false)? == Some(false),
                        _ => false,
                    });
                };
                for (n, guard) in guards.iter().enumerate() {
                    let last = n + 1 == guards.len();
                    let hit = self.takes(*m, n, &v, false)?;
                    let holds = match guard {
                        Some(g) if hit => self.folded_bool(g, true)?,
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

    fn folded_bool(&mut self, f: &Fold, bound: bool) -> Result<Option<bool>, Stop> {
        Ok(match self.folded(f, bound)? {
            Some(Value::Bool(b)) => Some(b),
            _ => None,
        })
    }

    /// The value of the tree, or none when it is not known (three values: `false && x` is false whatever `x` is).
    fn folded(&mut self, f: &Fold, bound: bool) -> Result<Option<Value>, Stop> {
        Ok(match f {
            Fold::Unknown => None,
            Fold::Binding(_) if !bound => None,
            Fold::Binding(x) => Some(self.eval(*x)?),
            Fold::Const(x) => match self.eval(*x) {
                Ok(v) => Some(v),
                Err(Stop { fault: Fault::Panic(_), .. }) => None,
                Err(stop) => return Err(stop),
            },
            Fold::Not(a) => self.folded_bool(a, bound)?.map(|b| Value::Bool(!b)),
            Fold::Short { or, lhs, rhs } => {
                let a = self.folded_bool(lhs, bound)?;
                if a == Some(*or) {
                    return Ok(Some(Value::Bool(*or)));
                }
                match (a, self.folded_bool(rhs, bound)?) {
                    (_, Some(b)) if b == *or => Some(Value::Bool(b)),
                    (Some(_), Some(b)) => Some(Value::Bool(b)),
                    _ => None,
                }
            }
            Fold::Let(init, tree) => self.folded_once(*init, |f| f.folded(tree, false))?,
        })
    }
}
