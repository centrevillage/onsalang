//! The input of a part read at the stage its caller gives it (S-1286, §11.3): a call whose argument is made at `init` or `block`, slower than
//! the clock the input is declared at, runs the body of the flow with that input made at that stage and read at its declared clock, as the flow
//! with the input declared at the stage and a `let p = q at <the declared clock>` at its head does. A flow is planned for each such set of
//! stages ([`Stages`], one entry for each input: `None` for the declared one; empty for none), which `Plans` keys, `Inst` keeps and
//! `stages_of` makes at the call. The inputs that are left out are `init` ones, the events, `sample * N`, and what a boundary of the chain gathers (§11.3).
//! It is off ([`View::rereads`]) until the implementation has it: the cases of the flow semantics are run without it, the cases and twins of this stage with it.

use std::rc::Rc;

use onsa_sema::Target;
use onsa_sema::def::FlowDef;
use onsa_syntax::ast::ExprId;

use super::flow::{Clock, Known};
use super::rate::{Bound, args_of, gathered};
use super::scalar::Fault;
use super::sema_view::{Body, input_clock, input_ratio};
use super::stage::stage_of;

/// The stage each input of a flow is read in, by its place in the heading (`None`: the declared one; no entry: the declared one).
pub(super) type Stages = Rc<[Option<Clock>]>;

/// The stages the inputs of `decl` are read in by the call `head` (of the chain with the boundaries `bounds`, `root` the expression its `let` is) made where `known` is.
pub(super) fn stages_of(
    body: &Body,
    known: &Known,
    root: ExprId,
    (decl, head, bounds): (&FlowDef, ExprId, &[Bound]),
) -> Result<Stages, Fault> {
    if !body.view.rereads() {
        return Ok(Stages::default());
    }
    let mut out = Vec::new();
    for (n, (input, arg)) in decl.inputs.iter().zip(args_of(body, head)).enumerate() {
        let (declared, given) = (input_clock(decl, n)?, stage_of(body, known, root, arg)?);
        let given = if given == Clock::Const { Clock::Init } else { given };
        // `sample * N` is read as `sample` by the body (`input_clock`); the ratio of the call is what says it is one.
        let kept =
            matches!(declared, Clock::Event(_)) || input_ratio(input).is_some_and(|k| k > 0 || gathered(k, bounds));
        out.push((matches!(given, Clock::Init | Clock::Block) && given < declared && !kept).then_some(given));
    }
    Ok(if out.iter().all(Option::is_none) { Stages::default() } else { out.into() })
}

/// Does `e` read an input that is read at a clock of its declaration slower than its stage? A condition of a modifier that does is gathered by the declared clock (S-1421 (2)).
pub(super) fn reads_rewritten(body: &Body, known: &Known, e: ExprId) -> bool {
    let read =
        matches!(body.target(e), Ok(Target::Local(l)) if body.names(e) && known.get(l).is_some_and(|s| s.rewritten));
    read || body.ast.sub_exprs(e).into_iter().any(|x| reads_rewritten(body, known, x))
}
