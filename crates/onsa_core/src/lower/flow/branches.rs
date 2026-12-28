use super::*;

/// The stage of the function lowered and the state of its innermost scope.
pub(super) fn here(cx: &FnCx, span: Span) -> R<(ClockStage, Expr)> {
    let f = cx.flow.as_ref().ok_or_else(|| internal(span, "a flow form outside a flow"))?;
    let scope = f.now.scopes.last().ok_or_else(|| internal(span, "a flow form outside the state"))?;
    Ok((f.now.stage, scope.state.clone()))
}
