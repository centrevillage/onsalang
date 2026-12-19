//! Host information on a flow input (§11.7).

use super::*;

// SPEC-GAP(S-1415): report the later attribute without reading either value.
pub(super) fn overlap(param: &Attr, host: &Attr) -> Diagnostic {
    let (first, last) = if param.span.start < host.span.start { (param, host) } else { (host, param) };
    Diagnostic::new(Stage::Flow, Code::E0809, last.span, "an input cannot have both `@param` and `@host` (§11.7)")
        .with_note(first.span, "first attribute here")
}

impl Sema<'_> {
    pub(super) fn lower_host_attr(
        &mut self,
        id: DefId,
        attr: &Attr,
        clock: Clock,
        (ty, span): (TyId, Span),
        seen: &mut [Option<Span>; HostKind::ALL.len()],
    ) -> Option<HostKind> {
        // A recovered heading can still contain the value rejected with E0005 (§6.5).
        let kind = HostKind::ALL.into_iter().find(|k| attr.is(onsa_syntax::attrs::HOST, k.name()))?;
        if clock != Clock::Block {
            self.report(
                id,
                Diagnostic::new(Stage::Flow, Code::E0809, attr.span, "`@host` goes on `block` inputs only (§11.7)"),
            );
            return None;
        }
        let expected = kind.kind().ty();
        if self.a.types.get(ty) != &expected {
            let t = self.a.types.intern(expected);
            let msg = format!(
                "`@host({})` requires `{}`, found `{}` (§11.7)",
                kind.name(),
                self.a.display_type(t),
                self.a.display_type(ty)
            );
            self.report(id, Diagnostic::new(Stage::Flow, Code::E0809, span, msg));
            return None;
        }
        let slot = &mut seen[kind as usize];
        if let Some(first) = *slot {
            let msg = format!("two inputs have `@host({})` (§11.7)", kind.name());
            self.report(
                id,
                Diagnostic::new(Stage::Flow, Code::E0809, attr.span, msg).with_note(first, "first used here"),
            );
            return None;
        }
        *slot = Some(attr.span);
        Some(kind)
    }
}
