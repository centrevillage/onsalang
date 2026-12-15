//! Lower only the instances needed by type positions (§4.5, K-05).

use super::*;
use onsa_sema::{ConstKey, Held};

pub struct Fragment {
    pub module: Module,
    /// In input order, including the roots that could not be lowered.
    pub roots: Vec<RootOutcome>,
}

pub enum RootOutcome {
    Lowered(ConstId),
    Blocked(Vec<DefId>),
    Stopped(Vec<Diagnostic>),
}

impl Lowerer<'_> {
    /// Some dependencies (field defaults, closed type arguments) are
    /// known only here. As with a stopped unit, discard all placeholders.
    pub(super) fn available(&mut self, d: DefId, span: Span) -> R<()> {
        let Some(held) = self.held else { return Ok(()) };
        let d = self.a.generating_flow(d).unwrap_or(d);
        if held.defs.contains(&d) {
            self.blocked.push(d);
            return Err(stopped(span));
        }
        Ok(())
    }
}

/// The fixed point in Held includes callers and users of a held item,
/// so a blocked root can be excluded before lowering any of its body.
pub fn lower_roots(
    pkg: &Package,
    a: &Analysis,
    roots: &[ConstKey],
    opts: &LowerOptions,
    held: &Held,
) -> Result<Fragment, LowerFailure> {
    let flat = onsa_sema::flatten(pkg);
    let places = flat.iter().flat_map(|p| &p.modules).map(|m| m.parsed.places()).sum();
    let mut outcomes: Vec<_> = roots.iter().map(|k| RootOutcome::Blocked(vec![k.def])).collect();
    let mut ready: Vec<_> = roots.iter().enumerate().filter(|(_, k)| !held.defs.contains(&k.def)).collect();
    let attempt = |batch: &[(usize, &ConstKey)], out: &mut [RootOutcome]| {
        let mut lw = Lowerer::new(pkg, a, opts, places);
        lw.held = Some(held);
        for &(i, key) in batch {
            let span = a.def(key.def).span;
            lw.lower_item(span, |lw| {
                let args = lw.generic_args(&a.const_args[key], &[], span)?;
                out[i] = RootOutcome::Lowered(lw.const_id(key.def, args, span)?);
                Ok(())
            })?;
        }
        lw.lower_worklist()?;
        if !lw.blocked.is_empty() {
            lw.blocked.sort_unstable();
            lw.blocked.dedup();
            return Ok(Err(RootOutcome::Blocked(lw.blocked)));
        }
        complete(lw, opts, &flat).map(Ok)
    };
    let lower = |batch: &[(usize, &ConstKey)], out: &mut [RootOutcome]| match attempt(batch, out) {
        Err(LowerFailure::Diagnostics(ds)) => Ok(Err(RootOutcome::Stopped(ds))),
        result => result,
    };
    // A stop discards the module (it may have placeholders). Only on
    // this path isolate the failing roots, then share the good ones.
    let module = match lower(&ready, &mut outcomes)? {
        Ok(m) => m,
        Err(stop) => {
            if ready.len() == 1 {
                outcomes[ready[0].0] = stop;
                ready.clear();
            } else {
                for &entry in &ready {
                    if let Err(stop) = lower(&[entry], &mut outcomes)? {
                        outcomes[entry.0] = stop;
                    }
                }
                ready.retain(|&(i, _)| matches!(outcomes[i], RootOutcome::Lowered(_)));
            }
            match lower(&ready, &mut outcomes)? {
                Ok(m) => m,
                Err(RootOutcome::Stopped(ds)) => return Err(LowerFailure::Diagnostics(ds)),
                _ => onsa_diag::internal::bug(None, "a root blocked only in the combined fragment"),
            }
        }
    };
    Ok(Fragment { module, roots: outcomes })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_fragment_separates_lowered_blocked_and_stopped_roots() {
        let (_, pkg, a) = crate::tests::checked(
            "const A: U32 = 2 + 2\n\
             const B: U32 = get()\n\
             fn get() -> U32 {\n  let x: [F32; A] = [0.0; 4]\n  x.len()\n}\n\
             const C: U32 = {\n  let x = 1\n  x + 1\n}\n\
             type X = [F32; B]\ntype Y = [F32; C]\n",
        );
        let roots: Vec<_> = ["A", "B", "C"]
            .map(|name| a.needs.iter().find(|n| a.def(n.key.def).name == name).unwrap().key.clone())
            .into();
        let f = lower_roots(&pkg, &a, &roots, &LowerOptions::default(), &a.held()).unwrap();
        assert_eq!(f.module.consts.len(), 1);
        assert!(matches!(f.roots[0], RootOutcome::Lowered(ConstId(0))));
        assert!(matches!(&f.roots[1], RootOutcome::Blocked(ds) if ds == &[roots[1].def]));
        assert!(
            matches!(&f.roots[2], RootOutcome::Stopped(ds) if ds.len() == 1 && ds[0].feature == Some(Feature::ConstBindings))
        );
    }
}
