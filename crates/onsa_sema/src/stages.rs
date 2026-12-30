//! The order of the stages that check the bodies (spec §18.1, S-267), and
//! the record of the failed stages that they read (S-64, S-78): in a unit
//! where a stage found an error, the stages that depend on it are not run.
//! The signatures are checked before, by `sig::collect_and_lower`, in every
//! unit: the other units read the tables they make. What a later stage
//! reports there is dropped by the choice of a unit's diagnostic
//! (`onsa_driver::reduce`), which also chooses among those of one stage.

use onsa_diag::hash::HashMap;
use onsa_diag::timing::Phase;
use onsa_diag::{Diagnostic, FileId, Stage};
use onsa_syntax::ast::ItemId;
use serde::{Deserialize, Serialize};

use crate::{Analysis, DefId, Package, binding, body, effects, flatten, flow, modes, names, rt, uses};

/// Check the bodies: names, types (a flow body's types and flow checks in
/// one walk), the states of the bindings (no diagnostic), argument modes and moves, `rt` and effects (§18.1). Each stage
/// after the names reads the record made after the stage before it. The
/// unused bindings (E0309), the last stage, are reported by the names walk
/// with their stage, and dropped by the choice in a unit with another error
/// (S-726).
pub(crate) fn check_bodies(pkg: &Package, a: &mut Analysis) {
    // The errors of the headings, which the types of the bodies the names
    // stage lowers read (`constarg::unread`).
    a.failures = Failures::of(pkg, a);
    timed(Phase::Names, || names::body::walk_bodies(pkg, a));
    a.failures = Failures::of(pkg, a);
    timed(Phase::Types, || body::check_all(pkg, a));
    // The table of the entries of the stages, after all the flow bodies,
    // and its E0808 (S-1088, S-1089): of the flow stage, before the record.
    timed(Phase::Flow, || flow::walk_entries(pkg, a));
    a.failures = Failures::of(pkg, a);
    timed(Phase::Bindings, || binding::settle_all(pkg, a));
    timed(Phase::Modes, || modes::check_all(pkg, a));
    a.failures = Failures::of(pkg, a);
    let found = {
        let records = timed(Phase::Effects, || uses::records(pkg, a));
        let rt = timed(Phase::Rt, || rt::check_all(pkg, a, &records));
        [rt, timed(Phase::Effects, || effects::check_all(pkg, a, &records))]
    };
    let failed = found.iter().any(|ds| !ds.is_empty());
    a.diagnostics.extend(found.into_iter().flatten());
    if failed || !a.needs.is_empty() {
        a.failures = Failures::of(pkg, a);
    }
}

/// `f` in the phase `p` of the measurements (`onsa_diag::timing`).
fn timed<T>(p: Phase, f: impl FnOnce() -> T) -> T {
    let _p = onsa_diag::timing::phase(p);
    f()
}

/// The earliest check stage that found an error in the unit of each def
/// with an error (§18.1). No stage writes it: a stage that reports a
/// diagnostic with its stage ([`Diagnostic::stage`]) records the failure
/// (D-15), and [`Failures::of`] makes the record again from all of them.
/// What stops a walk with no diagnostic (a name the names stage holds as an
/// error, S-692) is no failure of the unit and not in it: the marks of the
/// bodies tell it (`complete`).
#[derive(Debug, Default, Clone, Serialize, Deserialize)]
pub(crate) struct Failures {
    by_def: HashMap<DefId, Stage>,
}

impl Failures {
    /// The record of the diagnostics so far: of the syntax stage in each
    /// module, and of the analysis. A diagnostic goes to its unit as the
    /// choice of a unit's diagnostic puts it ([`onsa_syntax::units::Units::assign`]):
    /// the members of an item whose heading has an error are of its unit.
    /// O(D log U + U + N) for D diagnostics, U units and N defs, those the
    /// stages run on.
    pub(crate) fn of(pkg: &Package, a: &Analysis) -> Failures {
        let mut of_file: HashMap<FileId, Vec<&Diagnostic>> = HashMap::default();
        for d in &a.diagnostics {
            of_file.entry(d.span.file).or_default().push(d);
        }
        let flat = flatten(pkg);
        let mut attrs = HashMap::default();
        let mut failed: HashMap<(FileId, ItemId), Stage> = HashMap::default();
        // None is in a base's modules: its std has no diagnostic, and the
        // stages after it report in the defs they run on.
        for m in a.new_pkgs(&flat).flat_map(|(_, p)| &p.modules) {
            let theirs = of_file.remove(&m.file).unwrap_or_default();
            let ds: Vec<&Diagnostic> = m.parsed.diagnostics.iter().chain(theirs).collect();
            if ds.is_empty() {
                continue;
            }
            let units = &m.parsed.units;
            let (assigned, heading_error) = units.assign(&ds);
            let mut first: Vec<Option<Stage>> = vec![None; units.list.len()];
            for (d, u) in ds.iter().zip(assigned) {
                if let Some(u) = u {
                    // A recovered body stops after flow. Keep earlier errors
                    // from the names and types walks at their own stages.
                    let stage = if d.stage == Stage::Syntax && units.recovers(units.list[u].item) {
                        Stage::Flow
                    } else {
                        d.stage
                    };
                    first[u] = Some(earlier(first[u], stage));
                }
            }
            for (u, unit) in units.list.iter().enumerate() {
                let stage = match unit.parent {
                    Some(p) if heading_error[p] => first[p],
                    _ => first[u],
                };
                if let (Some(stage), Some(item)) = (stage, unit.item) {
                    failed.insert((m.file, item), stage);
                } else if let Some(stage) = stage {
                    attrs.insert((m.file, u), stage);
                }
            }
        }
        let mut by_def = a.failures.by_def.clone();
        by_def.retain(|&id, _| !a.is_new(id));
        by_def.extend(a.new_defs().filter_map(|id| {
            let def = a.def(id);
            let file = a.modules.get(def.module).file?;
            if a.defs.member_attr(id.0 as usize) {
                let unit = a.modules.source(&flat, def.module)?.parsed.units.of(def.span)?;
                // A label constraint does not block the enum's independent ID check.
                let variant = def.owner.is_some_and(|o| a.def(o).as_enum().is_some());
                let s = *attrs.get(&(file, unit))?;
                return (!variant || s != Stage::Flow).then_some((id, s));
            }
            failed.get(&(file, def.item?)).map(|&s| (id, s))
        }));
        Failures { by_def }
    }

    /// `stage` is not run on the body of `def`: a stage before it found an
    /// error in its unit. One of the same stage does not stop it (the choice
    /// takes the first of a stage by its place).
    pub(crate) fn skips(&self, def: DefId, stage: Stage) -> bool {
        self.by_def.get(&def).is_some_and(|s| s.check_rank() < stage.check_rank())
    }

    /// A stage found an error in the unit of `def`.
    pub(crate) fn failed(&self, def: DefId) -> bool {
        self.by_def.contains_key(&def)
    }

    /// The earliest stage that found an error in the unit of `def`.
    #[cfg(test)]
    pub(crate) fn of_def(&self, def: DefId) -> Option<Stage> {
        self.by_def.get(&def).copied()
    }
}

impl Analysis {
    /// The names and types walks skip a syntax failure except when
    /// recovering statements for position queries (§18.1, S-59).
    pub(crate) fn skip_body(&self, id: DefId, m: &crate::Module) -> bool {
        self.failed.contains_key(&id)
            && (self.failures.skips(id, Stage::Names)
                || matches!(self.body_kind(id), Some(crate::def::BodyKind::Initializer(_)))
                || !m.parsed.units.recovers(self.def(id).item))
    }

    /// The body of `def` is read by the check stage `stage`: typed to its end
    /// and in a unit that no stage before it failed (§18.1). The one test of
    /// the bodies a stage reads (D-15): those of a later stage are of an
    /// earlier one too, so the states the modes stage reads are settled for
    /// `rt` and effects.
    pub(crate) fn body_checked(&self, def: DefId, stage: Stage) -> bool {
        self.bodies.get(&def).is_some_and(|b| b.complete) && !self.failures.skips(def, stage)
    }
}

/// The earlier of a unit's stage so far and a check stage, in
/// [`Stage::CHECK_ORDER`].
fn earlier(so_far: Option<Stage>, stage: Stage) -> Stage {
    match so_far {
        Some(s) if s.check_rank() <= stage.check_rank() => s,
        _ => stage,
    }
}
