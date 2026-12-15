//! The cycles of the constants (E0312, §6.6) and of the flow instances
//! (E0817, §11.5), from the records of the bodies alone (D-15): a constant
//! reads the constants its initializer names ([`super::BodyNames::paths`],
//! [`super::BodyNames::interp`] and, in a pattern, [`super::BodyNames::pats`],
//! §7) and every default of the structs its `...` fills
//! ([`super::BodyNames::filled`], §4.4, S-919), a flow makes
//! instances of the flows of [`super::BodyNames::instances`]. No edge goes from a flow to a
//! constant, so one graph holds both, and each cycle is of one kind. One
//! report per collection (§18.1, S-734, S-742), at the name of its first
//! declaration, whose unit stops in the names stage; the units of the
//! others are checked. O(D + B) for D declarations and B records, and the
//! components ([`crate::names::cyclic`]) with no recursion.

use onsa_diag::Code;
use onsa_diag::hash::HashMap;

use super::{PatRes, PathRes};
use crate::def::{BodyKind, ModId};
use crate::resolve::Entity;
use crate::{Analysis, DefId, Package};

pub(super) fn report(flat: &[&Package], a: &mut Analysis) {
    let point = |d: &DefId| match a.body_kind(*d) {
        Some(BodyKind::Initializer(_) | BodyKind::Flow(_)) => true,
        Some(BodyKind::Fn(_) | BodyKind::Test(_)) | None => false,
    };
    // Of the defs the stages run on: a constant of a base reads none of
    // them, and the base has no cycle (its std has no diagnostic).
    let points: Vec<DefId> = a.new_defs().filter(|d| a.names.contains_key(d) && point(d)).collect();
    let at: HashMap<DefId, usize> = points.iter().enumerate().map(|(p, &d)| (d, p)).collect();
    // A name after the stop of a walk (at an error of the names stage) is
    // no edge: the record ends there (S-761 (1)).
    let adj: Vec<Vec<usize>> =
        points.iter().map(|d| edges(a, *d).into_iter().filter_map(|t| at.get(&t).copied()).collect()).collect();
    let (comp, cycled) = crate::names::cyclic(&adj);
    let mut groups: Vec<Vec<DefId>> = vec![Vec::new(); points.len()];
    let mut order = Vec::new();
    for p in (0..points.len()).filter(|&p| cycled[p]) {
        if groups[comp[p]].is_empty() {
            order.push(comp[p]);
        }
        groups[comp[p]].push(points[p]);
    }
    for c in order {
        let decls = std::mem::take(&mut groups[c]);
        let mods: Vec<ModId> = decls.iter().map(|&d| a.def(d).module).collect();
        // A cycle of flow instances across modules is in a cycle of the
        // imports, as one of types and constants: its E0310 is the one report
        // (S-760 (2)).
        if a.modules.across_one_cycle(&mods) {
            a.import_cycle_decls.extend(decls);
            continue;
        }
        let flow = matches!(a.body_kind(decls[0]), Some(BodyKind::Flow(_)));
        let (code, what) =
            if flow { (Code::E0817, "cyclic flow instances, §11.5") } else { crate::names::CONST_CYCLE };
        let in_cycle = |t: &DefId| at.get(t).is_some_and(|&q| comp[q] == c);
        let notes = flow.then(|| {
            let instances = decls.iter().flat_map(|d| &a.names[d].instances).filter(|(_, t, _)| in_cycle(t));
            instances.map(|&(_, _, span)| (span, "this instance is in the cycle".to_string())).collect()
        });
        let (first, d) = crate::names::cycle_diagnostic((a, flat), (onsa_diag::Stage::Names, code, what), decls, notes);
        a.diagnostics.push(d);
        if let Some(n) = a.names.get_mut(&first) {
            (n.reported, n.complete) = (true, false);
        }
    }
}

/// The declarations the body of `d` depends on: of a flow, the flows it
/// makes instances of; else the items its names stop at and the defaults of
/// what its `...` fills.
fn edges(a: &Analysis, d: DefId) -> Vec<DefId> {
    let n = &a.names[&d];
    if matches!(a.body_kind(d), Some(BodyKind::Flow(_))) {
        return n.instances.iter().map(|&(_, f, _)| f).collect();
    }
    let names = n.paths.values().chain(n.interp.values().flatten().map(|(_, r)| r));
    // A [`PathRes::BoundMember`] is no edge: its member is a constant of std,
    // which reads no constant of the user.
    let items = names.filter_map(|r| match r {
        PathRes::Item { entity: Entity::Def(c) | Entity::Member(c), .. } => Some(*c),
        _ => None,
    });
    let compared = n.pats.values().filter_map(|r| match r {
        PatRes::Ctor { entity: Entity::Def(c) | Entity::Member(c), .. } => Some(*c),
        _ => None,
    });
    items.chain(compared).chain(n.filled.iter().flat_map(|&s| a.def(s).field_defaults())).collect()
}
