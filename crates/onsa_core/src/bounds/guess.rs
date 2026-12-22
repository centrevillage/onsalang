//! The lengths of the fields of the states guessed, then proved (R-639): a
//! counter of `if n + 1 >= len { 0 } else { n + 1 }` is never the greatest of
//! its type, which no one walk finds, as its write is of its own read. The
//! later pass takes it that a field is below the greatest of its type
//! ([`Tables`]), counts the writes of it in each function under that
//! ([`count`]) and takes back the guess of each field one of them breaks.
//! Removing a guess widens the table. Only walks that used it can change:
//! queue them again, retaining dependencies found on any walk. When the
//! queue empties every remaining write has been proved under the remaining
//! guesses. The verifier checks that record again (V-26).
//!
//! After [`WALKS`] walks give up every guess touched by the function. Even
//! writes of no value were recorded, so no write can escape this limit.
//! Each dependency is queued at most once (its guess is removed once).
//! O(n) visits, in walk order, independent of the order of the hash tables.

use std::collections::{HashMap, HashSet, VecDeque};

use super::int_max;
use super::mark::count;
use super::states::Written;
use super::tables::{Below, Tables};
use crate::ir::*;

/// The walks at most of a function: a chain of fields, each written of the
/// last, breaks one guess a walk.
const WALKS: usize = 8;

/// The guesses proved, in `tables` and recorded (`StateField::inferred`) in
/// every state of `m` their type is of.
pub(super) fn guess(m: &mut Module, tables: &mut Tables) {
    let mut open = fields(m);
    if open.is_empty() {
        return;
    }
    tables.below.extend(&open);
    let mut written = Written::open(&open);
    let mut users = HashMap::<_, Vec<usize>>::new();
    let mut seen = HashSet::new();
    let n = m.fns.len();
    let mut touched = vec![Vec::new(); n];
    let mut todo: VecDeque<_> = (0..n).filter(|&i| m.fns[i].body.is_some()).collect();
    let (mut waits, mut walks) = (vec![true; n], vec![0; n]);
    while let Some(i) = todo.pop_front() {
        let give_up = walks[i] == WALKS;
        // A function giving up all its guesses need never be queued again.
        waits[i] = give_up;
        if !give_up {
            walks[i] += 1;
            for k in count(m, tables, FnId(i as u32), &mut written) {
                if open.contains_key(&k) && seen.insert((i, k)) {
                    touched[i].push(k);
                    users.entry(k).or_default().push(i);
                }
            }
        }
        // Register the whole walk before removing even its first broken guess.
        for k in &touched[i] {
            if open.contains_key(k) && (give_up || !written.holds(k)) {
                open.remove(k);
                tables.below.remove(k);
                for &j in &users[k] {
                    if !std::mem::replace(&mut waits[j], true) {
                        todo.push_back(j);
                    }
                }
            }
        }
    }
    record(m, &open);
}

/// The guesses `open` recorded in every state of `m` their type is of.
fn record(m: &mut Module, open: &Below) {
    for (ty, fs) in m.flows.iter_mut().flat_map(|f| &mut f.states) {
        for (i, f) in (0..).zip(fs.iter_mut()) {
            if let Some(&max) = open.get(&(*ty, i)) {
                f.inferred = Some(max);
            }
        }
    }
}

/// The fields of `U8`, `U16` or `U32` of the states of `m` of no length,
/// each with the greatest of its type.
fn fields(m: &Module) -> Below {
    let parts = Parts { tys: &m.tys, types: &m.types };
    let mut open = Below::new();
    for (ty, fs) in m.flows.iter().flat_map(|f| &f.states) {
        let Some(TypeDefKind::Struct { fields }) = m.types.get(ty.0 as usize).map(|d| &d.kind) else { continue };
        for (i, (f, (_, ft))) in (0..).zip(fs.iter().zip(fields)) {
            let max = int_max(parts, *ft).filter(|_| f.below.or(f.inferred).is_none());
            open.extend(max.and_then(|max| Some(((*ty, i), u32::try_from(max).ok()?))));
        }
    }
    open
}
