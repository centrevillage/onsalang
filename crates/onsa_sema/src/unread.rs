//! What the check did not read, and the defs whose check depends on it: the
//! check of those keeps quiet where it cannot know (§18.1: a use of what a
//! syntax error cut gets no diagnostic, S-260; the derive list that was not
//! read derives every trait, S-460; a type that failed to resolve,
//! [`Ty::Error`], suppresses the errors after it; a name the names stage
//! holds as an error, read by its spelling, gets no diagnostic, S-462,
//! [`Analysis::read_held`]). A fix of the cause can show an error they held
//! back, so the contract of the fix candidates of the
//! tests (`onsa_tests::fix_contract`, X-3) does not count it against the
//! candidate; the driver turns the defs into units
//! (`onsa_driver::Analyzed::unread_units`).

use std::collections::BTreeSet;

use onsa_diag::hash::{HashMap, HashSet};
use onsa_diag::{FileId, Span};

use crate::body::{Discard, Instance, RowFrom, View};
use crate::def::{DefKind, Fields};
use crate::uses::rt_edges;
use crate::{Analysis, BodyInfo, DefId, Package, PlanKind, Target, Ty, TyId, module_of_def};

/// Index in this analysis's list of reads (including the S-744 edge kind).
pub type NeedIdx = usize;

/// Definitions the check cannot finish, and the reads that hold each up.
/// A definition held by an error alone has no entry in keys.
#[derive(Default)]
pub struct Held {
    pub defs: HashSet<DefId>,
    /// Direct steps to the pending reads, for positions and notes (§18.1).
    pub via: HashMap<DefId, BTreeSet<DefId>>,
    pub keys: HashMap<DefId, BTreeSet<NeedIdx>>,
}

#[derive(Default)]
struct Reach {
    unread: bool,
    via: BTreeSet<DefId>,
    keys: BTreeSet<NeedIdx>,
}

impl Reach {
    fn include(&mut self, held: &Held, id: DefId) {
        self.unread |= held.defs.contains(&id);
        if let Some(keys) = held.keys.get(&id) {
            self.via.insert(id);
            self.keys.extend(keys);
        }
    }
}

impl Analysis {
    /// The spans of the defs declared in `files` whose check depends on what
    /// the check did not read: a def the unread reaches through its declared
    /// types ([`Analysis::held`]), and a def whose body has an expression
    /// or a local of such a type, refers to such a def, or was not checked to
    /// its end (`complete == false`) or read what the check does not read
    /// ([`BodyInfo::read_unread`]), and an rt function an E0903 held back
    /// may be reported in ([`Self::rt_held`]).
    pub fn unread_users(&self, pkg: &Package, files: &[FileId]) -> Vec<Span> {
        let held = self.reached(false);
        let rt_held = self.rt_held(pkg);
        let mut out = Vec::new();
        for (i, def) in self.defs.iter().enumerate().filter(|(_, d)| files.contains(&d.span.file)) {
            let id = DefId(i as u32);
            if held.defs.contains(&id) || rt_held.contains(&id) {
                out.push(def.span);
            }
        }
        out
    }

    /// The defs the unread reaches: those read in part (S-260), whose
    /// derive list is not known (S-460), whose members and traits were not
    /// all read (S-850), that read a name held as an error
    /// (whether their check was held or not, [`Analysis::read_held`]) or rt
    /// functions whose calls are not all edges of the rt recursion
    /// ([`Self::rt_unread`]), and those whose declared types hold
    /// [`Ty::Error`], the type of an alias that read a held name
    /// ([`Self::held_alias_types`]) or a def it reaches. A fixed point: each
    /// round adds a def or a read to a def, or ends. Each read travels
    /// at most as many edges as there are defs. For unread_users a body
    /// alone is a final user (X-3); for fragments it stops callers too.
    pub fn held(&self) -> Held {
        self.reached(true)
    }

    /// Generated items (§11.6) need their flow's plan, both when
    /// propagating pending reads and when lowering a fragment.
    pub fn generating_flow(&self, id: DefId) -> Option<DefId> {
        self.def(id).owner.filter(|&owner| self.def(owner).as_flow().is_some())
    }

    fn reached(&self, fragment: bool) -> Held {
        // The checked base cannot depend on a new definition. Walking its
        // bodies here would read back all of std for a single failed unit.
        let defs = self
            .new_defs()
            .filter(|&id| {
                self.def(id).derives().is_none()
                    || self.rt_unread(id)
                    || self.partly_read(id)
                    || self.read_held.contains(&id)
                    || self.modules.unread_members(id, self.def(id))
            })
            .collect();
        let mut held = Held { defs, keys: HashMap::default(), via: HashMap::default() };
        for (i, n) in self.needs.iter().enumerate() {
            held.defs.insert(n.by);
            // Even a unit with another error keeps its own pending reads.
            held.keys.entry(n.by).or_default().insert(i);
        }
        let mut children = HashMap::default();
        if fragment {
            held.defs.extend(&self.import_cycle_decls);
            held.defs.extend(self.new_defs().filter(|&id| self.failures.failed(id) || self.const_in_import_cycle(id)));
            children = self.unit_children();
        }
        loop {
            let mut memo = self.held_alias_types();
            let mut more = Vec::new();
            let mut users = Vec::new();
            for id in self.new_defs() {
                let mut r = Reach::default();
                for t in self.declared_types(id) {
                    self.ty_reaches(t, &held, &mut memo, &mut r);
                }
                if fragment {
                    for &alias in self.alias_reads.borrow().get(&id).into_iter().flatten() {
                        r.include(&held, alias);
                    }
                    if let Some(owner) = self.def(id).owner {
                        r.include(&held, owner);
                    }
                    for &child in children.get(&id).into_iter().flatten() {
                        r.include(&held, child);
                    }
                    // Instance calls have no Target in the body.
                    if let Some(f) = self.flows.get(&id) {
                        for node in &f.nodes {
                            match node.kind {
                                PlanKind::Instance { callee, args: _, span: _ } => r.include(&held, callee),
                                PlanKind::Prev { ty, arg: _, init: _ }
                                | PlanKind::Delay { ty, arg: _, n: _, init: _ }
                                | PlanKind::Vdelay { ty, arg: _, d: _, max: _, init: _ } => {
                                    self.ty_reaches(ty, &held, &mut memo, &mut r);
                                }
                                PlanKind::Par {
                                    var: _,
                                    from: _,
                                    count: _,
                                    end: _,
                                    body: _,
                                    state: _,
                                    children: _,
                                    fields: _,
                                } => {}
                            }
                        }
                    }
                }
                let declared = r.unread;
                if let Some((b, complete)) = self.held_body(id) {
                    self.body_reaches(b, fragment, &held, &mut memo, &mut r);
                    if !complete || b.read_unread || r.unread {
                        // For lowering, even a body held by an error alone
                        // must stop all its transitive callers.
                        if fragment {
                            more.push((id, BTreeSet::new()));
                        } else {
                            users.push(id);
                        }
                    }
                }
                if !r.keys.is_empty() && self.held_error(id, held.keys.contains_key(&id), fragment) {
                    r.keys.clear();
                }
                if declared || !r.keys.is_empty() {
                    if fragment && !r.keys.is_empty() {
                        // The cycle goes through the flow, not a separate
                        // declaration for e.g. its Rendered (§11.6, S-173).
                        let via = r.via.into_iter().map(|d| self.generating_flow(d).unwrap_or(d));
                        held.via.insert(id, via.collect());
                    }
                    more.push((id, r.keys));
                }
            }
            let mut changed = false;
            for (id, keys) in more {
                changed |= held.defs.insert(id);
                if !keys.is_empty() {
                    let entry = held.keys.entry(id).or_default();
                    let before = entry.len();
                    entry.extend(keys);
                    changed |= entry.len() != before;
                }
            }
            if !changed {
                held.defs.extend(users);
                return held;
            }
        }
    }

    /// Every child depends on its owner. Only a child in the same unit
    /// (§18.1) also holds up the owner: a generated item or an attribute
    /// value, for example, but not a field default or a written member.
    fn unit_children(&self) -> HashMap<DefId, Vec<DefId>> {
        let mut children: HashMap<DefId, Vec<DefId>> = HashMap::default();
        for id in self.new_defs() {
            let d = self.def(id);
            if let Some(owner) = d.owner
                && (d.item.is_none() || d.item == self.def(owner).item)
            {
                children.entry(owner).or_default().push(id);
            }
        }
        children
    }

    fn held_body(&self, id: DefId) -> Option<(&BodyInfo, bool)> {
        self.bodies
            .get(&id)
            .map(|b| (b, b.complete))
            .or_else(|| self.flows.get(&id).map(|f| (&f.body, f.planned() && f.body.complete)))
    }

    // A constant can also refer back through a function, outside the
    // initializer graph of the names stage. E0310 covers that cycle too.
    fn const_in_import_cycle(&self, id: DefId) -> bool {
        let d = self.def(id);
        matches!(d.kind, DefKind::Const(_)) && self.import_cycles.contains(&d.module)
    }

    fn held_error(&self, id: DefId, waiting: bool, fragment: bool) -> bool {
        // A pending read can stop its own body without a diagnostic.
        self.failed.contains_key(&id)
            || self.failures.failed(id)
            || fragment && self.import_cycle_decls.contains(&id)
            || self.const_in_import_cycle(id)
            || !waiting && self.held_body(id).is_some_and(|(_, complete)| !complete)
    }

    /// An rt function whose calls are not all edges of the rt recursion: the
    /// rt stage did not check it ([`Analysis::rt_checked`]), or its body read
    /// what the check does not read (a call on a value of the error type,
    /// `v.f()`, has no callee, even in a body checked to its end). An E0903
    /// through it was held back (X-3/U1c/b, F1; S-776).
    fn rt_unread(&self, id: DefId) -> bool {
        self.rt_with_body(id) && (!self.rt_checked(id) || self.bodies.get(&id).is_some_and(|b| b.read_unread))
    }

    /// The rt functions that reach one of [`Self::rt_unread`] by the calls of
    /// the rt bodies (§10 rule 5): the E0903 held back is reported at the
    /// first call of its cycle, which may be in any of them, not only in a
    /// caller of it. The calls are the edges of the rt stage
    /// ([`crate::uses::rt_edges`]). A search back from those functions over
    /// the calls, each function and call once: O(V + E) for V functions and
    /// E calls, and it ends, as each function is pushed at most once.
    fn rt_held(&self, pkg: &Package) -> HashSet<DefId> {
        let mut callers: HashMap<DefId, Vec<DefId>> = HashMap::default();
        for (&id, b) in self.bodies.read_all().filter(|(id, _)| self.rt_with_body(**id)) {
            let Some(m) = module_of_def(pkg, self, id) else { continue };
            for (_, callee) in rt_edges(self, &m.parsed.ast, b) {
                callers.entry(callee).or_default().push(id);
            }
        }
        let mut todo: Vec<DefId> = (0..self.defs.len() as u32).map(DefId).filter(|&id| self.rt_unread(id)).collect();
        let mut held: HashSet<DefId> = todo.iter().copied().collect();
        while let Some(d) = todo.pop() {
            for &c in callers.get(&d).into_iter().flatten() {
                if held.insert(c) {
                    todo.push(c);
                }
            }
        }
        held
    }

    /// The types a def declares: of the parameters and the result, the
    /// fields, the variants, an alias, a constant, the type of an `impl`,
    /// the inputs and the output of a flow.
    fn declared_types(&self, id: DefId) -> Vec<TyId> {
        match &self.def(id).kind {
            DefKind::Fn(f) => f.params.iter().map(|p| p.ty).chain([f.ret]).collect(),
            DefKind::Struct(s) => match &s.fields {
                Fields::Named(fs) => fs.iter().map(|f| f.ty).collect(),
                Fields::Opaque => Vec::new(),
            },
            DefKind::Enum(e) => e.variants.iter().flat_map(|v| v.fields.iter().copied()).collect(),
            DefKind::Alias(t) => vec![*t],
            DefKind::Const(c) => vec![c.ty],
            DefKind::Impl(i) => vec![i.self_ty],
            DefKind::Flow(f) => f.inputs.iter().map(|i| i.ty).chain([f.out]).collect(),
            DefKind::Test { .. } | DefKind::Effect { .. } | DefKind::Unsupported(_) => Vec::new(),
        }
    }

    /// The start of the memo of [`Self::ty_reaches`]: the type of each alias
    /// of [`Analysis::read_held`] reaches. An alias is expanded where it is
    /// written, so no def of its users names it; they write its type. The
    /// same type written without the alias reaches too (the contract of the
    /// fix candidates only gets a little looser there).
    fn held_alias_types(&self) -> HashMap<TyId, Reach> {
        let alias = |d: &DefId| match &self.def(*d).kind {
            DefKind::Alias(t) => Some((*t, Reach { unread: true, ..Reach::default() })),
            _ => None,
        };
        self.read_held.iter().filter_map(alias).collect()
    }

    /// Include every reached definition, even after the first unread part.
    /// Interned types form no cycle; memo visits each once per round.
    fn ty_reaches(&self, ty: TyId, held: &Held, memo: &mut HashMap<TyId, Reach>, out: &mut Reach) {
        if !memo.contains_key(&ty) {
            let mut r = Reach::default();
            let t = self.types.get(ty);
            match t {
                Ty::Error => r.unread = true,
                Ty::Named(d, _) => r.include(held, *d),
                _ => {}
            }
            if let Some((_, parts)) = crate::ty::form_of(t) {
                for part in parts {
                    self.ty_reaches(part, held, memo, &mut r);
                }
            }
            memo.insert(ty, r);
        }
        let r = &memo[&ty];
        out.unread |= r.unread;
        out.keys.extend(&r.keys);
        out.via.extend(&r.via);
    }

    /// X-3 reads the expression and local types and the target defs. For
    /// lowering, include every type and def a body carries, even when an
    /// argument does not occur in the result (§18.1, R-611).
    fn body_reaches(
        &self,
        b: &BodyInfo,
        fragment: bool,
        held: &Held,
        memo: &mut HashMap<TyId, Reach>,
        out: &mut Reach,
    ) {
        let BodyInfo {
            expr_types,
            locals,
            targets,
            hole_targets,
            pat_consts,
            instances,
            views,
            discards,
            closure_rows,
            pat_locals: _,
            pat_ctors: _,
            captures: _,
            exits: _,
            neg_literals: _,
            planar: _,
            tries: _,
            pars: _,
            shown_asserts: _,
            diverging: _,
            heads: _,
            lits: _,
            complete: _,
            read_unread: _,
            drops: _,
            copied: _,
            outcomes: _,
            rewritten: _,
        } = b;
        for &t in expr_types.values().chain(locals.iter().map(|l| &l.ty)) {
            self.ty_reaches(t, held, memo, out);
        }
        for t in targets.values().chain(hole_targets.values()).chain(pat_consts.values()) {
            match *t {
                Target::Fn { def, of, inst: _ }
                | Target::Method { def, of, inst: _ }
                | Target::Const { def, of, inst: _ } => {
                    out.include(held, def);
                    if fragment && let Some(ty) = of {
                        self.ty_reaches(ty, held, memo, out);
                    }
                }
                Target::Variant { def, index: _ } => out.include(held, def),
                Target::Local(_) | Target::ConstParam(_) | Target::Panic | Target::Value => {}
            }
        }
        if fragment {
            // Not every instance has a Target (e.g. a struct literal).
            for Instance { def, args, span: _ } in instances {
                out.include(held, *def);
                for &ty in args {
                    self.ty_reaches(ty, held, memo, out);
                }
            }
            for View { to, mode: _, tail: _ } in views.values() {
                self.ty_reaches(*to, held, memo, out);
            }
            for Discard { tys, at: _, fields: _ } in discards.values() {
                for &ty in tys {
                    self.ty_reaches(ty, held, memo, out);
                }
            }
            for row in closure_rows.values() {
                match row {
                    RowFrom::Expected(ty) => self.ty_reaches(*ty, held, memo, out),
                    RowFrom::Written | RowFrom::NoneExpected | RowFrom::Joining | RowFrom::Unread => {}
                }
            }
        }
    }
}
