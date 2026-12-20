//! The primitives the C backend provides (S-69 (3), spec §15.2), and the
//! check of a unit against them before it is generated.

use std::collections::{HashMap, HashSet};

use onsa_core::dump::type_name;
use onsa_core::prim::Prim;
use onsa_core::{CTy, FnId, GenericArg, ItemGraph, Module, Parts, TyKind, TypeDefKind, Types};
use onsa_diag::Diagnostic;
use onsa_diag::unsupported::Feature;
use onsa_diag::{Span, internal};

use crate::unsupported;

/// Whether the C backend provides `prim`: the one place that decides it
/// (D-15). A unit that reaches one it does not provide is E0200 before it
/// is generated ([`check`]).
pub(crate) fn supports(p: &Prim) -> bool {
    match p {
        Prim::BufFilled
        | Prim::BufZeroed
        | Prim::StrLen
        | Prim::AssertNear
        | Prim::Check
        | Prim::Gen(_)
        | Prim::BytesDefault => false,
        Prim::Math(..)
        | Prim::IntAbs(_)
        | Prim::IntMin(_)
        | Prim::IntMax(_)
        | Prim::NarrowParts { .. }
        | Prim::IntToFloat { .. }
        | Prim::FloatToFloat { .. }
        | Prim::TruncToInt { .. }
        | Prim::ToBits(_)
        | Prim::FromBits(_)
        | Prim::Parts(..)
        | Prim::DivEuclid(_)
        | Prim::RemEuclid(_)
        | Prim::IsNan(_)
        | Prim::IsFinite(_)
        | Prim::Len
        | Prim::Slice
        | Prim::Fill
        | Prim::AddFrom
        | Prim::CopyFrom => true,
    }
}

/// The E0200 of `prim`: `Buf` for buffer allocation, else the `std` declaration.
fn lacking(prim: &Prim, span: Span, ty: CTy) -> (Option<CTy>, Diagnostic) {
    if matches!(prim, Prim::BufFilled | Prim::BufZeroed) {
        return (Some(ty), unsupported(span, Feature::Buf, &[]));
    }
    match prim.std_name() {
        Some(name) => (None, unsupported(span, Feature::StdFn, &[&name])),
        None => internal::bug(Some(span), format!("the C backend lacks `{}`", prim.name())),
    }
}

pub(crate) fn unsupported_type(m: &Module, t: CTy) -> Option<Feature> {
    match m.tys.kind(t) {
        TyKind::Buf(_) => Some(Feature::Buf),
        TyKind::Struct(id) if matches!(m.ty(*id).kind, TypeDefKind::Opaque) => Some(Feature::OpaqueType),
        _ => None,
    }
}

type Missing = fn(&Module, CTy) -> Option<Feature>;

/// First need of each unsupported type. Walk named fields without recursion
/// (a function type can lead back to its owner). Reconstruct only bad paths.
fn needs(m: &Module, roots: impl Iterator<Item = (CTy, Span, bool)>, missing: Missing) -> Vec<(CTy, Diagnostic)> {
    let mut out = Vec::new();
    let mut seen = HashSet::new();
    let mut parent: HashMap<CTy, (CTy, Option<String>, Option<Span>)> = HashMap::new();
    let mut stack = Vec::new();
    for (root, at, is_expr) in roots {
        if Types::builtin(root).is_some() {
            continue;
        }
        stack.push((root, None));
        while let Some((t, step)) = stack.pop() {
            if !seen.insert(t) {
                continue;
            }
            if let Some(link) = step {
                parent.insert(t, link);
            }
            let kind = m.tys.kind(t);
            if let Some(feature) = missing(m, t) {
                let name = type_name(m, t);
                let mut d = match feature {
                    Feature::OpaqueType => unsupported(at, feature, &[&name]),
                    _ => unsupported(at, feature, &[]),
                };
                let (mut path, mut pos, mut part) = (Vec::new(), None, t);
                while let Some(&(base, ref field, loc)) = parent.get(&part) {
                    if let Some(field) = field {
                        path.push(field.as_str());
                    }
                    pos = pos.or(loc);
                    part = base;
                }
                if let Some(loc) = pos {
                    path.reverse();
                    d = d.with_note(loc, format!("`{}` contains `{name}` at `{}`", type_name(m, root), path.join(".")));
                } else if is_expr && root != t && feature == Feature::Buf {
                    d = d.with_note(at, format!("this expression has type `{}`", type_name(m, root)));
                }
                out.push((t, d));
            }
            if let TyKind::Struct(id) | TyKind::Enum(id) | TyKind::Ref(id) = kind {
                let start = stack.len();
                let mut field = |ty, name| {
                    let loc = m.field_spans.get(id).and_then(|v| v.get(stack.len() - start)).copied();
                    stack.push((ty, Some((t, Some(name), loc))));
                };
                match &m.ty(*id).kind {
                    TypeDefKind::Struct { fields } | TypeDefKind::Event { inputs: fields } => {
                        for (name, ty) in fields {
                            field(*ty, name.clone());
                        }
                    }
                    TypeDefKind::Enum { variants } => {
                        for (name, fields) in variants {
                            for (i, ty) in fields.iter().enumerate() {
                                field(*ty, format!("{name}.{i}"));
                            }
                        }
                    }
                    TypeDefKind::Opaque => {}
                }
                stack[start..].reverse();
            } else {
                for (i, ty) in kind.parts().enumerate() {
                    let index = matches!(kind, TyKind::Tuple(_)).then(|| i.to_string());
                    stack.push((ty, Some((t, index, None))));
                }
            }
        }
    }
    out
}

#[derive(Default)]
struct Uses {
    calls: Vec<(FnId, Span)>,
    via: Vec<FnId>,
    types: Vec<(CTy, Diagnostic)>,
    uses: Vec<(Option<CTy>, Diagnostic)>,
    drops: Vec<(CTy, Diagnostic)>,
}

/// Check the static build entries before generation (§15.2, S-1339).
pub(crate) fn check(m: &Module, roots: &[FnId], supports: fn(&Prim) -> bool, missing: Missing) -> Vec<Diagnostic> {
    let mut all = HashMap::new();
    let mut incoming: HashMap<FnId, Vec<FnId>> = HashMap::new();
    let mut written = Vec::new();
    let mut bad = HashMap::new();
    let mut work = Vec::new();
    let mut from_user = Vec::new();
    let mut constants = HashMap::new();
    let parts = Parts { tys: &m.tys, types: &m.types };
    for (id, sites, prims) in ItemGraph::build_sites(m, roots) {
        let def = m.fn_(id);
        let src = m.written.get(&id);
        let params = def
            .params
            .iter()
            .enumerate()
            .map(|(i, p)| (p.ty, src.and_then(|w| w.params.get(i)).copied().unwrap_or(def.span)));
        let ret = (def.ret, src.and_then(|w| w.ret).unwrap_or(def.span));
        let signature = params.chain([ret]).map(|(ty, at)| (ty, at, false));
        let exprs = sites.types.iter().map(|&(ty, at)| (ty, at, true));
        let locals = def.locals.iter().map(|l| (l.ty, def.span, false));
        let types = needs(m, signature.chain(exprs).chain(locals), missing);
        let mut u = Uses { types, calls: sites.calls.clone(), ..Default::default() };
        for &(c, at) in &sites.reads {
            if let Some(v) = m.const_value(c) {
                let fs = constants.entry(v).or_insert_with(|| m.values.fns(v, &mut HashSet::new()));
                u.calls.extend(fs.iter().map(|&f| (f, at)));
            }
        }
        if def.body.is_none() {
            u.uses.push((None, unsupported(def.span, Feature::TargetFn, &[&def.name])));
        }
        for ((prim, at), &ty) in prims.iter().zip(&sites.results) {
            if !supports(prim) {
                u.uses.push(lacking(prim, *at, ty));
            }
        }
        // An overwrite and the final scope exit can drop the same binding.
        // Keep its first drop for each type (R-589).
        let mut dropped = HashSet::new();
        u.via.extend(sites.drops.iter().filter_map(|d| d.2));
        for (place, at, _) in &sites.drops {
            let ty = parts.place(&def.locals, place).unwrap_or_else(|_| internal::bug(Some(*at), "invalid drop place"));
            let name = &def.locals[place.root().0 as usize].name;
            for (t, d) in needs(m, std::iter::once((ty, *at, false)), missing) {
                if dropped.insert((place.root(), t)) {
                    // Written names cannot start with an underscore (§2).
                    let note = if name.starts_with('_') {
                        "dropping a temporary value".to_owned()
                    } else {
                        format!("dropping `{name}`")
                    };
                    u.drops.push((t, d.with_note(*at, note)));
                }
            }
        }
        if src.is_some() {
            written.push(id);
            from_user.push(id);
        } else if !u.types.is_empty() || !u.uses.is_empty() || !u.drops.is_empty() {
            bad.insert(id, id);
            work.push(id);
        }
        for &callee in u.calls.iter().map(|c| &c.0).chain(&u.via) {
            incoming.entry(callee).or_default().push(id);
        }
        all.insert(id, u);
    }
    // Propagate a witness to unwritten callers, once per function even in
    // a cycle. Drops have their own site and are counted separately.
    while let Some(g) = work.pop() {
        let cause = bad[&g];
        for &f in incoming.get(&g).into_iter().flatten() {
            if !m.written.contains_key(&f)
                && let std::collections::hash_map::Entry::Vacant(e) = bad.entry(f)
            {
                e.insert(cause);
                work.push(f);
            }
        }
    }
    if !bad.is_empty() {
        let mut seen = HashSet::new();
        while let Some(f) = from_user.pop() {
            if seen.insert(f) {
                from_user.extend(&all[&f].via);
                from_user.extend(all[&f].calls.iter().map(|c| c.0));
            }
        }
        if let Some(&f) = bad.keys().filter(|f| !seen.contains(f)).min() {
            internal::bug(Some(m.fn_(f).span), "unsupported function without a written caller");
        }
    }
    reports(m, written, all, bad)
}

fn reports(m: &Module, written: Vec<FnId>, mut all: HashMap<FnId, Uses>, bad: HashMap<FnId, FnId>) -> Vec<Diagnostic> {
    let mut out = Vec::new();
    for id in written {
        let mut u = all.remove(&id).unwrap();
        let mut used: HashSet<_> = u.uses.iter().filter_map(|u| u.0).collect();
        for (g, at) in u.calls {
            if let Some(cause) = bad.get(&g) {
                let other = &all[cause];
                used.extend(other.types.iter().map(|t| t.0));
                let mut d = if let Some((_, d)) = other.types.first().or(other.drops.first()) {
                    d.clone()
                } else {
                    other.uses[0].1.clone()
                };
                d.span = at;
                d.notes.clear();
                u.uses.push((None, d));
            }
        }
        let dropped: HashSet<_> = u.drops.iter().map(|d| d.0).collect();
        let drops = u.drops.into_iter().filter(|d| !used.contains(&d.0));
        // Distinguish concrete types even at one written type parameter
        // when the driver merges identical diagnostics (§18.1).
        let types =
            u.types.into_iter().filter(|d| !used.contains(&d.0) && !dropped.contains(&d.0)).map(|(t, mut d)| {
                d.message.push_str(&format!(" (`{}`)", type_name(m, t)));
                (t, d)
            });
        let reports = u.uses.into_iter().map(|u| u.1).chain(drops.chain(types).map(|(_, d)| d));
        for mut d in reports {
            if d.feature == Some(Feature::Buf)
                && let Some((call, args)) = &m.written[&id].instance
            {
                let names: Vec<_> = args
                    .iter()
                    .map(|a| match a {
                        GenericArg::Ty(t) => type_name(m, *t),
                        GenericArg::Const(n) => n.to_string(),
                    })
                    .collect();
                d = d.with_note(*call, format!("instantiated here with [{}]", names.join(", ")));
            }
            out.push(d);
        }
    }
    out
}
