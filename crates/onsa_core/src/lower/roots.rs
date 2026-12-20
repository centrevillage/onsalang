//! Isolate roots that depend on held definitions, both in type positions and in the final lowering.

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

impl<'a> Lowerer<'a> {
    /// Whether a batch that lowered stands for each of its roots alone: a
    /// hole, shared by its source position, can hide a failure of another.
    pub(super) fn independent(&self) -> bool {
        self.holes.is_empty()
    }

    pub(super) fn lower_batch(
        mut self,
        batch: &[(DefId, Root)],
        held: Option<&'a Held>,
    ) -> Result<Result<Self, RootOutcome>, LowerFailure> {
        self.held = held;
        let a = self.a;
        for &(id, root) in batch {
            let span = a.def(id).span;
            self.lower_item(span, |lw| match root {
                Root::Function => lw.fn_id(id, Vec::new(), span).map(drop),
                Root::Flow => lw.ensure_flow(FlowId::decl(id)).map(drop),
                Root::Constant => lw.const_id(id, Vec::new(), span).map(drop),
            })?;
        }
        self.lower_ready()
    }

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

    /// A limit escapes immediately (§18.1). A blocked module can have
    /// placeholders, so never pass it to completion.
    fn lower_ready(mut self) -> Result<Result<Self, RootOutcome>, LowerFailure> {
        self.lower_worklist()?;
        if self.blocked.is_empty() {
            return Ok(Ok(self));
        }
        self.blocked.sort_unstable();
        self.blocked.dedup();
        Ok(Err(RootOutcome::Blocked(self.blocked)))
    }
}

// S-1365: evaluate only instances reached from roots that
// lower successfully. Keep the diagnostics of the whole attempt, since
// instances can share holes there. A limit or internal error still escapes.
pub(super) fn for_evaluation(
    pkg: &Package,
    a: &Analysis,
    opts: &LowerOptions,
    flat: &[&Package],
    places: usize,
    held: Option<&Held>,
    mut ready: Vec<(DefId, Root)>,
) -> Result<Module, LowerFailure> {
    let (m, _) = retry(&mut ready, Vec::new(), |batch| {
        let lw = match Lowerer::new(pkg, a, opts, places).lower_batch(batch, held)? {
            Ok(lw) => lw,
            Err(stop) => return Ok(Err(stop)),
        };
        let independent = lw.independent();
        match diagnose(lw, opts, flat) {
            Err(LowerFailure::Diagnostics(ds)) => Ok(Err(RootOutcome::Stopped(ds))),
            result => result.map(|m| Ok((m, independent))),
        }
    })?;
    finish(m, opts)
}

/// Held includes callers and users of a held item,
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
    let mut attempt = |batch: &[(usize, &ConstKey)]| {
        let mut lw = Lowerer::new(pkg, a, opts, places);
        lw.held = Some(held);
        for &(i, key) in batch {
            let span = a.def(key.def).span;
            lw.lower_item(span, |lw| {
                let args = lw.generic_args(&a.const_args[key], &[], span)?;
                outcomes[i] = RootOutcome::Lowered(lw.const_id(key.def, args, span)?);
                Ok(())
            })?;
        }
        let lw = match lw.lower_ready()? {
            Ok(lw) => lw,
            Err(stop) => return Ok(Err(stop)),
        };
        let independent = lw.independent();
        complete(lw, opts, &flat).map(|m| Ok((m, independent)))
    };
    // A type-position round retains its per-root diagnostics (S-1363).
    let (module, stops) = isolate(&mut ready, |batch| match attempt(batch) {
        Err(LowerFailure::Diagnostics(ds)) => Ok(Err(RootOutcome::Stopped(ds))),
        result => result,
    })?;
    for ((i, _), stop) in stops {
        outcomes[i] = stop;
    }
    Ok(Fragment { module, roots: outcomes })
}

type Isolated<T, K> = (T, Vec<(K, RootOutcome)>);

/// Only on a stop, discard the attempt and isolate the stopped roots.
/// A success carries whether it can stand for all its individual roots.
/// Fragments also isolate diagnostics of completion. The whole package
/// completes only after selection.
pub(super) fn isolate<K: Copy, T>(
    ready: &mut Vec<K>,
    mut lower: impl FnMut(&[K]) -> Result<Result<(T, bool), RootOutcome>, LowerFailure>,
) -> Result<Isolated<T, K>, LowerFailure> {
    let stop = match lower(ready)? {
        Ok((t, _)) => return Ok((t, Vec::new())),
        Err(stop) => stop,
    };
    let mut stops = Vec::new();
    if ready.len() == 1 {
        stops.push((ready[0], stop));
        ready.clear();
    }
    retry(ready, stops, lower)
}

/// The combined attempt already failed. Only the surviving roots are
/// lowered together again, in their original order.
fn retry<K: Copy, T>(
    ready: &mut Vec<K>,
    mut stops: Vec<(K, RootOutcome)>,
    mut lower: impl FnMut(&[K]) -> Result<Result<(T, bool), RootOutcome>, LowerFailure>,
) -> Result<Isolated<T, K>, LowerFailure> {
    // Left half first: compact in place without touching untried roots.
    // A hole at one source position can hide another instance's failure.
    // Split those successes too. Only an original attempt (single root or
    // final batch) decides a limit; internal errors always escape.
    // Halving pays while few roots stop. A range that fails costs its roots
    // again, so once that comes to three times all of them, the rest are
    // tried one by one (measured: R-607).
    let (mut kept, mut retried) = (0, 0);
    let mut ranges = Vec::new();
    if !ready.is_empty() {
        ranges.push(0..ready.len());
    }
    while let Some(range) = ranges.pop() {
        if range.len() == 1 {
            let key = ready[range.start];
            if let Err(stop) = lower(&[key])? {
                stops.push((key, stop));
                continue;
            }
        } else {
            let mid = range.start + range.len() / 2;
            if range.len() == ready.len()
                || retried > 3 * ready.len()
                || match lower(&ready[range.clone()]) {
                    Ok(Ok((_, independent))) => !independent,
                    Ok(Err(_)) | Err(LowerFailure::Diagnostics(_)) => true,
                    Err(e) => return Err(e),
                }
            {
                retried += range.len();
                ranges.push(mid..range.end);
                ranges.push(range.start..mid);
                continue;
            }
        }
        let len = range.len();
        ready.copy_within(range, kept);
        kept += len;
    }
    ready.truncate(kept);
    match lower(ready)? {
        Ok((t, _)) => Ok((t, stops)),
        Err(RootOutcome::Stopped(ds)) => Err(LowerFailure::Diagnostics(ds)),
        _ => onsa_diag::internal::bug(None, "a root blocked only in the combined lowering"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn retry_splits_a_success_with_a_shared_hole() {
        let mut ready = vec![0, 1, 2, 3, 4, 5];
        let (kept, stops) = retry(&mut ready, Vec::new(), |batch| match batch {
            [0, 1, 2] => Ok(Ok((batch.to_vec(), false))),
            [1] | [4] => Ok(Err(RootOutcome::Blocked(vec![DefId(batch[0])]))),
            [1, 2] | [3, 4, 5] | [4, 5] => Ok(Err(RootOutcome::Blocked(vec![]))),
            _ => Ok(Ok((batch.to_vec(), true))),
        })
        .unwrap();
        assert_eq!(kept, [0, 2, 3, 5]);
        assert_eq!(stops.len(), 2);
        for ((key, outcome), expected) in stops.into_iter().zip([1, 4]) {
            assert_eq!(key, expected);
            assert!(matches!(outcome, RootOutcome::Blocked(ds) if ds == [DefId(key)]));
        }
    }

    /// R-613 (§6.6, §11.6, §12.4): every reader sees the same complete
    /// state. The block binding of an unsupported type stops its flow once,
    /// at the binding (S-67), even through an instance of it.
    #[test]
    fn flow_state_at_its_first_read() {
        let read = "const K: F32 = {\n  let _ = f.init(8.0)\n  1.0\n}";
        let readers = [
            read,
            "const K: F32 = {\n  let s = f.init(8.0)\n  let _ = move s\n  1.0\n}",
            "const K: F32 = (fn() -> F32 {\n  let _ = f.init(8.0)\n  1.0\n}).()",
            "pub struct C { k: F32 = (1.0, f.init(8.0)).0 }",
            "pub fn r() { let _ = f.init(8.0) }",
            "test \"r\" { let _ = f.init(8.0) }",
            &format!("flow r(x: F32 at sample) -> F32 at sample {{ x + K }}\n{read}"),
            "const K: F32 = (1.0, r.init(8.0)).0\nflow r(x: F32 at sample) -> F32 at sample { f~(x, true) }",
        ];
        let bad = "let p: Option[Ptr[U32]] = if b { None } else { None }\n  \
                   if x > 0.0 { match p { Some(_) => x, None => 0.0 } } else { x }";
        for (body, extra) in [
            ("x", ""),
            ("delay~(x, 2)", ""),
            ("let a = par~ i in 0 ..< 2 { prev~(x) }\n  a[0] + a[1]", ""),
            ("h~(x)", "flow h(x: F32 at sample) -> F32 at sample { prev~(x) }\n"),
            (bad, ""),
        ] {
            let flow = format!("flow f(x: F32 at sample, b: Bool at block) -> F32 at sample {{\n  {body}\n}}\n{extra}");
            // Every reader with the state of a delay; the others by the first two.
            for reader in &readers[..if body.starts_with("delay") { readers.len() } else { 2 }] {
                for src in [format!("{reader}\n{flow}\n"), format!("{flow}\n{reader}\n")] {
                    // A function or test normally waits until after all flow roots.
                    // Lower the reader alone as well, so it can really be first.
                    let (_, pkg, a) = crate::tests::checked(&src);
                    let opts = LowerOptions::default();
                    let result = if src.starts_with(&flow) {
                        lower(&pkg, &a)
                    } else {
                        let reader = a
                            .defs
                            .iter()
                            .enumerate()
                            .find_map(|(i, d)| {
                                if !a.modules.is_own(d.module) {
                                    return None;
                                }
                                let root = match &d.kind {
                                    DefKind::Test { .. } => Root::Function,
                                    DefKind::Fn(f) if f.body.is_some() => Root::Function,
                                    DefKind::Flow(_) if d.name == "r" => Root::Flow,
                                    DefKind::Const(c) if c.value.is_some() => Root::Constant,
                                    _ => return None,
                                };
                                Some((DefId(i as u32), root))
                            })
                            .expect("a reader");
                        let lw = Lowerer::new(&pkg, &a, &opts, pkg.modules[0].parsed.places())
                            .lower_batch(&[reader], None)
                            .unwrap()
                            .ok()
                            .unwrap();
                        complete(lw, &opts, &onsa_sema::flatten(&pkg))
                    };
                    if body == bad {
                        let Err(LowerFailure::Diagnostics(ds)) = result else { panic!("{src}") };
                        assert_eq!(ds.len(), 1, "{src}\n{ds:?}");
                        assert_eq!(ds[0].code, onsa_diag::Code::E0200);
                        assert_eq!(ds[0].span.start as usize, src.find("p: Option").unwrap());
                        assert_eq!(ds[0].message, "this version does not support `Ptr` (FFI)");
                        continue;
                    }
                    let m = result.unwrap();
                    let name = if reader.contains("f~(x, true)") { "t.f.__at_xi" } else { "t.f" };
                    let f = m.flows.iter().find(|f| f.name == name).unwrap();
                    let count = 1 + usize::from(body.contains("par~"));
                    assert_eq!(f.states.len(), count, "{src}");
                    for (id, known) in &f.states {
                        let state = m.ty(*id);
                        assert_eq!(m.types.iter().filter(|t| t.name == state.name).count(), 1, "{src}");
                        let TypeDefKind::Struct { fields } = &state.kind else { panic!("{src}") };
                        assert_eq!(fields.len(), known.len(), "{src}");
                    }
                }
            }
        }
        // The flows a flow runs come first, as their calls are written.
        let src = "flow f(x: F32 at sample) -> F32 at sample {\n  let a = par~ i in 0 ..< 2 { g~(x) }\n  \
                   a[0] + h~(x)\n}\nflow h(x: F32 at sample) -> F32 at sample { prev~(x) }\n\
                   flow g(x: F32 at sample) -> F32 at sample { prev~(x) }\n";
        let flows: Vec<_> = crate::tests::core(src).flows.into_iter().map(|f| f.name).collect();
        assert_eq!(flows, ["t.g", "t.h", "t.f"]);
        // g needs h's state, while h reads L, whose f reads K.
        let src = "const K: F32 = (2.0, g.init(8.0)).0\n\
                   flow f(x: F32 at sample) -> F32 at sample { x + K }\n\
                   flow g(x: F32 at sample) -> F32 at sample { h~(x) }\n\
                   flow h(x: F32 at sample) -> F32 at sample { x + L }\n\
                   const L: F32 = (1.0, f.init(8.0)).0\n";
        assert_eq!(crate::tests::core(src).flows.len(), 3);
    }

    #[test]
    fn constant_dependencies_stopped_by_a_type_leave_one_hole_per_pattern() {
        let k = "const K: U32 = \"abc\".len()\n";
        let uses =
            "const A: U32 = match U32.ONE { K => 0, _ => 1 }\nconst B: U32 = match U32.ZERO { K => 1, _ => 2 }\n";
        for src in [format!("{k}{uses}"), format!("{uses}{k}")] {
            let (_, pkg, a) = crate::tests::checked(&src);
            let roots: Vec<_> = a
                .defs
                .iter()
                .enumerate()
                .filter(|(_, d)| a.modules.is_own(d.module))
                .map(|(i, _)| (DefId(i as u32), Root::Constant))
                .collect();
            let lw = Lowerer::new(&pkg, &a, &LowerOptions::default(), pkg.modules[0].parsed.places())
                .lower_batch(&roots, None)
                .unwrap()
                .ok()
                .unwrap();
            assert_eq!(lw.unsupported.len(), 1);
            assert_eq!(lw.holes.iter().filter(|h| matches!(h, Hole::Pat(..))).count(), 2);
        }
    }

    #[test]
    fn whole_lowering_isolates_a_root_blocked_by_a_derived_default() {
        let (_, pkg) = crate::tests::package(
            "fn shared(x: U32) -> U32 { x + 1 }\n\
             pub fn left() -> U32 { shared(1) }\n\
             fn bad() -> U32 { true }\n\
             pub struct S: Default { k: U32 = bad() }\n\
             pub fn blocked() -> S { S.default() }\n\
             pub fn right() -> U32 { shared(2) }\n",
        );
        let a = onsa_sema::analyze(&pkg);
        let held = a.held();
        let blocked = a.defs.iter().position(|d| d.name == "blocked").unwrap();
        assert!(!held.defs.contains(&DefId(blocked as u32)));
        let m = lower_selected(&pkg, &a, &LowerOptions::default(), Some(&held), None).unwrap();
        assert!(m.consts.is_empty());
        assert_eq!(m.fns.iter().map(|f| f.name.as_str()).collect::<Vec<_>>(), ["t.shared", "t.left", "t.right"]);
    }

    #[test]
    fn evaluation_excludes_a_stopped_root_and_its_callers() {
        let (_, pkg, a) = crate::tests::checked(
            "fn bad() -> U32 { \"abc\".len() }\n\
             fn caller() -> U32 { bad() }\n\
             const LOST: U32 = 0 - 1 + caller()\n\
             const KEEP: U32 = 1 / 0\n",
        );
        let mut saved = Vec::new();
        let m = lower_selected(&pkg, &a, &LowerOptions::default(), None, Some(&mut saved)).unwrap();
        assert_eq!(saved.len(), 1);
        assert_eq!(saved[0].code, onsa_diag::Code::E0200);
        assert!(m.fns.is_empty());
        assert_eq!(m.consts.len(), 1);
        assert_eq!(a.def(m.consts[0].decl).name, "KEEP");
    }

    #[test]
    fn evaluation_keeps_the_other_instance() {
        let (_, pkg, a) = crate::tests::checked(
            "fn size[T]() -> U32 { 0 }\n\
             const BAD: U32 = size::[Str]()\n\
             const GOOD: U32 = size::[U32]() - 1\n",
        );
        let mut saved = Vec::new();
        let m = lower_selected(&pkg, &a, &LowerOptions::default(), None, Some(&mut saved)).unwrap();
        assert_eq!(saved.len(), 1);
        assert_eq!(saved[0].code, onsa_diag::Code::E0200);
        assert_eq!(m.fns.len(), 1);
        assert_eq!(m.consts.len(), 1);
        assert_eq!(a.def(m.consts[0].decl).name, "GOOD");
    }

    #[test]
    fn evaluation_stops_at_the_instance_limit() {
        let (_, pkg, a) = crate::tests::checked("const UNDER: U32 = 0 - 1\nfn bad(s: Str) {}\nfn f() {}\nfn g() {}\n");
        let mut saved = Vec::new();
        let opts = LowerOptions { instance_limit: 2, ..Default::default() };
        let result = lower_selected(&pkg, &a, &opts, None, Some(&mut saved));
        assert!(
            matches!(result, Err(LowerFailure::Diagnostics(ds)) if ds.len() == 1 && ds[0].code == onsa_diag::Code::E0423)
        );
        assert!(saved.is_empty());
    }

    #[test]
    fn a_fragment_separates_lowered_blocked_and_stopped_roots() {
        let (_, pkg, a) = crate::tests::checked(
            "const A: U32 = 2 + 2\n\
             const B: U32 = get()\n\
             fn get() -> U32 {\n  let x: [F32; A] = [0.0; 4]\n  x.len()\n}\n\
             const C: U32 = {\n  let x = \"abc\".len()\n  x + 1\n}\n\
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
            matches!(&f.roots[2], RootOutcome::Stopped(ds) if ds.len() == 1 && ds[0].feature == Some(Feature::SharedTypes))
        );
    }
}
