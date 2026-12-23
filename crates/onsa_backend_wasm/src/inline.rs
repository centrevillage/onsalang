//! Plan direct calls once, before assigning function indices.
use super::*;
use std::collections::HashSet;

// Include user filters (SVF 39, biquad 31) and math helpers so that
// performance doesn't depend on what else is in the same .wasm.
const SMALL: usize = 100;
// WebKit can leave large functions unoptimized.
const BUDGET: usize = 2_000;
// Even tiny flows can exhaust the engine stack when emitting a long chain.
const MAX_INLINE_DEPTH: usize = 64;

pub(super) struct Plan {
    pub pairs: HashSet<(FnId, FnId)>,
    pub keep: HashSet<FnId>,
}

#[derive(Default)]
struct Node {
    size: usize,
    depth: usize, // longest path of inlined calls below this function
    calls: Vec<(FnId, usize)>,
    sites: usize,
    seen: bool,
    done: bool,
}

pub(super) fn plan(m: &Module, reached: &Reach, roots: &[FnId], values: &function::Values) -> Plan {
    let roots: HashSet<_> = roots.iter().copied().collect();
    let ticks: HashSet<_> = m.flows.iter().map(|f| f.fns.tick).collect();
    let taken: HashSet<_> = values.table.keys().copied().collect();
    let mut keep: HashSet<_> = roots.union(&taken).copied().collect();
    let mut pairs = HashSet::new();

    // Bucket by callee, then transpose. Both ends are in Core order
    // and all calls of the same pair count against the budget together.
    let mut nodes: Vec<Node> = m.fns.iter().map(|_| Node::default()).collect();
    let mut callers = vec![vec![]; m.fns.len()];
    for &id in &reached.fns {
        if let Some(b) = &m.fn_(id).body {
            walk::built_block(b, &mut |e| {
                nodes[id.0 as usize].size += 1;
                if let ExprKind::Call { callee: Callee::Fn(g), .. } = e.kind {
                    callers[g.0 as usize].push(id);
                }
            });
        }
    }
    for &g in &reached.fns {
        let incoming = &callers[g.0 as usize];
        nodes[g.0 as usize].sites = incoming.len();
        for group in incoming.chunk_by(|a, b| a == b) {
            nodes[group[0].0 as usize].calls.push((g, group.len()));
        }
    }

    // Iterative DFS. At exit only back edges can still lack a size.
    let mut stack = vec![];
    for &root in &reached.fns {
        stack.push((root, false));
        while let Some((id, exit)) = stack.pop() {
            let i = id.0 as usize;
            if !exit {
                if nodes[i].seen {
                    continue;
                }
                nodes[i].seen = true;
                stack.push((id, true));
                stack.extend(nodes[i].calls.iter().rev().map(|&(g, _)| (g, false)));
                continue;
            }
            let mut size = nodes[i].size;
            let mut depth = 0;
            for &(g, count) in &nodes[i].calls {
                let f = m.fn_(g);
                let child = &nodes[g.0 as usize];
                if child.done
                    && child.depth < MAX_INLINE_DEPTH
                    && f.rt
                    && f.env == 0
                    && f.body.is_some()
                    && !roots.contains(&g)
                    && (ticks.contains(&g) || child.sites == 1 && !taken.contains(&g) || child.size <= SMALL)
                    && size + count * child.size <= BUDGET
                {
                    size += count * child.size;
                    depth = depth.max(1 + child.depth);
                    pairs.insert((id, g));
                } else {
                    keep.insert(g);
                }
            }
            nodes[i].size = size;
            nodes[i].depth = depth;
            nodes[i].done = true;
        }
    }
    Plan { pairs, keep }
}

impl Body<'_> {
    pub(super) fn inline(&mut self, id: FnId, args: &[Arg], dst: Option<Loc>, e: &Expr) -> Result {
        let m = self.cx.m;
        let a = &self.cx.values.calls[&id];
        let mut params = Vec::new();
        for ((x, how), arg) in a.arguments(args).zip(args) {
            let loc = if let Some(l) = self.argument_address(x, how)? {
                Some(l)
            } else if arg.mode == Mode::Borrow && m.tys.is_aggregate(x.ty) && is_place(x) {
                // Only borrowed aggregates can share a place (§5.2).
                Some(self.location(x)?)
            } else {
                let l = self.fresh(x.ty, x.span)?;
                self.build(l, x)?;
                l
            };
            params.push(loc);
        }
        let aggregate = m.tys.is_aggregate(e.ty);
        let ret = match dst {
            Some(d) if aggregate => Some(d),
            _ if a.sret.is_some() => Some(self.temp(e)),
            _ => self.fresh(e.ty, e.span)?,
        };

        // Evaluate arguments in the caller. Only now enter the callee's
        // frame. Its Exit is the nearest one until content closes it.
        let outer = (
            self.def,
            std::mem::take(&mut self.saved),
            std::mem::take(&mut self.split),
            std::mem::take(&mut self.locals),
            self.ret,
            self.ctl.take(),
            self.leaving.take(),
            self.fp,
            self.frame,
        );
        self.frame = &self.cx.frames[&id];
        if self.frame.size != 0 {
            self.fp = Reg::allocate(&mut self.types, I32);
        }
        self.content(id, &params, ret, None)?;
        (self.def, self.saved, self.split, self.locals, self.ret, self.ctl, self.leaving, self.fp, self.frame) = outer;
        if !aggregate && let Some(r) = ret {
            self.load(r);
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fmt::Write;

    #[test]
    fn flow_inline_depth() {
        onsa_diag::stack::run(|| {
            for branching in [false, true] {
                let mut src = String::from("flow g0(x: F32 at sample) -> F32 at sample { x }\n");
                for i in 1..=65 {
                    let mut body = format!("g{}~(x)", i - 1);
                    if branching {
                        writeln!(src, "flow k{i}(x: F32 at sample) -> F32 at sample {{ x }}").unwrap();
                        write!(body, " + k{i}~(x)").unwrap();
                    }
                    writeln!(src, "flow g{i}(x: F32 at sample) -> F32 at sample {{ {body} }}").unwrap();
                }
                let file = onsa_diag::FileId(0);
                let parsed = onsa_sema::parse_file(file, &src);
                let module = onsa_sema::Module::new(vec!["main".into()], file, src, parsed);
                let pkg = onsa_sema::Package::new("kit", vec![module], vec![]);
                let a = onsa_sema::analyze(&pkg);
                assert!(a.diagnostics.is_empty(), "{:?}", a.diagnostics);
                let m = lower(&pkg, &a).unwrap();
                let tick = |i| m.flows.iter().find(|f| f.name == format!("main.g{i}")).unwrap().fns.tick;
                for depth in [64, 65] {
                    let roots = [tick(depth)];
                    let p = plan(&m, &reach(&m, &roots), &roots, &function::Values::default());
                    for i in 1..=depth {
                        assert_eq!(p.pairs.contains(&(tick(i), tick(i - 1))), i <= 64, "g{i}");
                        assert_eq!(p.keep.contains(&tick(i - 1)), i == 65, "g{i}");
                    }
                }
            }
        });
    }
}
