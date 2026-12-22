//! Plan direct calls once, before assigning function indices.
use super::*;
use std::collections::HashSet;

// Include user filters (SVF 39, biquad 31) and math helpers so that
// performance doesn't depend on what else is in the same .wasm.
const SMALL: usize = 100;
// WebKit can leave large functions unoptimized.
const BUDGET: usize = 2_000;

pub(super) struct Plan {
    pub pairs: HashSet<(FnId, FnId)>,
    pub keep: HashSet<FnId>,
}

#[derive(Default)]
struct Node {
    size: usize,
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
            for &(g, count) in &nodes[i].calls {
                let f = m.fn_(g);
                let child = &nodes[g.0 as usize];
                if child.done
                    && f.rt
                    && f.env == 0
                    && f.body.is_some()
                    && !roots.contains(&g)
                    && (ticks.contains(&g) || child.sites == 1 && !taken.contains(&g) || child.size <= SMALL)
                    && size + count * child.size <= BUDGET
                {
                    size += count * child.size;
                    pairs.insert((id, g));
                } else {
                    keep.insert(g);
                }
            }
            nodes[i].size = size;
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
            params.push(match how {
                Passing::Address => Some(self.location(x)?),
                Passing::Copy => {
                    let l = self.temp(x);
                    self.build(Some(l), x)?;
                    Some(l)
                }
                // Only borrowed aggregates are places (§5.2). Scalars
                // are evaluated by value, and move always needs a copy.
                Passing::Value
                    if arg.mode == Mode::Borrow
                        && m.tys.is_aggregate(x.ty)
                        && (walk::chain(x) || matches!(x.kind, ExprKind::Move(_))) =>
                {
                    Some(self.location(x)?)
                }
                Passing::Value => {
                    let l = self.fresh(x.ty, x.span)?;
                    self.build(l, x)?;
                    l
                }
            });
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
