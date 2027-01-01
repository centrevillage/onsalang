//! Match two placed plans (tools §2, S-1507, S-1522).
use crate::flow_plan::{Body, FlowPlan, Head, Kind, Link, Row};
use onsa_sema::flow::{Counter, Part, Port};
use onsa_sema::flow_names::Modifier;
use std::cmp::Reverse;
use std::collections::{BTreeMap, HashMap};

/// Apply only if the playing plan has id `from` and the replacement has id `to`.
/// Run the new state's `_init`. If the playing state is poisoned or uninitialized
/// (`_process` returned 1, §14.2), skip the map and start from that initial state.
///
/// Otherwise process `copies` in sequence, reading
/// `size` bytes from the old region and writing them to the new one. With
/// `below`, copy only if those old bytes as an unsigned little-endian integer
/// are strictly less than the bound. Equal delay types have equal lengths,
/// so the write index stays in range and travels with the buffer.
/// Destinations are disjoint and row order carries no meaning.
/// `old_bulk` and `new_bulk` select the source and destination regions (false for fast,
/// true for bulk). `old` and `new` are byte offsets from the start of each region.
/// If both plans are unchanged from `audition`, each copy fits in both regions
/// and the caller need not check the bounds.
#[derive(Debug, serde::Serialize)]
pub struct StateMap {
    pub from: String,
    pub to: String,
    pub copies: Vec<StateCopy>,
    /// Outermost unmatched parts in source order (§11.6), for display only.
    /// This list is static. More parts may start fresh at run time.
    pub init: Vec<String>,
}

#[derive(Debug, serde::Serialize)]
pub struct StateCopy {
    /// Copy only if all these bytes in the old fast region are nonzero.
    pub ready: Vec<u32>,
    pub old_bulk: bool,
    pub old: u32,
    pub new_bulk: bool,
    pub new: u32,
    pub size: u32,
    pub below: Option<u32>,
}

const MAX_COPIES: usize = 100_000;

// For position only. Text can pair calls even if a name now resolves
// to a different declaration. Reject that pair later, without retrying.
#[derive(PartialEq, Eq, PartialOrd, Ord)]
enum Role<'a> {
    Named,
    Hoist,
    Prev,
    Delay,
    Vdelay,
    Call(&'a str),
    Par(bool),
}

fn role<'a>(plan: &'a FlowPlan, row: &Row) -> Option<Role<'a>> {
    Some(match row.kind {
        Kind::Input(_, true) | Kind::Let(_, true) => Role::Named,
        Kind::Hoist(_, true) => Role::Hoist,
        Kind::Node(Head::Prev, _) => Role::Prev,
        Kind::Node(Head::Delay(_), _) => Role::Delay,
        Kind::Node(Head::Vdelay(_), _) => Role::Vdelay,
        Kind::Node(Head::Child(i), _) => Role::Call(plan.bodies[i].flow.as_deref()?),
        Kind::Node(Head::Par { state, .. }, _) => Role::Par(state),
        _ => return None,
    })
}

// Token ranges are nested or disjoint. A head and its hoist can share
// a range. Each range scan costs at most the length of the text it matches.
fn expressions(body: &Body) -> BTreeMap<(usize, usize, bool), usize> {
    let mut sites = BTreeMap::new();
    for (i, row) in body.rows.iter().enumerate() {
        if let Some((start, len)) = row.text
            && !matches!(row.kind, Kind::Hoist(_, false))
        {
            sites.insert((start, len, matches!(row.kind, Kind::Hoist(..))), i);
        }
    }
    sites
}

fn pairs(old: &FlowPlan, a: &Body, new: &FlowPlan, b: &Body) -> Vec<Option<usize>> {
    let mut used = vec![false; a.rows.len()];
    let mut source = vec![None; b.rows.len()];
    let left = expressions(a);
    let right = expressions(b);
    let mut by_text = BTreeMap::new();
    for (&(start, len, h), &i) in left.iter().rev() {
        let key = (&a.rows[i].key, &a.tokens[start..start + len], h);
        by_text.entry(key).or_insert_with(Vec::new).push((start, i));
    }

    let mut order: Vec<_> = right.keys().map(|&(s, n, h)| (Reverse(n), s, h)).collect();
    order.sort_unstable();
    for (Reverse(len), start, h) in order {
        let j = right[&(start, len, h)];
        if source[j].is_some() {
            continue;
        }
        let key = (&b.rows[j].key, &b.tokens[start..start + len], h);
        let Some(queue) = by_text.get_mut(&key) else { continue };
        let Some((base, _)) = std::iter::from_fn(|| queue.pop()).find(|&(_, i)| !used[i]) else { continue };
        for (&(s, n, hoist), &k) in right.range((start, 0, false)..(start + len, 0, false)) {
            if s + n <= start + len
                && let Some(&i) = left.get(&(base + (s - start), n, hoist))
                && !used[i]
                && source[k].is_none()
            {
                source[k] = Some(i);
                used[i] = true;
            }
        }
    }

    // Named values have no path. Every other group here is the
    // remainder after matching equal text.
    let mut groups = BTreeMap::new();
    for (side, plan, body) in [(0, old, a), (1, new, b)] {
        for (i, row) in body.rows.iter().enumerate() {
            if (side == 0 && used[i]) || (side == 1 && source[i].is_some()) {
                continue;
            }
            if let Some(kind) = role(plan, row) {
                let key = (&row.key, &row.path, kind);
                groups.entry(key).or_insert_with(|| [vec![], vec![]])[side].push((row.text, i));
            }
        }
    }
    for [mut x, mut y] in groups.into_values() {
        if x.len() != y.len() {
            continue;
        }
        x.sort_unstable();
        y.sort_unstable();
        for ((_, i), (_, j)) in x.into_iter().zip(y) {
            source[j] = Some(i);
        }
    }
    source
}

// Map new chain indices to old ones. Gather conditions use a chain
// position, while a boundary has an index among both kinds of boundary.
struct Links {
    positions: HashMap<u32, u32>,
    bounds: HashMap<u32, u32>,
    guards: bool,
    branch: (Option<u32>, Option<u32>),
}

fn branch(chain: &[Link]) -> Option<u32> {
    if let Some(Link::Branch(g)) = chain.last() { Some(*g) } else { None }
}

fn links(a: &[Link], b: &[Link]) -> Links {
    let kind = |l: &Link| match l {
        Link::When(_) => Some(Modifier::When),
        Link::Boundary { modifier, .. } => Some(*modifier),
        Link::ResetIf => Some(Modifier::ResetIf),
        Link::Branch(_) => None,
    };
    let branch = (branch(b), branch(a));
    let mut map = Links { positions: HashMap::new(), bounds: HashMap::new(), guards: false, branch };
    for m in Modifier::ALL {
        let indices =
            |c: &[Link]| (0u32..).zip(c).filter(|(_, l)| kind(l) == Some(m)).map(|(i, _)| i).collect::<Vec<_>>();
        let (old, new) = (indices(a), indices(b));
        if old.len() != new.len() {
            continue;
        }
        if m == Modifier::When {
            map.guards = true;
        }
        for (i, j) in old.into_iter().zip(new) {
            map.positions.insert(j, i);
            if let (Link::Boundary { bound: x, .. }, Link::Boundary { bound: y, .. }) = (&a[i as usize], &b[j as usize])
            {
                map.bounds.insert(*y, *x);
            }
        }
    }
    map
}

impl Links {
    fn part(&self, p: Part) -> Option<Part> {
        Some(match p {
            Part::W => p,
            Part::Count(i) if Some(i) == self.branch.0 => Part::Count(self.branch.1?),
            Part::On(_) | Part::Count(_) | Part::Held(_) if self.guards => p,
            Part::Deal(i) => Part::Deal(*self.bounds.get(&i)?),
            Part::Gather { bound, port } => {
                let port = match port {
                    Port::Cond(i) => Port::Cond(*self.positions.get(&i)?),
                    Port::Input(_) => port,
                };
                Part::Gather { bound: *self.bounds.get(&bound)?, port }
            }
            _ => return None,
        })
    }
}

fn pieces(body: &Body, i: usize) -> impl Iterator<Item = (Part, &Row)> {
    body.rows[i + 1..].iter().map_while(move |r| match r.kind {
        Kind::Piece(head, p) if head == i => Some((p, r)),
        _ => None,
    })
}

fn same(a: &Row, b: &Row) -> bool {
    a.ty == b.ty && a.shape == b.shape && a.size == b.size
}

struct Visit<'a> {
    old: Option<&'a Row>,
    new: &'a Row,
    before: Driver,
    after: Driver,
    same_chain: bool,
    branch: Option<(Part, &'a Row, Option<u32>)>,
}

#[derive(Default)]
struct Driver {
    // Innermost when or branch, and the old source of its count.
    guard: Option<Part>,
    offset: Option<u32>,
    boundary: bool,
    uncounted_branch: bool,
}

impl Driver {
    fn new(chain: &[Link], body: &Body, i: usize) -> Self {
        let uncounted_branch = branch(chain).is_some_and(|g| !pieces(body, i).any(|(p, _)| p == Part::Count(g)));
        let mut driver = Self { uncounted_branch, ..Self::default() };
        for link in chain {
            match link {
                Link::Branch(_) if uncounted_branch => continue,
                Link::When(g) | Link::Branch(g) => {
                    driver.guard = Some(Part::Count(*g));
                    break;
                }
                Link::Boundary { .. } => driver.boundary = true,
                Link::ResetIf => {}
            }
        }
        driver
    }

    fn source(&self, parent: Option<u32>, src: Base) -> Option<u32> {
        match self.guard {
            Some(_) => self.offset.map(|offset| src[0] + offset),
            None => parent,
        }
    }
}

#[derive(Default)]
struct Matches<'a> {
    values: Vec<(&'a Row, &'a Row)>,
    children: Vec<Visit<'a>>,
    // A fresh component, or a matched child to inspect for fresh parts.
    display: Vec<(&'a Row, Option<&'a Row>)>,
}

// No old body still requires a walk for counters of newly added children.
fn compare<'a>(old: &'a FlowPlan, a: Option<&'a Body>, new: &'a FlowPlan, b: &'a Body) -> Matches<'a> {
    let mut out = Matches::default();
    let source = a.map(|a| pairs(old, a, new, b));
    for (j, y) in b.rows.iter().enumerate() {
        let src = a.zip(source.as_ref()).and_then(|(a, s)| Some((a, s[j]?)));
        let Kind::Node(head, chain) = &y.kind else {
            if let Some((a, i)) = src
                && same(&a.rows[i], y)
            {
                out.values.push((&a.rows[i], y));
            } else if matches!(y.kind, Kind::Let(_, true)) {
                out.display.push((y, None));
            }
            continue;
        };
        let after = Driver::new(chain, b, j);
        let branch =
            branch(chain).and_then(|g| pieces(b, j).find(|(p, _)| *p == Part::Count(g)).map(|(p, y)| (p, y, None)));
        let mut visit = Visit { old: None, new: y, before: Driver::default(), after, same_chain: false, branch };
        if let Some((a, i, x)) = src.map(|(a, i)| (a, i, &a.rows[i]))
            && let Kind::Node(other, prev) = &x.kind
            && role(old, x) == role(new, y)
            && (y.kind.child().is_some() || (head == other && same(x, y)))
        {
            if y.kind.child().is_none() {
                out.values.push((x, y));
            }
            visit.old = Some(x);
            // Adding a trailing reset does not move any boundary.
            let frames = |links: &[Link]| {
                links.iter().rposition(|l| !matches!(l, Link::ResetIf | Link::Branch(_))).map_or(0, |i| i + 1)
            };
            visit.same_chain = prev[..frames(prev)] == chain[..frames(chain)];
            let mapping = links(prev, chain);
            let fields: HashMap<_, _> = pieces(a, i).collect();
            visit.before = Driver::new(prev, a, i);
            visit.before.offset = visit.before.guard.and_then(|p| fields.get(&p)).map(|r| r.offset);
            for (p, t) in pieces(b, j) {
                if let Some(s) = mapping.part(p).and_then(|k| fields.get(&k))
                    && same(s, t)
                {
                    if Some(p) == mapping.branch.0.map(Part::Count) {
                        visit.branch = Some((p, t, Some(s.offset)));
                        continue;
                    }
                    out.values.push((s, t));
                    if Some(p) == visit.after.guard {
                        visit.after.offset = Some(s.offset);
                    }
                }
            }
        }
        if y.kind.component() && (visit.old.is_none() || y.kind.child().is_some()) {
            out.display.push((y, visit.old));
        }
        if y.kind.child().is_some() {
            out.children.push(visit);
        }
    }
    out
}

// Follow matched children once per name, independent of the walk for clocks.
// One extra replica makes every stateful head in its body fresh at least once.
fn fresh_names(new: &FlowPlan, cache: &HashMap<(Option<usize>, usize), Matches<'_>>) -> Vec<String> {
    let mut names = vec![];
    let mut stack = vec![(String::new(), cache[&(Some(0), 0)].display.iter())];
    while let Some((prefix, rows)) = stack.last_mut() {
        let Some(&(y, old)) = rows.next() else {
            stack.pop();
            continue;
        };
        let name = format!("{prefix}{}", y.name);
        if let Some((i, m)) = old.and_then(|r| r.kind.child()) {
            let (j, n) = y.kind.child().unwrap();
            if m < n {
                for r in &new.bodies[j].rows {
                    if r.kind.component() {
                        names.push(format!("{name}.{}", r.name));
                    }
                }
            } else if n > 0 {
                stack.push((format!("{name}."), cache[&(Some(i), j)].display.iter()));
            }
        } else {
            names.push(name);
        }
    }
    // A stored let precedes the nodes in its initializer (§12.4).
    let mut seen = std::collections::HashSet::new();
    names.retain(|n| !n.match_indices('.').any(|(i, _)| seen.contains(&n[..i])) && seen.insert(n.clone()));
    names
}

type Base = [u32; 2];

fn base(parent: Base, r: &Row) -> Base {
    [parent[0] + r.offset, parent[1] + r.bulk_offset.unwrap_or(0)]
}

#[derive(Clone, Default)]
struct Run {
    old: Option<usize>,
    new: usize,
    src: Base,
    dst: Base,
    count: u32,
    old_clock: Option<u32>,
    clock: Option<u32>,
    time: Option<Option<u32>>, // None starts at zero. Some(None) needs a boundary calculation.
    ready: Vec<u32>,
    clock_depth: usize, // Prefix of ready enclosing the clock source.
}

fn tick(b: &Body) -> Option<&Row> {
    b.rows.first().filter(|r| r.kind == Kind::Tick)
}

impl StateMap {
    fn push(&mut self, old_bulk: bool, old: u32, y: &Row, dst: Base, ready: &[u32]) -> Option<()> {
        if self.copies.len() >= MAX_COPIES {
            return None;
        }
        self.copies.push(StateCopy {
            ready: ready.to_vec(),
            old_bulk,
            old,
            new_bulk: y.bulk,
            new: dst[y.bulk as usize] + y.offset,
            size: y.size,
            below: y.below,
        });
        Some(())
    }
}

/// Absolute byte copies to apply over a freshly initialized state.
/// None means the entire new state must start fresh (S-1522).
pub fn state_map(old: &FlowPlan, new: &FlowPlan) -> Option<StateMap> {
    // Until U5, even an unchanged child cannot be matched through an inner binding.
    if old.bodies.iter().chain(&new.bodies).any(|b| b.inner_lets) {
        return None;
    }
    let mut map = StateMap { from: old.id.clone(), to: new.id.clone(), copies: vec![], init: vec![] };
    let mut cache = HashMap::new();
    let old_clock = tick(&old.bodies[0]).map(|r| r.offset);
    let root = Run {
        old: Some(0),
        new: 0,
        src: [0; 2],
        dst: [0; 2],
        count: 1,
        old_clock,
        time: old_clock.map(Some),
        clock: old_clock.filter(|_| tick(&new.bodies[0]).is_some()),
        ..Run::default()
    };
    let mut work = vec![(root, None)];
    while let Some((run, before)) = work.pop() {
        // A replica and all its descendants produced no copies. All
        // remaining replicas in this run have the same matches and clock.
        if before == Some(map.copies.len()) {
            continue;
        }
        let start = map.copies.len();
        let Run { old: id, new: j, src, dst, count, old_clock, clock, time, ref ready, clock_depth } = run;
        let a = id.map(|i| &old.bodies[i]);
        let b = &new.bodies[j];
        let matches = cache.entry((id, j)).or_insert_with(|| compare(old, a, new, b));
        if j == 0
            && tick(b).is_some()
            && let Some(x) = old.bodies[0].rows.get(1).filter(|r| r.kind == Kind::TickHi)
            && let Some(y) = b.rows.get(1).filter(|r| r.kind == Kind::TickHi)
        {
            map.push(false, x.offset, y, dst, &[])?;
        }
        if (j == 0 || b.counter == Counter::Tick)
            && let (Some(offset), Some(y)) = (clock, tick(b))
        {
            map.push(false, offset, y, dst, &ready[..clock_depth])?;
        }
        // Advance in both regions independently. Never queue an array's
        // worth of work before consulting the limit.
        if count > 1 {
            let mut next = Run { count: count - 1, ..run.clone() };
            if let Some(a) = a {
                next.src = [src[0] + a.fast, src[1] + a.bulk];
            }
            next.dst = [dst[0] + b.fast, dst[1] + b.bulk];
            work.push((next, Some(start)));
        }
        for &(x, y) in &matches.values {
            map.push(x.bulk, src[x.bulk as usize] + x.offset, y, dst, ready)?;
        }
        for v in &matches.children {
            let (k, n) = v.new.kind.child()?;
            let prev = v.old.and_then(|r| r.kind.child());
            let common = prev.map_or(0, |(_, m)| m.min(n));
            let from = v.old.map_or([0; 2], |r| base(src, r));
            let to = base(dst, v.new);
            let target = &new.bodies[k];
            // (i) Inherit the driver's new source, including an initial zero.
            let mut drive = v.after.source(clock, src);
            let mut clock_depth = if v.after.guard.is_some() { ready.len() } else { clock_depth };
            if let Some((p, y, source)) = v.branch {
                let (offset, depth) = source.map_or((time, run.clock_depth), |x| (Some(Some(src[0] + x)), ready.len()));
                let offset = if let Some(t) = offset { Some(t?) } else { None };
                if let Some(offset) = offset {
                    map.push(false, offset, y, dst, &ready[..depth])?;
                }
                if Some(p) == v.after.guard {
                    (drive, clock_depth) = (offset, depth);
                }
            }
            let mut ready = ready.clone();
            ready.extend(v.old.and_then(|r| r.ready).map(|a| src[0] + a));
            let old_drive = v.before.source(old_clock, src);
            let old_inner = if v.before.boundary {
                prev.map(|(i, _)| &old.bodies[i])
                    .filter(|a| a.counter == Counter::Tick)
                    .and_then(tick)
                    .map(|r| from[0] + r.offset)
            } else {
                old_drive
            };
            // (ii) The same boundary must still run from the same old
            // count. An initial zero instead starts both sides at zero.
            // An uncounted branch pauses independently of its parent.
            let resume = v.before.uncounted_branch && v.after.uncounted_branch && v.same_chain && old_inner.is_some();
            let mut time = if v.after.guard.is_some() { drive.map(Some) } else { drive.map(Some).or(time) };
            if v.after.boundary && target.has_counts && (time.is_some() || resume) {
                let needs_tick = target.counter == Counter::Tick && (drive.is_some() || resume);
                let same_driver = resume || (v.same_chain && time == old_drive.map(Some));
                if time == Some(None) || (drive.is_some() && !same_driver) {
                    return None;
                }
                let inner = old_inner.filter(|_| same_driver);
                drive = if needs_tick { Some(inner?) } else { None };
                time = Some(inner);
                clock_depth = ready.len();
            }
            if common > 0 {
                work.push((
                    Run {
                        old: prev.map(|p| p.0),
                        new: k,
                        src: from,
                        dst: to,
                        count: common,
                        old_clock: old_inner,
                        time,
                        clock: drive,
                        ready: ready.clone(),
                        clock_depth,
                    },
                    None,
                ));
            }
            if common < n && time.is_some() {
                let dst = [to[0] + common * target.fast, to[1] + common * target.bulk];
                work.push((
                    Run { new: k, dst, count: n - common, clock: drive, time, ready, clock_depth, ..Run::default() },
                    None,
                ));
            }
        }
    }
    map.init = fresh_names(new, &cache);
    Some(map)
}
