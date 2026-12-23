//! Match two placed plans (tools §2, S-1507, S-1522).
use crate::flow_plan::{Body, FlowPlan, Head, Kind, Link, Row};
use onsa_sema::flow::{Counter, Part, Port};
use onsa_sema::flow_names::Modifier;
use std::cmp::Reverse;
use std::collections::{BTreeMap, HashMap};

#[derive(Debug)]
pub struct StateMap {
    pub copies: Vec<StateCopy>,
}

#[derive(Debug)]
pub struct StateCopy {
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
}

fn links(a: &[Link], b: &[Link]) -> Links {
    let kind = |l: &Link| match l {
        Link::When(_) => Modifier::When,
        Link::Boundary { modifier, .. } => *modifier,
        Link::ResetIf => Modifier::ResetIf,
    };
    let mut map = Links { positions: HashMap::new(), bounds: HashMap::new(), guards: false };
    for m in Modifier::ALL {
        let indices =
            |chain: &[Link]| (0u32..).zip(chain).filter(|(_, l)| kind(l) == m).map(|(i, _)| i).collect::<Vec<_>>();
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

fn child(row: &Row) -> Option<(usize, u32)> {
    match row.kind {
        Kind::Node(Head::Child(id), _) => Some((id, 1)),
        Kind::Node(Head::Par { body, count, .. }, _) => Some((body, count)),
        _ => None,
    }
}

struct Visit<'a> {
    old: Option<&'a Row>,
    new: &'a Row,
    // Innermost when, if any, and the old source of its new count.
    guard: Option<Option<u32>>,
    boundary: bool,
    same_chain: bool,
}

#[derive(Default)]
struct Matches<'a> {
    values: Vec<(&'a Row, &'a Row)>,
    children: Vec<Visit<'a>>,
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
            }
            continue;
        };
        let mut visit = Visit { old: None, new: y, guard: None, boundary: false, same_chain: false };
        for link in chain {
            match link {
                Link::When(_) => {
                    visit.guard = Some(None);
                    break;
                }
                Link::Boundary { .. } => visit.boundary = true,
                Link::ResetIf => {}
            }
        }
        if let Some((a, i, x)) = src.map(|(a, i)| (a, i, &a.rows[i]))
            && let Kind::Node(other, prev) = &x.kind
            && role(old, x) == role(new, y)
            && (child(y).is_some() || (head == other && same(x, y)))
        {
            if child(y).is_none() {
                out.values.push((x, y));
            }
            visit.old = Some(x);
            // Adding a trailing reset does not move any boundary.
            let frames = |links: &[Link]| links.iter().rposition(|l| !matches!(l, Link::ResetIf)).map_or(0, |i| i + 1);
            visit.same_chain = prev[..frames(prev)] == chain[..frames(chain)];
            let mapping = links(prev, chain);
            let fields: HashMap<_, _> = pieces(a, i).collect();
            for (p, t) in pieces(b, j) {
                if let Some(s) = mapping.part(p).and_then(|k| fields.get(&k))
                    && same(s, t)
                {
                    out.values.push((s, t));
                    if p == Part::Count(0) {
                        visit.guard = Some(Some(s.offset));
                    }
                }
            }
        }
        if child(y).is_some() {
            out.children.push(visit);
        }
    }
    out
}

type Base = [u32; 2];

fn base(parent: Base, r: &Row) -> Base {
    [parent[0] + r.offset, parent[1] + r.bulk_offset.unwrap_or(0)]
}

#[derive(Clone, Copy)]
struct Run {
    old: Option<usize>,
    new: usize,
    src: Base,
    dst: Base,
    count: u32,
    clock: Option<u32>,
}

fn tick(b: &Body) -> Option<&Row> {
    b.rows.first().filter(|r| r.kind == Kind::Tick)
}

impl StateMap {
    fn push(&mut self, old_bulk: bool, old: u32, y: &Row, dst: Base) -> Option<()> {
        if self.copies.len() >= MAX_COPIES {
            return None;
        }
        self.copies.push(StateCopy {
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
    let mut map = StateMap { copies: vec![] };
    let mut cache = HashMap::new();
    let root = Run { old: Some(0), new: 0, src: [0; 2], dst: [0; 2], count: 1, clock: None };
    let mut work = vec![(root, None)];
    while let Some((run, before)) = work.pop() {
        // A replica and all its descendants produced no copies. All
        // remaining replicas in this run have the same matches and clock.
        if before == Some(map.copies.len()) {
            continue;
        }
        let start = map.copies.len();
        let Run { old: id, new: j, src, dst, count, mut clock } = run;
        let a = id.map(|i| &old.bodies[i]);
        let b = &new.bodies[j];
        let matches = cache.entry((id, j)).or_insert_with(|| compare(old, a, new, b));
        if j == 0 && tick(b).is_some() {
            clock = a.and_then(tick).map(|r| r.offset);
            if let Some(x) = old.bodies[0].rows.get(1).filter(|r| r.kind == Kind::TickHi)
                && let Some(y) = b.rows.get(1).filter(|r| r.kind == Kind::TickHi)
            {
                map.push(false, x.offset, y, dst)?;
            }
        }
        if (j == 0 || b.counter == Counter::Tick)
            && let (Some(offset), Some(y)) = (clock, tick(b))
        {
            map.push(false, offset, y, dst)?;
        }
        // Advance in both regions independently. Never queue an array's
        // worth of work before consulting the limit.
        if count > 1 {
            let mut next = Run { count: count - 1, ..run };
            if let Some(a) = a {
                next.src = [src[0] + a.fast, src[1] + a.bulk];
            }
            next.dst = [dst[0] + b.fast, dst[1] + b.bulk];
            work.push((next, Some(start)));
        }
        for &(x, y) in &matches.values {
            map.push(x.bulk, src[x.bulk as usize] + x.offset, y, dst)?;
        }
        for v in &matches.children {
            let (k, n) = child(v.new)?;
            let prev = v.old.and_then(child);
            let common = prev.map_or(0, |(_, m)| m.min(n));
            let from = v.old.map_or([0; 2], |r| base(src, r));
            let to = base(dst, v.new);
            let target = &new.bodies[k];
            // (i) Inherit the driver's new source, including an initial zero.
            let mut drive = match v.guard {
                Some(g) => g.map(|offset| src[0] + offset),
                None => clock,
            };
            // (ii) Only a matching boundary can supply the inner count.
            if v.boundary && target.counter == Counter::Tick {
                let inner = prev
                    .map(|(i, _)| &old.bodies[i])
                    .filter(|a| v.same_chain && a.counter == Counter::Tick)
                    .and_then(tick);
                if let Some(r) = inner {
                    drive = Some(from[0] + r.offset);
                } else if drive.is_some() {
                    return None;
                }
            }
            if common > 0 {
                work.push((
                    Run { old: prev.map(|p| p.0), new: k, src: from, dst: to, count: common, clock: drive },
                    None,
                ));
            }
            if common < n && drive.is_some() {
                let dst = [to[0] + common * target.fast, to[1] + common * target.bulk];
                work.push((Run { old: None, new: k, src: [0; 2], dst, count: n - common, clock: drive }, None));
            }
        }
    }
    Some(map)
}
