//! Retained signals, relative to the same state types as the swap plan (tools §6).
use super::*;
use onsa_core::{FloatKind, FlowMeta, IntKind, TypeDefKind, target::PlacedField};
use onsa_diag::SourceMap;
use onsa_sema::{Clock, flow::HoistId};
use onsa_syntax::ast::Ast;
use std::collections::HashSet;

#[derive(Debug, Serialize)]
pub struct ProbeBody {
    signals: Vec<Signal>,
    parts: Vec<Component>,
}

#[derive(Debug, Serialize)]
struct Component {
    name: String,
    body: usize,
    offset: u32,
    replicas: Option<(u32, u32)>,
}

impl ProbeBody {
    pub(super) fn new(signals: Vec<Signal>, rows: &[Row]) -> Self {
        let parts = rows
            .iter()
            .filter_map(|r| {
                let (body, count) = r.kind.child()?;
                if !r.kind.component() {
                    return None;
                }
                let replicas = matches!(r.kind, Kind::Node(Head::Par { .. }, _)).then(|| (count, r.size / count));
                Some(Component { name: r.name.clone(), body, offset: r.offset, replicas })
            })
            .collect();
        Self { signals, parts }
    }
}

#[derive(Debug, Clone, Serialize)]
pub(super) struct Signal {
    names: Vec<String>,
    ty: String,
    stage: String,
    span: onsa_diag::JsonSpan<'static>,
    #[serde(flatten)]
    storage: Storage,
}

#[derive(Debug, Clone, Serialize)]
#[serde(untagged)]
enum Storage {
    Saved {
        offset: u32,
        size: u32,
        mark: u32,
        shape: Vec<Shape>,
    },
    Missing {
        reason: &'static str,
        // Of a large signal: to name it and its parts like a kept one.
        #[serde(skip)]
        shape: Vec<Shape>,
    },
}

#[derive(Debug, Clone, Serialize)]
enum Shape {
    Leaf(Scalar),
    Fields(Vec<(String, u32, usize)>),
    Array(u32, u32, usize),
    Burst(u32, u32, usize),
    Enum,
    Char,
    Unit,
}

#[derive(Debug, Clone, Copy, Serialize, PartialEq, Eq)]
pub enum Scalar {
    Int(IntKind),
    Float(FloatKind),
    Bool,
}

// A local type graph. Never expand array elements or duplicate shared subtrees.
fn shape(m: &Module, types: &StateTypes, root: CTy, burst: bool) -> Vec<Shape> {
    let mut queue = TypeQueue::new(root);
    let mut out = vec![];
    while let Some(&t) = queue.order.get(out.len()) {
        let mut child = |ty| queue.index(ty);
        let kind = match *m.tys.kind(t) {
            TyKind::Int(k) => Shape::Leaf(Scalar::Int(k)),
            TyKind::Float(k) => Shape::Leaf(Scalar::Float(k)),
            TyKind::Bool => Shape::Leaf(Scalar::Bool),
            TyKind::Array(e, n) => {
                let array = if burst && t == root { Shape::Burst } else { Shape::Array };
                array(n, size_align(m, e).0, child(e))
            }
            TyKind::Struct(id) if matches!(m.ty(id).kind, TypeDefKind::Event { .. }) => Shape::Enum,
            TyKind::Struct(id) => {
                let TypeDefKind::Struct { fields } = &m.ty(id).kind else { unreachable!() };
                let offsets = &m.layouts().offsets[id.0 as usize];
                let a = types.a;
                let def = a.def(m.type_decls[&id]);
                let mut visible = vec![];
                if let onsa_sema::def::Fields::Named(fs) = &def.as_struct().unwrap().fields {
                    for (((name, t), o), field) in fields.iter().zip(offsets).zip(fs) {
                        if a.modules.visible(field.vis, def.module, types.module) {
                            visible.push((name.clone(), *o, child(*t)));
                        }
                    }
                }
                Shape::Fields(visible)
            }
            TyKind::Tuple(ref ts) => {
                let offsets = m.layouts().record_offsets(ts);
                Shape::Fields(
                    ts.iter().zip(offsets).enumerate().map(|(i, (t, o))| (i.to_string(), o, child(*t))).collect(),
                )
            }
            TyKind::Enum(_) => Shape::Enum,
            TyKind::Char => Shape::Char,
            TyKind::Unit => Shape::Unit,
            _ => unreachable!("non-value signal"),
        };
        out.push(kind);
    }
    out
}

pub(super) fn signals(
    s: &SourceMap,
    m: &Module,
    types: &StateTypes,
    f: &FlowMeta,
    placed: &[PlacedField],
    ast: &Ast,
) -> Vec<Signal> {
    let info = types.a.plan(f.fns.flow).expect("lowered flow");
    // A shared hoist writes the probes of statements run with it only in
    // the first replica (§11.3). Earlier stages have their own writes.
    let mut shared = HashSet::new();
    let lets = info.all_lets();
    for (i, h) in info.hoists.iter().enumerate() {
        let skipped = info.first_only(ast, HoistId(i as u32));
        if skipped.is_empty() {
            continue;
        }
        let start = lets.partition_point(|l| l.span.start < h.span.start);
        for l in lets[start..].iter().take_while(|l| h.span.contains(l.span.start)) {
            if info.inner_stage(l.init) == Some(h.stage) {
                for &p in &skipped {
                    shared.extend(l.locals.iter().map(|&v| (v, p)));
                }
            }
        }
    }
    f.probes
        .iter()
        .flat_map(|(v, pair)| {
            let mut paths = vec![(v.names[0].clone(), 0)];
            for (p, suffix) in info.signal_replicas(v.local).into_iter().zip(&v.names[1..]) {
                let PlanKind::Par { count, state, .. } = info.node(p).kind else { unreachable!() };
                let first = !state && shared.contains(&(v.local, p));
                paths = paths
                    .into_iter()
                    .flat_map(|(path, base)| {
                        (0..count).map(move |i| {
                            let index = base * count + if first { 0 } else { i };
                            (format!("{path}.{i}.{suffix}"), index)
                        })
                    })
                    .collect();
            }
            let storage = match *pair {
                Ok((value, mark, burst)) => {
                    let slot = &placed[value as usize];
                    let mark = placed[mark as usize].layout.offset;
                    let mut ty = slot.ty;
                    for _ in &v.names[1..] {
                        let TyKind::Array(elem, _) = *m.tys.kind(ty) else { unreachable!() };
                        ty = elem;
                    }
                    Storage::Saved {
                        offset: slot.layout.offset,
                        size: size_align(m, ty).0,
                        mark,
                        shape: shape(m, types, ty, burst),
                    }
                }
                Err((reason, ty)) => {
                    Storage::Missing { reason, shape: ty.map_or_else(Vec::new, |(t, burst)| shape(m, types, t, burst)) }
                }
            };
            let signal = Signal {
                names: v.names.clone(),
                ty: types.ty(v.ty),
                stage: v.stage.map_or_else(|| Clock::Const.shown(v.span), |c| c.shown(v.span)),
                span: onsa_diag::json_span(s, v.span).into_owned(),
                storage,
            };
            paths.into_iter().map(move |(name, i)| {
                let mut s = signal.clone();
                s.names = vec![name];
                if let Storage::Saved { offset, size, mark, .. } = &mut s.storage {
                    *offset += i * *size;
                    *mark += i;
                }
                s
            })
        })
        .collect()
}

#[derive(Debug)]
pub struct Leaf {
    pub offset: u32,
    pub mark: u32,
    pub ty: Scalar,
    pub stage: String,
    pub count: u32,
    pub stride: u32,
}

fn index(word: &str, count: u32) -> Option<u32> {
    if word.starts_with('+') {
        return None;
    }
    let i = word.parse::<u32>().ok()?;
    (i < count).then_some(i)
}

// Stream the choices: an array may have millions of addressable elements.
#[derive(Debug)]
pub struct ProbeError<'a>(&'a str, Miss<'a>, Vec<String>, &'a [ProbeBody]);

#[derive(Debug, Clone, Copy)]
enum Miss<'a> {
    Unknown,
    Aggregate(&'a [Shape], usize),
    Missing(&'static str),
}

impl ProbeError<'_> {
    pub(crate) fn ambiguous(&self) -> bool {
        !self.2.is_empty()
    }

    pub(crate) fn missing(&self) -> bool {
        matches!(self.1, Miss::Missing(_))
    }
}

impl std::fmt::Display for ProbeError<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        if !self.2.is_empty() {
            write!(f, "ambiguous signal")?;
            for candidate in &self.2 {
                write!(f, " `{}` ({candidate})", self.0)?;
            }
            return Ok(());
        }
        match self.1 {
            Miss::Unknown => {
                write!(f, "unknown signal `{}`, available:", self.0)?;
                choices(self.3, 0, "", f)
            }
            Miss::Missing(reason) => write!(f, "`{}` is not retained (reason: {reason})", self.0),
            Miss::Aggregate(shape, at) => {
                write!(f, "expected a number or Bool at `{}`", self.0)?;
                leaves(shape, at, self.0, f)
            }
        }
    }
}

fn choices(table: &[ProbeBody], body: usize, prefix: &str, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    let Some(body) = table.get(body) else { return Ok(()) };
    for s in &body.signals {
        if let Storage::Saved { shape, .. } = &s.storage {
            leaves(shape, 0, &format!("{prefix}{}", s.names[0]), f)?;
        }
    }
    for p in &body.parts {
        let part = format!("{prefix}{}.", p.name);
        if let Some((n, _)) = p.replicas {
            for i in 0..n {
                choices(table, p.body, &format!("{part}{i}."), f)?;
            }
        } else {
            choices(table, p.body, &part, f)?;
        }
    }
    Ok(())
}

fn leaves(shape: &[Shape], at: usize, path: &str, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    match &shape[at] {
        Shape::Leaf(_) => write!(f, " {path}")?,
        Shape::Burst(_, _, next) => leaves(shape, *next, path, f)?,
        Shape::Fields(fields) => {
            for (name, _, next) in fields {
                leaves(shape, *next, &format!("{path}.{name}"), f)?;
            }
        }
        Shape::Array(n, _, next) => {
            for i in 0..*n {
                leaves(shape, *next, &format!("{path}.{i}"), f)?;
            }
        }
        _ => {}
    }
    Ok(())
}

/// Resolve once before processing. Both addresses are relative to the root.
pub fn resolve<'a>(table: &'a [ProbeBody], path: &'a str) -> Result<Leaf, ProbeError<'a>> {
    let unknown = || ProbeError(path, Miss::Unknown, vec![], table);
    let mut todo = vec![(table.first().ok_or_else(unknown)?, 0, path, 0, "")];
    let mut parts = vec![];
    let mut hits = vec![];
    let mut result = Err(unknown());
    while let Some((body, base, rest, depth, part)) = todo.pop() {
        parts.truncate(depth);
        if !part.is_empty() {
            parts.push(part);
        }
        let matches = |s: &&Signal| rest.strip_prefix(&s.names[0]).is_some_and(|r| r.is_empty() || r.starts_with('.'));
        // A signal not kept is named like a kept one, its value path winning
        // locally. Without a shape, only the signal itself is a path.
        if let Some(s) = body.signals.iter().filter(matches).max_by_key(|s| s.names[0].len()) {
            let words = rest[s.names[0].len()..].split('.').skip(1);
            let (shape, saved, reason) = match &s.storage {
                Storage::Saved { offset, size, mark, shape } => (&shape[..], Some((*offset, *size, *mark)), ""),
                Storage::Missing { reason, shape } => (&shape[..], None, *reason),
            };
            let (mut at, count, stride) = match shape.first() {
                Some(&Shape::Burst(n, w, t)) => (t, n, w),
                _ => (0, 1, saved.map_or(0, |s| s.1)),
            };
            let mut pos = base + saved.map_or(0, |s| s.0);
            let mut value = true;
            for word in words {
                let next = match shape.get(at) {
                    Some(Shape::Fields(fs)) => fs.iter().find(|f| f.0 == word).map(|f| (f.1, f.2)),
                    Some(Shape::Array(n, w, t)) => index(word, *n).map(|i| (i * w, *t)),
                    _ => None,
                };
                let Some((delta, t)) = next else {
                    value = false;
                    break;
                };
                pos += delta;
                at = t;
            }
            if value {
                // Two instances can even share the same declaration span.
                parts.push(rest);
                hits.push(parts.join(" / "));
                result = match (saved, shape.get(at)) {
                    (None, _) => Err(ProbeError(path, Miss::Missing(reason), vec![], table)),
                    (Some((_, _, mark)), Some(&Shape::Leaf(ty))) => {
                        Ok(Leaf { offset: pos, mark: base + mark, ty, stage: s.stage.clone(), count, stride })
                    }
                    _ => Err(ProbeError(path, Miss::Aggregate(shape, at), vec![], table)),
                };
                continue;
            }
        }
        // A complete value path wins locally. Otherwise try every matching part,
        // longest first, including shorter prefixes that can name another row.
        let start = todo.len();
        for p in &body.parts {
            let Some(mut tail) = rest.strip_prefix(&p.name).and_then(|s| s.strip_prefix('.')) else { continue };
            let mut pos = base + p.offset;
            if let Some((n, w)) = p.replicas {
                let Some((word, next)) = tail.split_once('.') else { continue };
                let Some(i) = index(word, n) else { continue };
                pos += i * w;
                tail = next;
            }
            let part = &rest[..rest.len() - tail.len() - 1];
            todo.push((&table[p.body], pos, tail, parts.len(), part));
        }
        todo[start..].sort_by_key(|(_, _, tail, ..)| std::cmp::Reverse(tail.len()));
    }
    if hits.len() > 1 { Err(ProbeError(path, Miss::Unknown, hits, table)) } else { result }
}
