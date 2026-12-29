//! Evaluated constants (§6.6). A child always has a smaller id than its parent.

use std::collections::{HashMap, HashSet};
use std::hash::BuildHasher;

use onsa_diag::internal;

use crate::prim::{NAN_BITS_F32, NAN_BITS_F64};
use crate::{CTy, FloatKind, FnId, IntKind, Module, TyKind, TypeDefKind, Types};
use ValueNode::*;

#[cfg(test)]
mod tests;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct ValueId(u32);

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum ValueNode {
    /// Low bits of the type's width, two's complement for signed integers.
    Scalar(u64),
    Fn(FnId),
    Scalars(ScalarBits),
    Parts(Box<[ValueId]>),
    Repeat(ValueId, u32),
    Variant(u32, Box<[ValueId]>),
    Event {
        pos: u32,
        input: u32,
        value: ValueId,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum ScalarBits {
    B32(Box<[u32]>),
    B64(Box<[u64]>),
}

#[derive(Debug, Clone, Default)]
pub struct Values {
    /// Per constant, separate from the values that may be shared between tables.
    pub holes: crate::ReplicaHoles,
    tys: Vec<CTy>,
    nodes: Vec<ValueNode>,
    index: HashMap<u64, Vec<ValueId>>,
}

/// The two decisions needed for each static initializer, in child-first order.
#[derive(Default)]
pub struct ValueFacts(Vec<(bool, bool)>);

impl ValueFacts {
    pub fn all_zero(&self, v: ValueId) -> bool {
        self.0[v.0 as usize].0
    }

    pub fn names_fn(&self, v: ValueId) -> bool {
        self.0[v.0 as usize].1
    }
}

impl ValueNode {
    fn children(&self) -> &[ValueId] {
        match self {
            Repeat(e, _) | Event { value: e, .. } => std::slice::from_ref(e),
            Parts(xs) | Variant(_, xs) => xs,
            _ => &[],
        }
    }
}

pub fn integer(k: IntKind, bits: u64) -> i128 {
    let shift = 64 - k.bits();
    if k.signed() { ((bits << shift) as i64 >> shift) as i128 } else { bits as i128 }
}

fn invalid() -> ! {
    internal::bug(internal::current_item(), "constant value does not match its Core type")
}

/// Check the representation and canonicalize NaNs (§3.4).
fn scalar_bits(ty: CTy, x: u64) -> u64 {
    match Types::builtin(ty) {
        Some(TyKind::Int(k)) if x <= u64::MAX >> (64 - k.bits()) => x,
        Some(TyKind::Bool) if x <= 1 => x,
        Some(TyKind::Unit) if x == 0 => x,
        Some(TyKind::Char) if x <= u32::MAX as u64 && char::from_u32(x as u32).is_some() => x,
        Some(TyKind::Float(FloatKind::F32)) if x <= u32::MAX as u64 => {
            if f32::from_bits(x as u32).is_nan() {
                NAN_BITS_F32.into()
            } else {
                x
            }
        }
        Some(TyKind::Float(FloatKind::F64)) => {
            if f64::from_bits(x).is_nan() {
                NAN_BITS_F64
            } else {
                x
            }
        }
        _ => invalid(),
    }
}

impl ScalarBits {
    fn len(&self) -> usize {
        match self {
            Self::B32(xs) => xs.len(),
            Self::B64(xs) => xs.len(),
        }
    }

    fn get(&self, i: usize) -> u64 {
        match self {
            Self::B32(xs) => xs[i].into(),
            Self::B64(xs) => xs[i],
        }
    }

    fn normalize(&mut self, elem: CTy) {
        let wide = matches!(
            Types::builtin(elem),
            Some(TyKind::Int(IntKind::I64 | IntKind::U64) | TyKind::Float(FloatKind::F64))
        );
        match self {
            Self::B32(xs) if !wide => xs.iter_mut().for_each(|x| *x = scalar_bits(elem, (*x).into()) as u32),
            Self::B64(xs) if wide => xs.iter_mut().for_each(|x| *x = scalar_bits(elem, *x)),
            _ => invalid(),
        }
    }
}

impl Module {
    /// After successful evaluation, a part can lose its fields only if
    /// every replica in every specialization skips it (§11.5).
    pub fn never_parts(&self) -> onsa_sema::NeverParts {
        let mut parts = HashMap::new();
        for f in &self.flows {
            for &(e, id) in &f.never {
                let span = Some(self.const_(id).span);
                let v = self.const_value(id).unwrap_or_else(|| internal::bug(span, "missing branch fold"));
                let gone = self.values.all_true(v);
                if parts.insert((f.fns.flow.flow, e), gone).is_some_and(|old| old != gone) {
                    internal::bug(span, "specializations disagree on a never-taken part");
                }
            }
        }
        parts.into_iter().filter_map(|(key, gone)| gone.then_some(key)).collect()
    }
}

impl Values {
    fn all_true(&self, v: ValueId) -> bool {
        match self.node(v) {
            Scalar(x) => *x == 1,
            Scalars(xs) => (0..xs.len()).all(|i| xs.get(i) == 1),
            Repeat(x, _) => self.all_true(*x),
            Parts(xs) => xs.iter().all(|&x| self.all_true(x)),
            _ => invalid(),
        }
    }

    pub fn node(&self, v: ValueId) -> &ValueNode {
        &self.nodes[v.0 as usize]
    }

    pub fn ty(&self, v: ValueId) -> CTy {
        *self.tys.get(v.0 as usize).unwrap_or_else(|| invalid())
    }

    /// Use the type definitions of the module being evaluated. The index
    /// keeps only ids, including for large packed tables.
    pub fn intern(&mut self, m: &Module, ty: CTy, mut node: ValueNode) -> ValueId {
        self.normalize(m, ty, &mut node);
        let hash = self.index.hasher().hash_one((ty, &node));
        let bucket = self.index.entry(hash).or_default();
        for &id in bucket.iter() {
            let i = id.0 as usize;
            if self.tys[i] == ty && self.nodes[i] == node {
                return id;
            }
        }
        let id = ValueId(self.nodes.len().try_into().unwrap_or_else(|_| invalid()));
        self.tys.push(ty);
        self.nodes.push(node);
        bucket.push(id);
        id
    }

    fn normalize(&mut self, m: &Module, ty: CTy, node: &mut ValueNode) {
        let kind = m.tys.kinds().get(ty.index()).unwrap_or_else(|| invalid());
        let def = |id: crate::TypeId| &m.types.get(id.0 as usize).unwrap_or_else(|| invalid()).kind;
        match (kind, &mut *node) {
            (_, Scalar(x)) => *x = scalar_bits(ty, *x),
            (TyKind::FnPtr(_) | TyKind::Closure(_), Fn(_)) => {}
            (&TyKind::Array(e, n), Repeat(v, k)) if *k == n && n >= 2 && self.ty(*v) == e => {}
            (&TyKind::Array(e, n), Scalars(xs)) if Types::builtin(e).is_some() && xs.len() == n as usize => {
                xs.normalize(e);
                // Different NaN payloads may now be the same element.
                if n >= 2 && (1..xs.len()).all(|i| xs.get(i) == xs.get(0)) {
                    *node = Repeat(self.intern(m, e, Scalar(xs.get(0))), n);
                }
            }
            (&TyKind::Array(e, n), Parts(xs)) if Types::builtin(e).is_none() && xs.len() == n as usize => {
                if xs.iter().any(|&x| self.ty(x) != e) {
                    invalid();
                }
                if n >= 2 && xs.iter().all(|&x| x == xs[0]) {
                    *node = Repeat(xs[0], n);
                }
            }
            (TyKind::Tuple(ts), Parts(xs)) if xs.iter().map(|&v| self.ty(v)).eq(ts.iter().copied()) => {}
            (TyKind::Struct(id), Parts(xs)) => {
                let TypeDefKind::Struct { fields } = def(*id) else { invalid() };
                if !xs.iter().map(|&v| self.ty(v)).eq(fields.iter().map(|f| f.1)) {
                    invalid();
                }
            }
            (TyKind::Struct(id), Event { input, value, .. }) => {
                let TypeDefKind::Event { inputs } = def(*id) else { invalid() };
                if inputs.get(*input as usize).map(|i| i.1) != Some(self.ty(*value)) {
                    invalid();
                }
            }
            (TyKind::Enum(id), Variant(tag, xs)) => {
                let TypeDefKind::Enum { variants } = def(*id) else { invalid() };
                let Some((_, ts)) = variants.get(*tag as usize) else { invalid() };
                if !xs.iter().map(|&v| self.ty(v)).eq(ts.iter().copied()) {
                    invalid();
                }
            }
            _ => invalid(),
        }
    }

    pub fn scalar(&self, v: ValueId, i: usize) -> u64 {
        let Scalars(xs) = self.node(v) else { invalid() };
        xs.get(i)
    }

    /// Functions newly reached from this root. Share seen across a whole walk.
    pub fn fns(&self, v: ValueId, seen: &mut HashSet<ValueId>) -> Vec<FnId> {
        let mut stack = vec![v];
        let mut fs = Vec::new();
        while let Some(x) = stack.pop() {
            if seen.insert(x) {
                match self.node(x) {
                    Fn(f) => fs.push(*f),
                    node => stack.extend(node.children()),
                }
            }
        }
        fs
    }

    pub fn facts(&self) -> ValueFacts {
        let mut facts = ValueFacts(Vec::with_capacity(self.nodes.len()));
        for node in &self.nodes {
            let zero = match node {
                Scalar(b) => *b == 0,
                Scalars(xs) => (0..xs.len()).all(|i| xs.get(i) == 0),
                Variant(tag, _) => *tag == 0,
                Event { pos, input, .. } => *pos == 0 && *input == 0,
                Fn(_) => false,
                _ => true,
            } && node.children().iter().all(|&x| facts.all_zero(x));
            let names = matches!(node, Fn(_)) || node.children().iter().any(|&x| facts.names_fn(x));
            facts.0.push((zero, names));
        }
        facts
    }

    /// Integer extrema for all roots in one child-first pass. Only array
    /// nodes inherit a range; an empty array has none.
    pub fn int_ranges(&self, tys: &Types) -> impl std::ops::Fn(ValueId) -> Option<(i128, i128)> {
        let mut ranges = Vec::with_capacity(self.nodes.len());
        let join = |(a, b): (i128, i128), (x, y): (i128, i128)| (a.min(x), b.max(y));
        for (&ty, node) in self.tys.iter().zip(&self.nodes) {
            let range = match (tys.kind(ty), node) {
                (TyKind::Int(k), Scalar(bits)) => {
                    let x = integer(*k, *bits);
                    Some((x, x))
                }
                (TyKind::Array(e, _), Scalars(xs)) => match tys.kind(*e) {
                    TyKind::Int(k) => (0..xs.len())
                        .map(|i| {
                            let x = integer(*k, xs.get(i));
                            (x, x)
                        })
                        .reduce(join),
                    _ => None,
                },
                (TyKind::Array(..), _) => node.children().iter().filter_map(|v| ranges[v.0 as usize]).reduce(join),
                _ => None,
            };
            ranges.push(range);
        }
        move |v| ranges[v.0 as usize]
    }
}

/// Decode a validated scalar, including an element of a packed array.
pub fn literal(ty: CTy, bits: u64) -> crate::Lit {
    use crate::Lit;
    match Types::builtin(ty) {
        Some(TyKind::Int(k)) => Lit::Int(integer(*k, bits)),
        Some(TyKind::Float(FloatKind::F32)) => Lit::F32(f32::from_bits(bits as u32)),
        Some(TyKind::Float(FloatKind::F64)) => Lit::F64(f64::from_bits(bits)),
        Some(TyKind::Bool) => Lit::Bool(bits != 0),
        Some(TyKind::Char) => Lit::Char(char::from_u32(bits as u32).unwrap()),
        Some(TyKind::Unit) => Lit::Unit,
        _ => invalid(),
    }
}
