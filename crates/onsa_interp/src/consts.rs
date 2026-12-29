//! Compile-time evaluation of the verified Core (§6.6).

use onsa_core::values::{ScalarBits, ValueId, ValueNode, Values};
use onsa_core::{
    CTy, ConstDef, ConstId, ConstInit, ConstKind, FloatKind, FoldNode, IntKind, Module, Outcome, TyKind, Types,
};
use onsa_diag::hash::HashSet;
use onsa_diag::{Code, Diagnostic, Stage, unsupported::Feature};

use crate::{ArrayData, Failure, Interp, Value, calls::ConstState, prim::supports, std_fns::unsupported_at};

pub type Fallback = ((onsa_core::DefId, onsa_syntax::ast::ExprId), &'static str);

pub type Evaluation = (Vec<bool>, Vec<Diagnostic>, Vec<(ConstId, Diagnostic)>, Vec<Fallback>);

/// Requires Core with its `Module.graph` built by `onsa_core::lower_with`.
/// Pass its `const_cycles` result (failed instances and diagnostics).
/// Each remaining initializer is an entry at depth zero (§12.5).
/// Keep the original module for all reads
/// until the interpreter has finished.
pub fn evaluate(module: &mut Module, (mut failed, mut diagnostics): (Vec<bool>, Vec<Diagnostic>)) -> Evaluation {
    let mut fallen = Vec::new();
    let mut limits = Vec::new();
    let (uses, blocked) = module.graph.unsupported_in(onsa_core::EvalRoots::Consts, supports);
    for (p, at) in uses {
        let u = unsupported_at(p, at);
        diagnostics.push(Feature::ConstEvalStdFn.diagnostic(Stage::Build, at, &[&u.std_fn]));
    }
    for id in blocked {
        failed[id.0 as usize] = true;
    }
    let mut table = Values::default();
    let interp = Interp::new(module);

    // A fold guards work only when true, but as a leaf of another fold
    // (e.g. a let read through an arm binding) it must retain the third value.
    let mut unknown = HashSet::default();
    let mut outcomes = vec![Outcome::Failed; module.consts.len()];
    let mut seen = vec![false; module.consts.len()];
    for id in module.graph.const_order() {
        let i = id.0 as usize;
        let Some(c) = module.consts.get(i) else {
            onsa_diag::internal::bug(None, format!("unknown constant {id:?} in evaluation order"));
        };
        let span = c.span;
        if std::mem::replace(&mut seen[i], true) {
            onsa_diag::internal::bug(Some(span), format!("duplicate constant {id:?} in evaluation order"));
        }
        let _scope = onsa_diag::internal::item_scope(span);
        if failed[i] {
            *interp.consts[i].borrow_mut() = ConstState::Failed;
            continue;
        }
        let mut indices = vec![0; c.replicas.len()];
        let result = if let Some(ConstInit::Fold(nodes)) = c.init() {
            // S-1564: a leaf of no value (failed, skipped, deferred) is unknown.
            let eval = |at: &[u32]| {
                let result = fold(nodes, |k| interp.fold_leaf(k, c, at, &unknown));
                if result.is_none() {
                    unknown.insert((id, at.to_vec()));
                }
                Ok(Value::Bool(result == Some(true)))
            };
            let value = interp.table(id, &mut indices, eval).expect("folds cannot panic");
            let slot = crate::slot(value);
            *interp.consts[i].borrow_mut() = ConstState::Done(slot.clone());
            Ok(slot)
        } else if let Some(&v) = module.given.get(&id) {
            let slot = crate::slot(Value::U32(v));
            *interp.consts[i].borrow_mut() = ConstState::Done(slot.clone());
            Ok(slot)
        } else {
            interp.eval_const(id, &mut indices)
        };
        failed[i] = result.is_err();
        match result {
            Err(Failure::Upstream(_)) => {}
            Ok(slot) => {
                outcomes[i] = Outcome::Value(record(module, &mut table, c, &slot.borrow()));
            }
            Err(Failure::Panic(p)) if c.kind == ConstKind::Clock && p.origin == onsa_core::PanicOrigin::Untaken => {
                failed[i] = false;
                outcomes[i] = Outcome::Skipped;
                *interp.consts[i].borrow_mut() = ConstState::Skipped;
            }
            Err(Failure::Panic(p)) if crate::calls::defer_on_path(c, p.origin) => {
                failed[i] = false;
                outcomes[i] = Outcome::Deferred(interp.defer(&p));
                *interp.consts[i].borrow_mut() = ConstState::Deferred(Box::new(p));
            }
            Err(Failure::Panic(p))
                if c.kind == ConstKind::Clock
                    && matches!(p.origin, onsa_core::PanicOrigin::StepLimit | onsa_core::PanicOrigin::DepthLimit) =>
            {
                if let Some(e) = c.clock_expr {
                    let why = if p.origin == onsa_core::PanicOrigin::StepLimit { "step" } else { "call depth" };
                    fallen.push(((c.decl, e), why));
                } else {
                    // A synthetic fold leaf with no value is unknown (§11.5).
                    failed[i] = false;
                    outcomes[i] = Outcome::Skipped;
                    *interp.consts[i].borrow_mut() = ConstState::Skipped;
                }
            }
            Err(Failure::Panic(p)) => {
                let mut d = initializer_panic(c, &p);
                if !indices.is_empty() {
                    let at = c
                        .replicas
                        .iter()
                        .zip(indices)
                        .map(|(r, i)| format!("{} = {}", r.name, r.from + i))
                        .collect::<Vec<_>>();
                    d = d.with_rule(format!("replica: {}", at.join(", ")));
                }
                if p.origin == onsa_core::PanicOrigin::StepLimit {
                    limits.push((id, d));
                } else {
                    diagnostics.push(d);
                }
            }
            Err(Failure::Unsupported(u)) => {
                onsa_diag::internal::bug(Some(u.span), "unsupported use missed before constant evaluation")
            }
        }
    }
    if let Some(i) = seen.iter().position(|&done| !done) {
        onsa_diag::internal::bug(Some(module.consts[i].span), format!("constant {i} missing from evaluation order"));
    }
    table.holes = interp.holes.into_inner();
    let messages = interp.messages.into_inner();
    module.messages.extend(messages);
    module.values = table;
    for (i, outcome) in (0..).zip(outcomes) {
        module.settle(ConstId(i), outcome);
    }
    (failed, diagnostics, limits, fallen)
}

impl Interp<'_> {
    /// Project the fold's coordinates onto the leaf before checking its holes (S-1581).
    fn fold_leaf(&self, k: ConstId, c: &ConstDef, at: &[u32], unknown: &HashSet<(ConstId, Vec<u32>)>) -> Option<bool> {
        let state = self.consts[k.0 as usize].borrow();
        let ConstState::Done(s) = &*state else { return None };
        let slot = s.borrow();
        let mut value = &*slot;
        let mut key = Vec::new();
        for r in &self.m.const_(k).replicas {
            let i = at[c.replicas.iter().position(|d| d.var == r.var).expect("fold index")];
            key.push(i);
            let Value::Array(ArrayData::Any(xs)) = value else { return None };
            value = &xs[i as usize];
        }
        if self.holes.borrow().get(&k).is_some_and(|h| h.contains_key(&key)) || unknown.contains(&(k, key)) {
            return None;
        }
        match value {
            Value::Bool(b) => Some(*b),
            _ => None,
        }
    }
}

/// The value of the fold `nodes` in three values, of the value of each leaf
/// (`None` unknown): one pass, each node of the nodes before it.
fn fold(nodes: &[FoldNode], leaf: impl Fn(ConstId) -> Option<bool>) -> Option<bool> {
    let mut v: Vec<Option<bool>> = Vec::with_capacity(nodes.len());
    for n in nodes {
        let at = |i: &u32| v[*i as usize];
        let x = match n {
            FoldNode::Leaf(c) => leaf(*c),
            FoldNode::Not(a) => at(a).map(|a| !a),
            FoldNode::And(a, b) => match (at(a), at(b)) {
                (Some(false), _) | (_, Some(false)) => Some(false),
                (Some(true), Some(true)) => Some(true),
                _ => None,
            },
            FoldNode::Or(a, b) => match (at(a), at(b)) {
                (Some(true), _) | (_, Some(true)) => Some(true),
                (Some(false), Some(false)) => Some(false),
                _ => None,
            },
            FoldNode::Unknown => None,
        };
        v.push(x);
    }
    v.last().copied().flatten()
}

/// Keep the initializer as the primary position (§6.6), even for a panic
/// inside a call. Show each distinct position only once (S-1263).
fn initializer_panic(c: &ConstDef, p: &crate::Panic) -> Diagnostic {
    let (kind, spec) = match c.kind {
        ConstKind::Declaration => ("`const`", "§6.6"),
        ConstKind::FieldDefault => ("field default", "§6.6"),
        ConstKind::Latency => ("value of `@latency`", "§11.6, §6.6"),
        ConstKind::Param => ("value of `@param`", "§11.7, §6.6"),
        ConstKind::Clock => ("expression at the clock `const`", "§11.3, §6.6"),
    };
    let mut d = Diagnostic::new(
        Stage::Build,
        Code::E0419,
        c.span,
        format!("the compile-time evaluation of this {kind} panicked ({spec}): {}", p.message),
    );
    let at = crate::shown_at(p.span, p.calls.iter().map(|call| call.span));
    if at != c.span {
        d = d.with_note(at, "panicked here");
    }
    if let Some(shown) = &p.shown {
        for line in crate::value_lines(shown) {
            d = d.with_rule(line);
        }
    }
    if let Some(call) = p.calls.last()
        && call.span != c.span
        && call.span != at
    {
        d = d.with_note(call.span, "in this call");
    }
    if p.origin == onsa_core::PanicOrigin::StepLimit {
        let limit = crate::calls::MAX_STEPS;
        d = d.with_rule(format!("limit: {limit} steps (calls, loop iterations and value elements)"));
    }
    d
}

/// Write children before parents. Packed arrays never allocate an id per element.
fn record(m: &Module, table: &mut Values, c: &ConstDef, root: &Value) -> ValueId {
    use ValueNode::*;

    enum Work<'a> {
        Read(CTy, &'a Value),
        Finish(CTy, Option<u32>, usize),
        Event(CTy, u32, u32),
    }
    let invalid = || crate::internal(c.span, "unrepresentable constant value");
    let parts = onsa_core::Parts { tys: &m.tys, types: &m.types };
    let mut stack = vec![Work::Read(c.ty, root)];
    let mut ids = Vec::new();
    while let Some(work) = stack.pop() {
        let (ty, v) = match work {
            Work::Read(t, v) => (t, v),
            Work::Event(t, pos, input) => {
                let value = ids.pop().expect("event value");
                ids.push(table.intern(m, t, Event { pos, input, value }));
                continue;
            }
            Work::Finish(t, tag, start) => {
                let xs = ids.split_off(start).into_boxed_slice();
                let node = match tag {
                    Some(k) => Variant(k, xs),
                    None => Parts(xs),
                };
                ids.push(table.intern(m, t, node));
                continue;
            }
        };
        let node = match v {
            Value::Fn(f) => Fn(*f),
            Value::Closure { fn_, caps } if caps.is_empty() => Fn(*fn_),
            Value::Array(ArrayData::F32(xs)) => Scalars(ScalarBits::B32(xs.iter().map(|x| x.to_bits()).collect())),
            Value::Array(data) => {
                let TyKind::Array(e, _) = *m.tys.kind(ty) else { invalid() };
                let xs: &[Value] = match data {
                    ArrayData::Any(xs) => xs,
                    ArrayData::Unset(0) => &[],
                    _ => invalid(),
                };
                if Types::builtin(e).is_none() {
                    stack.push(Work::Finish(ty, None, ids.len()));
                    stack.extend(xs.iter().rev().map(|x| Work::Read(e, x)));
                    continue;
                }
                let bits = xs.iter().map(|x| scalar(x, e, c.span));
                Scalars(match m.tys.kind(e) {
                    TyKind::Int(IntKind::I64 | IntKind::U64) | TyKind::Float(FloatKind::F64) => {
                        ScalarBits::B64(bits.collect())
                    }
                    _ => ScalarBits::B32(bits.map(|x| x as u32).collect()),
                })
            }
            Value::Event { pos, input, value } => {
                let TyKind::Struct(id) = *m.tys.kind(ty) else { invalid() };
                let onsa_core::TypeDefKind::Event { inputs } = &m.ty(id).kind else { invalid() };
                stack.push(Work::Event(ty, *pos, *input));
                stack.push(Work::Read(inputs[*input as usize].1, value));
                continue;
            }
            Value::Tuple(xs) | Value::Struct(xs) | Value::Enum { fields: xs, .. } => {
                let tag = match v {
                    Value::Enum { tag, .. } => Some(*tag),
                    _ => None,
                };
                stack.push(Work::Finish(ty, tag, ids.len()));
                for (i, x) in xs.iter().enumerate().rev() {
                    let t = match tag {
                        Some(k) => parts.payload(ty, k, i as u32),
                        None => parts.field(ty, i as u32),
                    }
                    .unwrap_or_else(|_| invalid());
                    stack.push(Work::Read(t, x));
                }
                continue;
            }
            _ => Scalar(scalar(v, ty, c.span)),
        };
        ids.push(table.intern(m, ty, node));
    }
    ids[0]
}

fn scalar(v: &Value, ty: CTy, span: onsa_diag::Span) -> u64 {
    match (v, Types::builtin(ty)) {
        (Value::F32(x), Some(TyKind::Float(FloatKind::F32))) => x.to_bits().into(),
        (Value::F64(x), Some(TyKind::Float(FloatKind::F64))) => x.to_bits(),
        (Value::Bool(x), Some(TyKind::Bool)) => *x as u64,
        (Value::Char(x), Some(TyKind::Char)) => *x as u64,
        (Value::Unit, Some(TyKind::Unit)) => 0,
        (_, Some(TyKind::Int(k))) if v.int_kind() == Some(*k) => {
            v.to_i128().unwrap() as u64 & (u64::MAX >> (64 - k.bits()))
        }
        _ => crate::internal(span, "unrepresentable scalar constant"),
    }
}

/// Materialize one root on its first read. Finish aggregates after their children.
pub(super) fn restore(interp: &Interp, root: ValueId, at: onsa_diag::Span) -> Value {
    use ValueNode::*;
    let m = interp.m;
    let table = &m.values;
    interp.check_depth(table.ty(root), 0, at);
    let scalar = |ty, b| interp.literal(&onsa_core::values::literal(ty, b), ty, at);
    let mut stack = vec![(root, None)];
    let mut values = Vec::new();
    while let Some((v, start)) = stack.pop() {
        let ty = table.ty(v);
        let node = table.node(v);
        let value = match *node {
            Scalar(b) => scalar(ty, b),
            Fn(g) if matches!(m.tys.kind(ty), TyKind::Closure(_)) => Value::Closure { fn_: g, caps: [].into() },
            Fn(g) => Value::Fn(g),
            Scalars(_) => {
                let TyKind::Array(e, n) = *m.tys.kind(ty) else { unreachable!() };
                let bits = (0..n as usize).map(|i| table.scalar(v, i));
                Value::Array(if e == Types::float(FloatKind::F32) {
                    ArrayData::F32(bits.map(|b| interp.fp.get().f32(f32::from_bits(b as u32))).collect())
                } else {
                    ArrayData::Any(bits.map(|b| scalar(e, b)).collect())
                })
            }
            Repeat(x, _) | Event { value: x, .. } if start.is_none() => {
                stack.push((v, Some(values.len())));
                stack.push((x, None));
                continue;
            }
            Event { pos, input, .. } => Value::Event { pos, input, value: Box::new(values.pop().unwrap()) },
            Repeat(_, n) => match values.pop().unwrap() {
                Value::F32(x) => Value::Array(ArrayData::F32(vec![x; n as usize])),
                x => Value::Array(ArrayData::Any(vec![x; n as usize])),
            },
            Parts(ref xs) | Variant(_, ref xs) => {
                let Some(start) = start else {
                    stack.push((v, Some(values.len())));
                    stack.extend(xs.iter().rev().map(|&x| (x, None)));
                    continue;
                };
                let fields = values.split_off(start);
                match (node, m.tys.kind(ty)) {
                    (Variant(tag, _), _) => Value::Enum { tag: *tag, fields },
                    (_, TyKind::Tuple(_)) => Value::Tuple(fields),
                    (_, TyKind::Struct(_)) => Value::Struct(fields),
                    (_, TyKind::Array(..)) => Value::Array(ArrayData::Any(fields)),
                    _ => crate::internal(at, "invalid constant aggregate"),
                }
            }
        };
        values.push(value);
    }
    values.pop().unwrap()
}
