//! The state fields of a flow (S-05, S-06): the Core types of the fields
//! the plan names and orders.

use super::*;
use onsa_sema::flow::{FieldTy, Signal};

pub(super) fn ast_span(lw: &Lowerer, flow: DefId, e: ExprId) -> R<Span> {
    let a = lw.a;
    let d = a.def(flow);
    let m = a.ast(lw.pkg, d.module).ok_or_else(|| internal(d.span, "module source not found"))?;
    Ok(m.parsed.ast.expr(e).span)
}

/// For each local the state may keep, the place its
/// diagnostics go: of an input its declaration, of a local of a `let` the
/// `let` (S-05). Made once, so a field finds its own at once (R-498).
pub(super) type Decls = HashMap<onsa_sema::LocalId, Span>;

pub(super) fn decls(info: &FlowInfo, inputs: &[Input]) -> Decls {
    let mut out: Decls = inputs.iter().map(|i| (i.local, i.decl.span)).collect();
    for l in info.all_lets() {
        for &v in &l.locals {
            out.entry(v).or_insert(l.span);
        }
    }
    out
}

/// The types of the state of a flow and what is known of their fields ([`FlowMeta::states`]).
pub(crate) type States = Vec<(TypeId, Vec<StateField>)>;

/// Why a signal is not kept; of a large one, also its type and whether it is a burst (S-1540).
pub type Missing = (&'static str, Option<(CTy, bool)>);
pub type Probe = (Signal, Result<(u32, u32, bool), Missing>);

#[derive(Default)]
pub(crate) struct Probes {
    pub(super) signals: Vec<Probe>,
    pub(super) fields: HashMap<onsa_sema::LocalId, (u32, u32)>,
}

pub(super) fn state_fields(
    lw: &mut Lowerer,
    owner: (FlowId, &mut States),
    decls: &Decls,
    info: &FlowInfo,
    id: TypeId,
) -> R<Vec<(String, CTy, StateField)>> {
    let flow = owner.0;
    let mut fields = planned_fields(lw, owner, decls, info, &info.fields)?;
    if !lw.probe_flows.contains(&flow) {
        return Ok(fields);
    }
    // Only the flow itself has signals. A replica contains its child
    // states, which acquire their own probes via flow_state.
    let mut probes = Probes::default();
    let value = StateField { fixed: None, bulk: false, below: None, inferred: None, init: FieldInit::Later };
    let mark = StateField { init: FieldInit::Set, ..value };
    lw.m.probe_start.insert(id, fields.len() as u32);
    let fd = lw.a.def(flow.flow).as_flow().unwrap();
    for mut signal in info.signals(lw.a, fd) {
        let clock = info.clocks.locals.get(&signal.local).copied();
        let port = signal.port.filter(|(_, c)| c.burst());
        let burst = port.is_some() || clock.is_some_and(Clock::burst);
        let mut mark_ty = Types::BOOL;
        let element = probe_ty(lw, clock, &signal, burst)?;
        let mut kept = element;
        for p in info.signal_replicas(signal.local).into_iter().rev() {
            let (_, _, n) = generated::range(info, p, signal.span)?;
            // Keep every replica boundary in the path even without a state field.
            let tail = signal.names[0].split_off(info.node(p).path.len() + 1);
            signal.names[0].pop();
            signal.names.insert(1, tail);
            let (Ok(ty), Ok(base)) = (kept, element) else { continue };
            lw.m.fill_facts(ty);
            if lw.m.facts(ty).leaves.max(1) > PROBE_LEAVES / n {
                kept = Err(("large", Some((base, burst))));
                continue;
            }
            kept = Ok(lw.ty(TyKind::Array(ty, n)));
            mark_ty = lw.ty(TyKind::Array(mark_ty, n));
        }
        let pair = kept.map(|ty| {
            let i = fields.len() as u32;
            fields.push((format!("_probe_{i}"), ty, value));
            fields.push((format!("_computed_{i}"), mark_ty, mark));
            probes.fields.insert(signal.local, (i, i + 1));
            // A converter reads [T; N] at sample. Its caller names T at sample * N.
            if let Some((ty, c)) = port {
                signal.ty = ty;
                signal.stage = c.stage();
            }
            (i, i + 1, burst)
        });
        probes.signals.push((signal, pair));
    }
    lw.probes.insert(id, probes);
    Ok(fields)
}

/// The most leaves (§12.5) of a signal a check build keeps (S-1540). Not
/// promised: the table says `"large"` of a larger one, which is not kept.
const PROBE_LEAVES: u32 = 16_384;

fn probe_ty(lw: &mut Lowerer, clock: Option<Clock>, signal: &Signal, burst: bool) -> R<Result<CTy, Missing>> {
    if signal.holds_fn {
        return Ok(Err(("function", None)));
    }
    let ty = lw.core_ty(signal.ty, &[], signal.span)?;
    // Opaque types have size zero. Empty records and arrays still
    // occupy storage (Layouts::place_type, R-504).
    if let TyKind::Struct(id) | TyKind::Enum(id) = *lw.m.tys.kind(ty)
        && matches!(lw.m.ty(id).kind, TypeDefKind::Opaque)
    {
        return Ok(Err(("zero size", None)));
    }
    let ty = burst_ty(clock, ty, &mut lw.m.tys);
    lw.m.fill_facts(ty);
    if lw.m.facts(ty).leaves > PROBE_LEAVES {
        return Ok(Err(("large", Some((ty, burst)))));
    }
    Ok(Ok(ty))
}

/// The Core fields of a struct of the state, the `State` of the flow or the
/// replica of a `par`, of the fields the plan names and orders (S-05,
/// S-06, §12.4; [`FlowInfo::fields_of`]): their Core types and what is
/// known of them; the types of the replicas inside, in `states`.
fn planned_fields(
    lw: &mut Lowerer,
    (flow, states): (FlowId, &mut States),
    decls: &Decls,
    info: &FlowInfo,
    fs: &[Field],
) -> R<Vec<(String, CTy, StateField)>> {
    let (a, def) = (lw.a, lw.a.def(flow.flow));
    let ast = &a.ast(lw.pkg, def.module).ok_or_else(|| internal(def.span, "module source not found"))?.parsed.ast;
    let mut one = |f: &Field| {
        let ty = field_ty(lw, (flow, &mut *states), decls, info, f.of)?;
        // The write position of a delay is below the length of its ring (V-26).
        let below = match f.of {
            FieldOf::Node(id, Part::W) => {
                Some(ring_len(&info.node(id).kind, ast_span(lw, flow.flow, info.node(id).expr)?)?)
            }
            _ => None,
        };
        let bulk = f.bulk;
        let fixed = f.of.fixed().filter(|f| {
            matches!(f, crate::FixedField::Latency | crate::FixedField::Poisoned | crate::FixedField::Initialized)
        });
        Ok((f.name.clone(), ty, StateField { fixed, bulk, below, inferred: None, init: info.init_by(ast, f.of) }))
    };
    fs.iter().map(&mut one).collect()
}

fn field_ty(
    lw: &mut Lowerer,
    (flow, states): (FlowId, &mut States),
    decls: &Decls,
    info: &FlowInfo,
    of: FieldOf,
) -> R<CTy> {
    let span = match of {
        FieldOf::Input(l) | FieldOf::Let(l) => {
            *decls.get(&l).ok_or_else(|| internal(lw.a.def(flow.flow).span, "a stored local of no declaration"))?
        }
        FieldOf::Hoist(h) => info.hoist(h).span,
        FieldOf::Node(id, _) => ast_span(lw, flow.flow, info.node(id).expr)?,
        _ => lw.a.def(flow.flow).span,
    };
    match info.field_ty(lw.a, of).map_err(|msg| internal(span, msg))? {
        FieldTy::F32 => Ok(Types::float(FloatKind::F32)),
        FieldTy::U32 => Ok(Types::U32),
        FieldTy::Bool => Ok(Types::BOOL),
        FieldTy::Value(ty) => lw.core_ty(ty, &[], span),
        FieldTy::Array(n, part, ty) => {
            let elem = lw.core_ty(ty, &[], span)?;
            let len = super::array_len(n, part, span)?;
            Ok(lw.ty(TyKind::Array(elem, len)))
        }
        FieldTy::State(callee) => {
            let state = lw.flow_state(callee)?;
            Ok(lw.ty(TyKind::Struct(state)))
        }
        FieldTy::Replicas(path, fields, count) => {
            let inner = planned_fields(lw, (flow, &mut *states), decls, info, fields)?;
            let (inner, known) = inner.into_iter().map(|(name, t, f)| ((name, t), f)).unzip();
            let tname = super::generated_name(&format!("{}.{}", lw.plan_name(flow), path), FlowTy::State.name());
            // The state of a replica is a flow's state (§4.6).
            let tid = lw.new_type(tname, TypeDefKind::Struct { fields: inner }, false);
            states.push((tid, known));
            // The array of the states of the replicas (§11.5).
            let state = lw.ty(TyKind::Struct(tid));
            Ok(lw.ty(TyKind::Array(state, count)))
        }
    }
}
