//! The shape of a flow and the stimuli shared by the interpreter and C.
use crate::scalar::Scalar;
use onsa_core::{CTy, FlowMeta, FnId, Module, TyKind, TypeDefKind, TypeId, Types};
use onsa_interp::Value;
use onsa_interp::value::int_value;

pub(super) const FRAMES: u32 = 4096;
pub(super) const BLOCK: u32 = 2048;
pub(super) const STIMULI: u32 = 3;
pub(super) const SAMPLE_RATE: f32 = 48000.0;

/// The stimuli and the fixed values the harness feeds (the codec is [`crate::scalar`]).
impl Scalar {
    /// Only normal factors and signed zeros (§15.5, S-1400). Adjacent
    /// channels pair MIN and its successor with factors just below one.
    fn boundary(self, i: usize) -> Value {
        macro_rules! sample {
            ($f:ident) => {{
                let m = $f::MIN_POSITIVE;
                let u = $f::EPSILON;
                [m, 1.0 - u / 2.0, m * (1.0 + u), 1.0 - u, -m, 0.0, -0.0][i % 7]
            }};
        }
        match self {
            Scalar::F32 => Value::F32(sample!(f32)),
            Scalar::F64 => Value::F64(sample!(f64)),
            _ => self.zero(),
        }
    }

    /// One: the value of an impulse.
    pub(super) fn one(self) -> Value {
        match self {
            Scalar::F32 => Value::F32(1.0),
            Scalar::F64 => Value::F64(1.0),
            Scalar::Int(k) => int_value(k, 1),
            Scalar::Bool => Value::Bool(true),
            Scalar::Char => Value::Char('\u{1}'),
        }
    }

    /// A noise sample from the 32-bit state `x`: in [-0.5, 0.5) for the
    /// floats (exact in `f32`); a small range for the integers (-128..=127,
    /// 0..=255 unsigned) so that ordinary arithmetic does not overflow at
    /// once; ASCII for `Char`.
    pub(super) fn noise(self, x: u32) -> Value {
        let f = ((x >> 8) as f32) / 16777216.0 - 0.5;
        match self {
            Scalar::F32 => Value::F32(f),
            Scalar::F64 => Value::F64(f as f64),
            Scalar::Int(k) => int_value(k, (x >> 24) as i128 - if k.signed() { 128 } else { 0 }),
            Scalar::Bool => Value::Bool(x >> 31 == 1),
            Scalar::Char => Value::Char(char::from((x >> 25) as u8)),
        }
    }

    /// Deterministic noise, with a distinct stream for each channel.
    pub(crate) fn noise_stream(self, channel: u32) -> impl Iterator<Item = Value> {
        let mut x = 12345 + channel * 7919;
        std::iter::from_fn(move || {
            x = x.wrapping_mul(1664525).wrapping_add(1013904223);
            Some(self.noise(x))
        })
    }

    /// The value the harness gives an `init` input (no default exists): a
    /// fixed value other than zero.
    pub(super) fn init_value(self) -> Value {
        match self {
            Scalar::F32 => Value::F32(0.25),
            Scalar::F64 => Value::F64(0.25),
            Scalar::Int(k) => int_value(k, 3),
            Scalar::Bool => Value::Bool(true),
            Scalar::Char => Value::Char('a'),
        }
    }

    /// The value of a `param` input: its `@param` default, a value of its
    /// type (§11.7), else zero.
    fn param_value(self, default: Option<onsa_core::ParamNumber>) -> Value {
        use onsa_core::ParamNumber as N;
        match (self, default) {
            (Scalar::F32, Some(N::Float(d))) => Value::F32(d as f32),
            (Scalar::F64, Some(N::Float(d))) => Value::F64(d),
            (Scalar::Int(k), Some(N::Int(d))) => int_value(k, d),
            (Scalar::Bool, Some(N::Bool(b))) => Value::Bool(b),
            (s, _) => s.zero(),
        }
    }
}

/// A `sample` input or an output: its scalar type and its channels (`None`:
/// one buffer; `Some(n)`: `[T; n]`, a buffer per channel).
#[derive(Debug, Clone)]
pub(super) struct Signal {
    pub(super) name: String,
    pub(super) scalar: Scalar,
    pub(super) planar: Option<u32>,
}

impl Signal {
    pub(super) fn channels(&self) -> u32 {
        self.planar.unwrap_or(1)
    }
}

/// What the harness feeds and reads of one flow.
#[derive(Debug, Clone)]
pub(super) struct Shape {
    pub(super) config: Vec<(String, Scalar)>,
    pub(super) params: Vec<(String, Scalar, Value)>,
    pub(super) inputs: Vec<Signal>,
    pub(super) outputs: Vec<Signal>,
    pub(super) events: Vec<Event>,
    pub(super) event_out: Option<(Option<Scalar>, u32)>, // unit has no payload; A (§14.2)
}

#[derive(Debug, Clone)]
pub(super) struct Event {
    pub(super) pos: u32,
    pub(super) input: String,
    pub(super) make: FnId,
    pub(super) declared: CTy,
    pub(super) payload: Option<(Scalar, Value)>,
}

fn struct_fields(m: &Module, id: TypeId) -> &[(String, CTy)] {
    match &m.ty(id).kind {
        TypeDefKind::Struct { fields } => fields,
        _ => &[],
    }
}

fn scalar_of(m: &Module, ty: CTy, what: &str) -> Result<Scalar, String> {
    let name = || onsa_core::dump::type_name(m, ty);
    Scalar::of(m.tys.kind(ty)).ok_or_else(|| format!("{what} of type {} is not a scalar", name()))
}

pub(super) fn signal(m: &Module, name: &str, ty: CTy, planar: Option<u32>, what: &str) -> Result<Signal, String> {
    let (elem, planar) = match (m.tys.kind(ty), planar) {
        (TyKind::Array(e, n), None) => (*e, Some(*n)),
        (_, p) => (ty, p),
    };
    Ok(Signal { name: name.to_string(), scalar: scalar_of(m, elem, &format!("{what} `{name}`"))?, planar })
}

impl Shape {
    /// The shape of a flow, or why the harness cannot drive it.
    pub(super) fn of(m: &Module, meta: &FlowMeta) -> Result<Shape, String> {
        if let Some(d) = onsa_core::export::unsupported_knobs(m, meta, "flow tests") {
            return Err(format!("{}: {}", d.code.as_str(), d.message));
        }
        let config = meta
            .fns
            .config
            .map(|id| struct_fields(m, id))
            .unwrap_or_default()
            .iter()
            .map(|(n, t)| Ok((n.clone(), scalar_of(m, *t, &format!("the `init` input `{n}`"))?)))
            .collect::<Result<_, String>>()?;
        let pfields = meta.fns.params.map(|id| struct_fields(m, id)).unwrap_or_default();
        if pfields.len() != meta.params.len() {
            return Err(format!("{} `param` inputs but {} fields in its params", meta.params.len(), pfields.len()));
        }
        let params = pfields
            .iter()
            .zip(&meta.params)
            .enumerate()
            .map(|(i, ((n, t), (_, _, pm)))| {
                let s = scalar_of(m, *t, &format!("the `param` input `{n}`"))?;
                use onsa_core::params::ParamInputMeta;
                let default = match pm {
                    Some(ParamInputMeta::Param(_)) => {
                        let leaves = m.knobs[&meta.fns.flow.flow].leaves(i).ok_or("unevaluated knobs")?;
                        leaves[0].number(onsa_core::ParamKey::Default)
                    }
                    Some(ParamInputMeta::Host(k)) => Some(k.default()),
                    None => None,
                };
                Ok((n.clone(), s, s.param_value(default)))
            })
            .collect::<Result<_, String>>()?;
        let inputs = meta
            .sig_inputs
            .iter()
            .map(|(n, t)| signal(m, n, *t, None, "the `sample` input"))
            .collect::<Result<_, _>>()?;
        let event_type = |ty| (ty != Types::UNIT).then(|| scalar_of(m, ty, "event")).transpose();
        let ports: Vec<_> = onsa_core::export::event_inputs(m, &meta.fns).collect();
        let mut events = Vec::new();
        // Both sides of the cut; two ticks at the cut even for a single input.
        // Reverse the ports on the second tick to exercise host order (§11.11).
        for (k, pos) in [0, BLOCK - 1, BLOCK, BLOCK, FRAMES - 1].into_iter().enumerate() {
            for j in 0..ports.len() {
                let i = if k == 3 { ports.len() - 1 - j } else { j };
                let port = &ports[i];
                let payload = event_type(port.storage)?.map(|s| {
                    let n = (i + k) % 5;
                    let f = [0.25, -0.5, 1.0, -0.0, 0.75][n];
                    let v = match s {
                        Scalar::Int(t) => int_value(t, [7, 2, 9, 1, 6][n]),
                        Scalar::Bool => Value::Bool([true, false, true, false, true][n]),
                        Scalar::F32 => Value::F32(f),
                        Scalar::F64 => Value::F64(f.into()),
                        Scalar::Char => s.one(),
                    };
                    (s, v)
                });
                events.push(Event {
                    pos,
                    input: port.name.to_owned(),
                    make: port.constructor,
                    declared: port.declared,
                    payload,
                });
            }
        }
        let event_out = if let Some(o) = meta.fns.c_output {
            u32::try_from(u64::from(o.per_frame) * u64::from(FRAMES) + events.len() as u64)
                .map_err(|_| "event capacity exceeds U32")?;
            Some((event_type(m.event_storage(o.value))?, o.per_frame))
        } else {
            None
        };
        let outputs = meta
            .outputs
            .iter()
            .filter(|_| event_out.is_none())
            .map(|(n, t, p)| signal(m, n, *t, *p, "the output"))
            .collect::<Result<_, _>>()?;
        Ok(Shape { config, params, inputs, outputs, events, event_out })
    }

    pub(super) fn has_events(&self) -> bool {
        !self.events.is_empty() || self.event_out.is_some()
    }

    /// The stimulus `k` of every input channel, in order (inputs, then channels).
    pub(super) fn stimuli(&self, k: u32) -> Vec<Vec<Value>> {
        let mut out = Vec::new();
        let mut j = 0u32;
        for s in &self.inputs {
            for _ in 0..s.channels() {
                let mut v = vec![s.scalar.zero(); FRAMES as usize];
                match k {
                    0 => v[0] = s.scalar.one(),
                    1 => {}
                    // A nonzero stream for event producers that divide by the sample.
                    k if k > STIMULI => v.fill(s.scalar.one()),
                    STIMULI => {
                        for (i, e) in v.iter_mut().enumerate() {
                            *e = s.scalar.boundary(i + j as usize);
                        }
                    }
                    _ => {
                        for (e, sample) in v.iter_mut().zip(s.scalar.noise_stream(j)) {
                            *e = sample;
                        }
                    }
                }
                out.push(v);
                j += 1;
            }
        }
        out
    }

    pub(super) fn config_values(&self) -> Vec<Value> {
        self.config.iter().map(|(_, s)| s.init_value()).collect()
    }

    /// The standard input of the C program: `init` values, `param` values, inputs.
    pub(super) fn stdin(&self, stimuli: &[Vec<Value>]) -> Vec<u8> {
        let mut b = Vec::new();
        for ((_, s), v) in self.config.iter().zip(self.config_values()) {
            s.bytes(&v, &mut b);
        }
        for (_, s, v) in &self.params {
            s.bytes(v, &mut b);
        }
        let scalars = self.inputs.iter().flat_map(|s| (0..s.channels()).map(move |_| s.scalar));
        for (s, ch) in scalars.zip(stimuli) {
            for v in ch {
                s.bytes(v, &mut b);
            }
        }
        for (s, v) in self.events.iter().filter_map(|e| e.payload.as_ref()) {
            s.bytes(v, &mut b);
        }
        b
    }
}
