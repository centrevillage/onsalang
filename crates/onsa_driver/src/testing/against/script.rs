//! The sequences of calls one comparison makes, and how a failing one is made small.

use super::super::inputs::{Point, params_at, span, std_events, unit};
use crate::backends::wire;
use onsa_core::{CTy, FloatKind, FlowMeta, Lit, TyKind, Types, export::event_inputs};
use onsa_interp::{ArrayData, Interp, Value, random::Rng, show};

pub(super) const IN_PLACE: u8 = 2;
pub(super) const SHIFTED: u8 = 4;
const HOST_FTZ: u8 = 8;
const ROUND_UP: u8 = 16;
const CROSS: u8 = 32;
const SHARED_INPUTS: u8 = 64;
const FLAGS: [(u8, &str); 6] = [
    (ROUND_UP, "host rounding up"),
    (CROSS, "crossed channels"),
    (SHARED_INPUTS, "shared inputs"),
    (HOST_FTZ, "host in FTZ"),
    (SHIFTED, "samples aligned to one element"),
    (IN_PLACE, "in place"),
];

/// Lengths around the usual vector widths, and the usual blocks.
const FRAMES: [u32; 14] = [0, 1, 2, 3, 5, 16, 31, 32, 33, 64, 64, 64, 127, 256];

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Signal {
    Silence,
    Impulse,
    Square,
    Tiny,
    Loud,
    Noise,
    Special,
}

#[derive(Clone)]
pub(super) enum Step {
    Reset,
    Process(Block),
}

#[derive(Clone)]
pub(super) struct Block {
    pub frames: u32,
    /// `None`: a NULL pointer, which keeps the values given before.
    pub params: Option<Value>,
    pub events: Vec<Value>,
    signal: Signal,
    /// The samples of each channel. A shorter block takes the first ones.
    channels: Vec<ArrayData>,
    pub flags: u8,
}

/// The channels of the sample inputs in declaration order.
pub(super) fn input_channels(interp: &Interp, flow: &FlowMeta) -> Vec<CTy> {
    let of = |&(_, ty): &(_, CTy)| match *interp.m.tys.kind(ty) {
        TyKind::Array(elem, n) => vec![elem; n as usize],
        _ => vec![ty],
    };
    flow.sig_inputs.iter().flat_map(of).collect()
}

impl Block {
    /// The input of `process`: a span of each channel, grouped as the flow declares.
    pub fn input(&self, interp: &Interp, flow: &FlowMeta) -> Option<Value> {
        let mut channels = self.channels.iter().map(|data| {
            let mut v = span(data.clone());
            let Value::Span(s) = &mut v else { unreachable!() };
            s.len = self.frames;
            v
        });
        let mut inputs: Vec<_> = flow
            .sig_inputs
            .iter()
            .map(|(_, ty)| match *interp.m.tys.kind(*ty) {
                TyKind::Array(_, n) => Value::Array(ArrayData::Any(channels.by_ref().take(n as usize).collect())),
                _ => channels.next().unwrap(),
            })
            .collect();
        match inputs.len() {
            0 => None,
            1 => inputs.pop(),
            _ => Some(Value::Struct(inputs)),
        }
    }

    /// The part of a request after the instance.
    pub fn packed(&self) -> Vec<u8> {
        let mut b = vec![self.flags | u8::from(self.params.is_none())];
        b.extend(self.frames.to_le_bytes());
        b.extend((self.events.len() as u32).to_le_bytes());
        self.params.iter().chain(&self.events).for_each(|v| wire::write(&mut b, v));
        for data in &self.channels {
            (0..self.frames).for_each(|i| wire::write(&mut b, &data.get(i)));
        }
        b
    }
}

pub(super) struct Maker<'a, 'm> {
    pub interp: &'m Interp<'m>,
    pub flow: &'a FlowMeta,
    pub rng: Rng,
    /// The limits of the harness.
    pub max_frames: u32,
    pub max_events: u32,
    pub host_ftz: bool,
    /// The target is `strict-ftz`: a subnormal of the host gives no promised value (§15.5).
    pub ftz: bool,
}

impl Maker<'_, '_> {
    fn one_in(&mut self, n: u32) -> bool {
        self.pick(n) == 0
    }

    /// Below `n`. The draws of the tests favor the ends of a range.
    fn pick(&mut self, n: u32) -> u32 {
        ((unit(&mut self.rng) * f64::from(n)) as u32).min(n - 1)
    }

    pub fn script(&mut self, index: u32) -> Vec<Step> {
        let mut signal = Signal::Noise;
        let long = index == super::SCRIPTS;
        let width = self.max_frames.clamp(1, 256);
        let steps = if long { 50000_u32.div_ceil(width) as usize } else { super::STEPS };
        let mut first = true;
        (0..steps)
            .map(|i| {
                if !long && i > 0 && self.one_in(16) {
                    first = true;
                    return Step::Reset;
                }
                let frames =
                    if long { width } else { FRAMES[self.pick(FRAMES.len() as u32) as usize].min(self.max_frames) };
                // Alternate across the three rates so each starts both with and without params.
                let b = self.block(frames, first.then_some(index % 2 != 0), &mut signal);
                first = false;
                Step::Process(b)
            })
            .collect()
    }

    fn block(&mut self, frames: u32, params: Option<bool>, signal: &mut Signal) -> Block {
        use Signal::*;
        if self.one_in(3) {
            // Silence shows how a tail decays.
            *signal = [Silence, Silence, Impulse, Square, Tiny, Loud, Noise, Noise, Special][self.pick(9) as usize];
        }
        let mut flags = 0;
        for (flag, usable) in [(IN_PLACE, true), (SHIFTED, true), (HOST_FTZ, self.host_ftz), (ROUND_UP, self.host_ftz)]
        {
            flags |= if self.one_in(4) && usable { flag } else { 0 };
        }
        if flags & IN_PLACE != 0 {
            if self.one_in(2) {
                flags |= CROSS;
            }
        } else if self.one_in(4) {
            flags |= SHARED_INPUTS;
        }
        let params = (!self.flow.params.is_empty() && params.unwrap_or_else(|| self.one_in(3))).then(|| {
            let point = [Point::Default, Point::Low, Point::High, Point::Random(0), Point::Random(0), Point::Random(0)]
                [self.pick(6) as usize];
            params_at(self.interp, self.flow, point, &mut self.rng)
        });
        let events = self.events(frames);
        let types = input_channels(self.interp, self.flow);
        let mut channels: Vec<ArrayData> = Vec::new();
        for (i, &ty) in types.iter().enumerate() {
            if flags & SHARED_INPUTS != 0
                && let Some(j) = types[..i].iter().position(|&t| ty == t)
            {
                channels.push(channels[j].clone());
            } else {
                channels.push(samples(*signal, ty, frames, Some(&mut self.rng), self.ftz));
            }
        }
        Block { frames, params, events, signal: *signal, channels, flags }
    }

    fn events(&mut self, frames: u32) -> Vec<Value> {
        let m = self.interp.m;
        let inputs: Vec<_> = event_inputs(m, &self.flow.fns).collect();
        if inputs.is_empty() || frames == 0 || self.one_in(2) {
            return vec![];
        }
        let count = if self.one_in(8) { self.max_events } else { (1 + self.pick(5)).min(self.max_events) };
        let mut at: Vec<_> = (0..count).map(|_| self.rng.u32_in(0, frames - 1)).collect();
        at.sort_unstable();
        at.into_iter()
            .map(|pos| {
                let input = &inputs[self.pick(inputs.len() as u32) as usize];
                let lit = match (m.std_event(input.declared), m.tys.kind(input.storage)) {
                    (Some(kind), _) => {
                        let rows = std_events(kind);
                        Lit::Int(rows[self.pick(rows.len() as u32) as usize].1.into())
                    }
                    (None, TyKind::Int(_)) => Lit::Int(self.rng.u32_in(0, 127).into()),
                    (None, TyKind::Float(FloatKind::F32)) => Lit::F32(self.level() as f32),
                    (None, TyKind::Float(FloatKind::F64)) => Lit::F64(self.level()),
                    (None, TyKind::Bool) => Lit::Bool(self.one_in(2)),
                    (None, TyKind::Unit) => Lit::Unit,
                    _ => unreachable!(),
                };
                let value = Box::new(self.interp.literal(&lit, input.storage, self.flow.name_span));
                Value::Event { pos, input: input.number, value }
            })
            .collect()
    }

    fn level(&mut self) -> f64 {
        match self.pick(4) {
            0 => 0.0,
            1 => 1.0,
            _ => unit(&mut self.rng),
        }
    }
}

fn samples(signal: Signal, ty: CTy, frames: u32, mut rng: Option<&mut Rng>, ftz: bool) -> ArrayData {
    let mut noise = || 2.0 * unit(rng.as_mut().expect("noise is not made again")) - 1.0;
    let single = ty == Types::float(FloatKind::F32);
    let samples = (0..frames).map(|i| match signal {
        Signal::Silence => 0.0,
        Signal::Impulse => f64::from(i == 0),
        Signal::Square => [1.0, -1.0][(i / 7 % 2) as usize],
        // Subnormal, or, of a target that gives none, normal with products below the normal range.
        Signal::Tiny if ftz => {
            (1.0 + noise().abs()) * [1.0, -1.0][i as usize % 2] * if single { 2e-38 } else { 3e-308 }
        }
        Signal::Tiny => noise() * if single { 1e-39 } else { 1e-309 },
        Signal::Loud => noise() * 1e4,
        Signal::Noise => noise(),
        Signal::Special => {
            [f64::NAN, f64::INFINITY, f64::NEG_INFINITY, -0.0, if single { f64::from(f32::MAX) } else { f64::MAX }]
                [i as usize % 5]
        }
    });
    if single {
        ArrayData::F32(samples.map(|x| x as f32).collect())
    } else {
        ArrayData::Any(samples.map(Value::F64).collect())
    }
}

pub(super) fn without_host_flags(steps: &[Step]) -> Option<Vec<Step>> {
    let flags = ROUND_UP | HOST_FTZ;
    if !steps.iter().any(|s| matches!(s, Step::Process(b) if b.flags & flags != 0)) {
        return None;
    }
    let mut plain = steps.to_vec();
    for step in &mut plain {
        if let Step::Process(b) = step {
            b.flags &= !flags;
        }
    }
    Some(plain)
}

/// A smaller script that `fails` too: drop steps, then make each of the rest plain. At most `budget` runs.
pub(super) fn shrink<E>(
    mut steps: Vec<Step>,
    input: &[CTy],
    mut budget: usize,
    mut fails: impl FnMut(&[Step]) -> Result<bool, E>,
) -> Result<Vec<Step>, E> {
    let mut size = steps.len().div_ceil(2).max(1);
    loop {
        let (mut i, mut cut) = (0, false);
        while i < steps.len() {
            if budget == 0 {
                return Ok(steps);
            }
            budget -= 1;
            let mut fewer = steps.clone();
            fewer.drain(i..(i + size).min(steps.len()));
            if !fewer.is_empty() && fails(&fewer)? {
                (steps, cut) = (fewer, true);
            } else {
                i += size;
            }
        }
        if size == 1 && !cut {
            break;
        }
        size = (size / 2).max(1);
    }
    for i in 0..steps.len() {
        // Each round tries every plainer form of the step, and starts again from the first that still fails.
        'plainer: while let Step::Process(b) = &steps[i] {
            for form in plainer(b, input) {
                if budget == 0 {
                    return Ok(steps);
                }
                budget -= 1;
                let mut t = steps.clone();
                t[i] = Step::Process(form);
                if fails(&t)? {
                    steps = t;
                    continue 'plainer;
                }
            }
            break;
        }
    }
    Ok(steps)
}

fn plainer(b: &Block, input: &[CTy]) -> Vec<Block> {
    let mut forms = Vec::new();
    for (flag, _) in FLAGS.iter().filter(|f| b.flags & f.0 != 0) {
        let clear = if *flag == IN_PLACE { IN_PLACE | CROSS } else { *flag };
        forms.push(Block { flags: b.flags & !clear, ..b.clone() });
    }
    if b.params.is_some() {
        forms.push(Block { params: None, ..b.clone() });
    }
    if !b.events.is_empty() {
        forms.push(Block { events: vec![], ..b.clone() });
    }
    if b.events.len() > 1 {
        forms.extend((0..b.events.len()).map(|k| {
            let mut fewer = b.clone();
            fewer.events.remove(k);
            fewer
        }));
    }
    for signal in [Signal::Silence, Signal::Impulse] {
        if b.signal == signal {
            break;
        }
        if !input.is_empty() {
            let channels = input.iter().map(|&ty| samples(signal, ty, b.frames, None, false)).collect();
            forms.push(Block { signal, channels, ..b.clone() });
        }
    }
    let mut shorter = vec![b.frames / 2, b.frames.saturating_sub(1)];
    shorter.dedup();
    for frames in shorter.into_iter().filter(|&n| n < b.frames) {
        let mut events = b.events.clone();
        events.retain(|e| matches!(e, Value::Event { pos, .. } if *pos < frames));
        let dropped = events.len() < b.events.len();
        forms.push(Block { frames, events, ..b.clone() });
        if dropped && frames > 0 {
            // Move the late events to the new last frame.
            let mut events = b.events.clone();
            for e in &mut events {
                let Value::Event { pos, .. } = e else { unreachable!() };
                *pos = (*pos).min(frames - 1);
            }
            forms.push(Block { frames, events, ..b.clone() });
        }
    }
    forms
}

pub(super) fn describe(interp: &Interp, flow: &FlowMeta, step: &Step) -> String {
    let m = interp.m;
    let Step::Process(b) = step else { return "reset".into() };
    let mut s = format!("process {} frames", b.frames);
    if !b.channels.is_empty() {
        s.push_str(&format!(" of {}", format!("{:?}", b.signal).to_lowercase()));
    }
    if let Some(Value::Struct(xs)) = &b.params {
        let fields = flow.params.iter().zip(xs).map(|((name, ty, _), x)| format!("{name}: {}", show(m, *ty, x)));
        s.push_str(&format!(", params {{ {} }}", fields.collect::<Vec<_>>().join(", ")));
    } else if !flow.params.is_empty() {
        s.push_str(", params NULL");
    }
    let inputs: Vec<_> = event_inputs(m, &flow.fns).collect();
    for e in &b.events {
        let Value::Event { pos, input, value } = e else { unreachable!() };
        let port = &inputs[*input as usize];
        s.push_str(&format!(", event {}({pos}, {})", port.name, show(m, port.storage, value)));
    }
    for (_, name) in FLAGS.iter().filter(|f| b.flags & f.0 != 0) {
        s.push_str(&format!(", {name}"));
    }
    s
}
