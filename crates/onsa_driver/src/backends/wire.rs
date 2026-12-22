//! Little-endian render calls (§11.6). Only the active fields go on the wire.
use Value::*;
pub(super) use onsa_backend_c::test_unit::REPLY_OK;
use onsa_core::{CTy, FloatKind, Module, TyKind, TypeDefKind, Types};
use onsa_interp::{ArrayData, Rendered, SpanRef, Value, show, slot};

pub(super) const REPLY_PANIC: u32 = 1;

// The source of render is frames, or the first channel of the first input (§11.6).
fn frames(v: &Value) -> u32 {
    match v {
        U32(n) => *n,
        Span(s) => s.len,
        Struct(xs) | Array(ArrayData::Any(xs)) => frames(&xs[0]),
        _ => unreachable!(),
    }
}

/// Only after render has checked that the full capacity fits U32 (§11.6, S-1411).
pub(crate) fn event_capacity(per_frame: u32, frames: u32, count: u32) -> u32 {
    per_frame * frames + count
}

pub fn request(m: &Module, r: &Rendered) -> Vec<u8> {
    let mut b = u32::try_from(r.flow).unwrap().to_le_bytes().to_vec();
    let flow = &m.flows[r.flow];
    if let Some(per_frame) = flow.out_per_frame {
        let f = &flow.fns;
        let mut args = r.args().skip(usize::from(f.config.is_some()) + usize::from(f.params.is_some()));
        let count = if f.constructors.is_empty() {
            0
        } else {
            let (_, events) = args.next().unwrap();
            let Span(s) = &*events else { unreachable!() };
            s.len
        };
        let capacity = event_capacity(per_frame, frames(&args.next().unwrap().1), count);
        b.extend(capacity.to_le_bytes());
    }
    for (_, v) in r.args() {
        write(&mut b, &v);
    }
    b
}

pub fn response(status: u32, out: &Value) -> Vec<u8> {
    let mut b = status.to_le_bytes().to_vec();
    write(&mut b, out);
    b
}

fn array(b: &mut Vec<u8>, a: &ArrayData, start: u32, len: u32) {
    let range = start as usize..(start + len) as usize;
    match a {
        ArrayData::F32(xs) => {
            b.reserve(4 * len as usize);
            xs[range].iter().for_each(|x| b.extend_from_slice(&x.to_le_bytes()));
        }
        ArrayData::Any(xs) => xs[range].iter().for_each(|x| write(b, x)),
        ArrayData::Unset(_) => unreachable!(),
    }
}

pub fn write(b: &mut Vec<u8>, v: &Value) {
    match v {
        Unit => {}
        Bool(x) => b.push(*x as u8),
        Char(x) => b.extend((*x as u32).to_le_bytes()),
        F32(x) => b.extend(x.to_le_bytes()),
        F64(x) => b.extend(x.to_le_bytes()),
        Tuple(xs) | Struct(xs) | Enum { fields: xs, .. } => {
            if let Enum { tag, .. } = v {
                b.extend(tag.to_le_bytes());
            }
            xs.iter().for_each(|x| write(b, x));
        }
        Event { pos, input, value } => {
            b.extend(pos.to_le_bytes());
            b.extend(input.to_le_bytes());
            write(b, value);
        }
        Array(a) => array(b, a, 0, a.len()),
        Buf(s) => {
            let Array(a) = &*s.borrow() else { unreachable!() };
            b.extend(a.len().to_le_bytes());
            array(b, a, 0, a.len());
        }
        Span(s) => {
            b.extend(s.len.to_le_bytes());
            array(b, &s.array(), s.start, s.len);
        }
        _ => b.extend_from_slice(&v.to_i128().unwrap().to_le_bytes()[..v.int_kind().unwrap().bits() as usize / 8]),
    }
}

pub(super) fn take<'b>(b: &mut &'b [u8], n: usize) -> &'b [u8] {
    let (v, rest) = b.split_at(n);
    *b = rest;
    v
}

pub(super) fn word(b: &mut &[u8]) -> u32 {
    u32::from_le_bytes(take(b, 4).try_into().unwrap())
}

/// A malformed reply is an internal error, not a failed comparison.
pub fn read(m: &Module, ty: CTy, b: &mut &[u8]) -> Value {
    match *m.tys.kind(ty) {
        TyKind::Unit => Unit,
        TyKind::Bool => Bool([false, true][take(b, 1)[0] as usize]),
        TyKind::Char => Char(char::from_u32(word(b)).unwrap()),
        TyKind::Float(FloatKind::F32) => F32(f32::from_bits(word(b))),
        TyKind::Float(FloatKind::F64) => F64(f64::from_le_bytes(take(b, 8).try_into().unwrap())),
        TyKind::Int(k) => {
            let n = k.bits() as usize / 8;
            let mut bytes = [0; 8];
            bytes[..n].copy_from_slice(take(b, n));
            onsa_interp::value::int_value(k, onsa_core::values::integer(k, u64::from_le_bytes(bytes)))
        }
        TyKind::Tuple(ref ts) => Tuple(ts.iter().map(|&t| read(m, t, b)).collect()),
        TyKind::Struct(id) | TyKind::Enum(id) => match &m.ty(id).kind {
            TypeDefKind::Struct { fields } => Struct(fields.iter().map(|&(_, t)| read(m, t, b)).collect()),
            TypeDefKind::Enum { variants } => {
                let tag = word(b);
                Enum { tag, fields: variants[tag as usize].1.iter().map(|&t| read(m, t, b)).collect() }
            }
            TypeDefKind::Event { inputs } => {
                let (pos, input) = (word(b), word(b));
                Event { pos, input, value: Box::new(read(m, inputs[input as usize].1, b)) }
            }
            _ => unreachable!(),
        },
        TyKind::Array(t, _) | TyKind::Buf(t) | TyKind::Span(t) => {
            let len = if let TyKind::Array(_, n) = *m.tys.kind(ty) { n } else { word(b) };
            let a = Array(if t == Types::float(FloatKind::F32) {
                let bytes = take(b, len as usize * 4);
                ArrayData::F32(bytes.chunks_exact(4).map(|x| f32::from_le_bytes(x.try_into().unwrap())).collect())
            } else {
                // The length of a malformed reply is no size to reserve.
                let mut xs = vec![];
                for _ in 0..len {
                    xs.push(read(m, t, b));
                }
                ArrayData::Any(xs)
            });
            match m.tys.kind(ty) {
                TyKind::Span(_) => Span(SpanRef { root: slot(a), projs: vec![], start: 0, len }),
                TyKind::Buf(_) => Buf(slot(a)),
                _ => a,
            }
        }
        _ => unreachable!(),
    }
}

#[derive(Default, Clone, Debug)]
pub struct Stats {
    pub max_error: f64,
    pub other: bool,
    signal: f64,
    error: f64,
}

impl Stats {
    pub(super) fn add(&mut self, s: Self) {
        self.max_error = self.max_error.max(s.max_error);
        self.other |= s.other;
        self.signal += s.signal;
        self.error += s.error;
    }

    pub fn db(&self) -> Option<f64> {
        // S-1445: omit the ratio when either sum is zero or past F64.
        let db = 10. * (self.signal.log10() - self.error.log10());
        (self.signal > 0. && self.error > 0. && db.is_finite()).then_some(db)
    }
}

/// Compare a successful response. With statistics, only a finite sample
/// becoming non-finite fails the test (S-1431).
pub fn compare(
    backend: &str,
    m: &Module,
    ty: CTy,
    events: bool,
    out: &Value,
    mut reply: &[u8],
    stats: Option<&mut Stats>,
) -> Result<(), String> {
    if stats.is_none() && response(REPLY_OK, out) == reply {
        return Ok(());
    }
    assert_eq!(word(&mut reply), REPLY_OK, "unexpected render status");
    Compare { m, events, b: &mut reply, stats }
        .visit(ty, out)
        .map_err(|d| format!("{} in {backend}", d.trim_start_matches('.')))?;
    assert!(reply.is_empty(), "trailing render bytes");
    Ok(())
}

/// NaNs are one value, and the zeros are two (§13.4).
pub(crate) fn same_float(a: f64, b: f64) -> bool {
    a.to_bits() == b.to_bits() || a.is_nan() && b.is_nan()
}

struct Compare<'a, 'b> {
    m: &'a Module,
    events: bool,
    b: &'a mut &'b [u8],
    stats: Option<&'a mut Stats>,
}

impl Compare<'_, '_> {
    fn other<T: PartialEq + std::fmt::Debug>(&mut self, a: T, b: T) -> Result<(), String> {
        if a != b {
            let Some(s) = &mut self.stats else { return Err(format!(" is {a:?} in the interpreter and {b:?}")) };
            s.other = true;
        }
        Ok(())
    }

    fn float(&mut self, a: f64, b: f64) -> bool {
        let Some(s) = &mut self.stats else {
            return !same_float(a, b);
        };
        if a.is_finite() && b.is_finite() {
            let d = a - b;
            s.max_error = s.max_error.max(d.abs());
            s.signal += a * a;
            s.error += d * d;
        }
        a.is_finite() && !b.is_finite()
    }

    fn visit(&mut self, t: CTy, v: &Value) -> Result<(), String> {
        let m = self.m;
        match (v, m.tys.kind(t)) {
            (Struct(xs), TyKind::Struct(id)) => {
                let TypeDefKind::Struct { fields } = &m.ty(*id).kind else { unreachable!() };
                for ((name, ty), x) in fields.iter().zip(xs) {
                    self.visit(*ty, x).map_err(|d| format!(".{name}{d}"))?;
                }
            }
            (Tuple(xs), TyKind::Tuple(ts)) => self.fields(ts, xs)?,
            (Enum { tag, fields }, TyKind::Enum(id)) => {
                let TypeDefKind::Enum { variants } = &m.ty(*id).kind else { unreachable!() };
                let k = word(self.b);
                self.other(*tag, k).map_err(|d| format!(".tag{d}"))?;
                self.fields(&variants[k as usize].1, if k == *tag { fields } else { &[] })?;
            }
            (Event { pos, input, value }, TyKind::Struct(id)) => {
                let TypeDefKind::Event { inputs } = &m.ty(*id).kind else { unreachable!() };
                let (p, k) = (word(self.b), word(self.b));
                self.other(*pos, p).map_err(|d| format!(".pos{d}"))?;
                self.other(*input, k).map_err(|d| format!(".input{d}"))?;
                let payload = std::slice::from_ref(&**value);
                self.fields(&[inputs[k as usize].1], if k == *input { payload } else { &[] })?;
            }
            (Array(a), TyKind::Array(ty, _)) => self.elements(*ty, a, a.len(), false)?,
            (Buf(s), TyKind::Buf(ty)) => {
                let Array(a) = &*s.borrow() else { unreachable!() };
                let n = word(self.b);
                self.elements(*ty, a, n, self.events)?;
            }
            _ => {
                let x = read(m, t, self.b);
                let differs = match (v, &x) {
                    (F32(a), F32(b)) => self.float(*a as f64, *b as f64),
                    (F64(a), F64(b)) => self.float(*a, *b),
                    (Char(a), Char(b)) => return self.other(a, b),
                    (Bool(a), Bool(b)) => return self.other(a, b),
                    (Unit, Unit) => false,
                    _ => return self.other(v.to_i128().unwrap(), x.to_i128().unwrap()),
                };
                if differs {
                    return Err(format!(" is {} in the interpreter and {}", show(m, t, v), show(m, t, &x)));
                }
            }
        }
        Ok(())
    }

    fn fields(&mut self, ts: &[CTy], xs: &[Value]) -> Result<(), String> {
        for (i, &t) in ts.iter().enumerate() {
            if let Some(x) = xs.get(i) {
                self.visit(t, x).map_err(|d| format!(".{i}{d}"))?;
            } else {
                read(self.m, t, self.b);
            }
        }
        Ok(())
    }

    fn elements(&mut self, t: CTy, a: &ArrayData, n: u32, events: bool) -> Result<(), String> {
        self.other(a.len(), n).map_err(|d| format!(".len{d}"))?;
        // S-1445: compare only the aligned prefix of event buffers (pairs, §11.6).
        for i in 0..n {
            if i >= a.len() {
                read(self.m, t, self.b);
                continue;
            }
            let x = match a {
                ArrayData::F32(xs) => &F32(xs[i as usize]),
                ArrayData::Any(xs) => &xs[i as usize],
                _ => unreachable!(),
            };
            if events {
                let Tuple(xs) = x else { unreachable!() };
                let mut peek = *self.b;
                let (pos, other) = (xs[0].as_u32().unwrap(), word(&mut peek));
                if pos != other {
                    self.other(pos, other).map_err(|d| format!("[{i}].pos{d}"))?;
                    for _ in i..n {
                        read(self.m, t, self.b);
                    }
                    break;
                }
            }
            self.visit(t, x).map_err(|d| format!("[{i}]{d}"))?;
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests;
