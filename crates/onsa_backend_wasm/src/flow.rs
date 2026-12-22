//! wasm32 entry points for exported flows (§14.2, §14.4).
use super::*;
use Ins::*;
use export::{ApiName::*, FlowExport, PARAM_DUE, POISONED, ProcessArg, READY};

const STATE: Reg = Reg(0);
const PARAMS: Reg = Reg(1);

pub(super) fn process_args(e: &FlowExport) -> Vec<&'static str> {
    let mut args = vec!["s"];
    if !e.params.is_empty() {
        args.push("params");
    }
    if e.event_ty.is_some() {
        args.extend(["events", "events_len"]);
    }
    if e.input.is_some() {
        args.push("input");
    }
    args.extend(["output", "frames"]);
    args
}

// Reserve the Core views and the optional defaults, in process parameter order.
pub(super) fn frame(m: &Module, e: &FlowExport) -> memory::Frame {
    let f = &m.flows[e.flow].fns;
    let ts: Vec<_> = m.fn_(f.c_process().unwrap()).params[1..].iter().map(|p| p.ty).collect();
    memory::Frame {
        size: target::record_extent(m, &ts).0,
        locals: m.layouts().record_offsets(&ts).into_iter().map(Some).collect(),
        ..Default::default()
    }
}

pub(super) fn publish(
    out: &mut Sections,
    exports: &mut w::ExportSection,
    cx: &Context,
    e: &FlowExport,
    frame: &memory::Frame,
) {
    let m = cx.m;
    let f = &m.flows[e.flow].fns;
    let state = m.fn_(f.init).ret;
    let field = |i: usize| Loc::Mem(STATE, 0, state).field(cx, i as u32, e.at);
    let initialized = field(e.marks.initialized);
    let mark = field(e.marks.poisoned);
    let call = |id| Call(cx.values.calls[&id].index);
    let empty = memory::Frame::default();
    let mut publish = |row, params: &[w::ValType], ret: &[w::ValType], code| {
        boundary::publish(out, exports, e.name(row), params, ret, code)
    };

    let mut init = vec![I32, I32];
    if f.config.is_some() {
        init.push(I32);
    }
    let rate = Reg(init.len() as u32);
    init.push(F32);
    let mut b = Body::entry(cx, &empty, &init);
    b.guarded(e.at, |b| {
        b.put([STATE.load()]);
        if f.config.is_some() {
            b.put([Reg(2).load()]);
        }
        b.put([rate.load()]);
        if e.bulk.is_some() {
            b.put([Reg(1).load()]);
        }
        b.put([call(f.init)]);
        if f.params.is_some() {
            b.write(mark, [I32Const(PARAM_DUE.into())], e.at);
        }
        if let Some(l) = &e.latency {
            let samples = l.samples.map_or(0, |id| {
                let Lit::Int(n) = params::attr_literal(m, id) else { unreachable!() };
                n as i32
            });
            b.put([I32Const(samples)]);
            if let Some(id) = l.seconds {
                let Lit::F32(seconds) = params::attr_literal(m, id) else { unreachable!() };
                b.put([F32Const(seconds.into()), rate.load(), F32Mul, I32TruncSatF32U]);
                b.arithmetic(IntKind::U32, BinOp::Add, Overflow::Sat, Some(e.at));
            }
            let v = b.small[0];
            b.put([v.store()]);
            b.write(field(l.field), [v.load()], e.at);
        }
    });
    for (r, n) in [(STATE, size_align(m, state).0), (Reg(1), target::bulk_size_align(m, state).0)] {
        if n != 0 {
            b.put([r.load(), I32Const(0), I32Const(n as i32), MemoryFill(0)]);
        }
    }
    b.put([I32Const(1)]);
    publish(Init, &init, &[I32], b);

    let one = || Body::entry(cx, &empty, &[I32]);
    let mut b = one();
    b.load(initialized);
    b.open(If(Empty), Label::Other);
    if f.params.is_some() {
        b.load(mark);
    }
    b.put([STATE.load(), call(f.reset)]);
    if f.params.is_some() {
        b.open(If(Empty), Label::Other);
        b.write(mark, [I32Const(PARAM_DUE.into())], e.at);
        b.end();
    }
    b.end();
    publish(Reset, &[I32], &[], b);

    if let Some(pd) = f.params_default {
        let mut b = one();
        b.put([LocalGet(0), call(pd)]);
        publish(ParamsDefault, &[I32], &[], b);
    }
    let mut b = one();
    if let Some(l) = &e.latency {
        b.load(field(l.field));
    } else {
        b.put([I32Const(0)]);
    }
    publish(Latency, &[I32], &[I32], b);

    let mut b = one();
    for (i, (_, p)) in export::parameters(e).enumerate() {
        b.put([LocalGet(0), I32Const(p.number as i32), I32Eq, If(Empty), I32Const(i as i32), Return, End]);
    }
    b.put([I32Const(-1)]);
    publish(ParamIndex, &[I32], &[I32], b);

    let process = f.c_process().unwrap();
    let params = vec![I32; process_args(e).len()];
    let frames = Reg(params.len() as u32 - 1);
    let mut b = Body::entry(cx, frame, &params);
    b.open(Block(Empty), Label::Failed);
    b.load(initialized);
    b.put([I32Eqz, BrIf(b.depth(Label::Failed, 0))]);
    b.load(mark);
    b.put([I32Const(POISONED.into()), I32Eq, BrIf(b.depth(Label::Failed, 0))]);
    let output = Reg(frames.0 - 1);
    b.guarded(e.at, |b| {
        let fp = b.fp;
        let slot = |i: u32| Loc::Mem(fp, frame.locals[i as usize - 1].unwrap(), m.fn_(process).params[i as usize].ty);
        if e.output.is_none() {
            b.put([output.load()]); // destination of the returned count
        }
        b.put([STATE.load()]);
        if let Some(pd) = f.params_default {
            b.load(mark);
            b.put([I32Const(PARAM_DUE.into()), I32Eq]);
            b.open(If(Empty), Label::Other);
            b.put([PARAMS.load(), I32Eqz]);
            b.open(If(Empty), Label::Other);
            b.address(slot(1), e.at);
            b.put([LocalTee(PARAMS.0), call(pd)]);
            b.end();
            b.write(mark, [I32Const(READY.into())], e.at);
            b.end();
        }
        if f.params.is_some() {
            b.put([PARAMS.load()]);
        }
        let mut first = 1 + u32::from(f.params.is_some());
        if e.event_ty.is_some() {
            // A Core Span is passed as two i32s, as in the public ABI.
            b.put([Reg(first).load(), Reg(first + 1).load()]);
            first += 1;
        }
        for (i, arg) in e.input.iter().chain(&e.output).enumerate() {
            let core = first + i as u32;
            let r = Reg(core + u32::from(e.event_ty.is_some()));
            let dst = slot(core);
            b.channels(arg, r, frames, Some(dst), e.at);
            if arg.by_ptr {
                b.address(dst, e.at);
            } else {
                b.load(dst);
            }
        }
        if e.output.is_none() {
            if e.input.is_none() {
                b.put([frames.load()]);
            }
            for word in Loc::Mem(output, 0, Types::U32).words() {
                b.load(word);
            }
        }
        b.put([call(process)]);
        if e.output.is_none() {
            b.put([place::store(m, Types::U32, 8)]);
        }
    });
    b.write(mark, [I32Const(POISONED.into())], e.at);
    b.end();
    if let Some(arg) = &e.output {
        b.channels(arg, output, frames, None, e.at);
    } else {
        b.write(Loc::Mem(output, 8, Types::U32), [I32Const(0)], e.at);
    }
    b.put([I32Const(1)]);
    publish(Process, &params, &[I32], b);
}

impl Body<'_> {
    // A single span has a direct address. Structs and planar signals carry
    // consecutive wasm32 pointers. Zero frames must not read the pointer list.
    fn channels(&mut self, arg: &ProcessArg, r: Reg, frames: Reg, dst: Option<Loc>, at: Span) {
        let cx = self.cx;
        let mut offset = 0;
        let p = self.small[0];
        for (i, s) in arg.signals.iter().enumerate() {
            let view = dst.map(|d| if arg.of.is_some() { d.field(cx, i as u32, at) } else { d });
            for k in 0..s.channels.unwrap_or(1) {
                self.put([frames.load()]);
                self.open(If(Empty), Label::Other);
                if arg.of.is_some() || s.channels.is_some() {
                    self.load(Loc::Mem(r, offset, Types::U32));
                    offset += cx.m.layouts().target.ptr;
                } else {
                    self.put([r.load()]);
                }
                if let Some(d) = view {
                    self.put([p.store(), Else, I32Const(0), p.store()]);
                    self.end();
                    let span = if s.channels.is_some() { d.field(cx, k, at) } else { d };
                    let [data, len] = span.words();
                    self.write(data, [p.load()], at);
                    self.write(len, [frames.load()], at);
                } else {
                    self.put([
                        I32Const(0),
                        frames.load(),
                        I32Const(size_align(cx.m, s.elem).0 as i32),
                        I32Mul,
                        MemoryFill(0),
                    ]);
                    self.end();
                }
            }
        }
    }
}
