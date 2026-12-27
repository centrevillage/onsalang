//! Automatic checks of selected exports (§11.6, §18.2).
use super::{
    Comparison, SelectedFlow, Skip, TestFailure, TestOptions, TestStatus,
    backends::wire,
    failure_of,
    inputs::{Case, FRAMES, Point, SPLIT, Stimulus, inputs, span, std_events},
};
use onsa_core::{FloatKind, FlowMeta, Module, PanicOrigin, TyKind};
use onsa_interp::{ArrayData, Failure, Interp, Value, show, slot};
use std::cell::Cell;

#[derive(Debug, Clone)]
pub struct FlowOutcome {
    pub module: String,
    pub name: String,
    pub failure: Option<TestFailure>,
    pub reason: Option<String>,
}

impl FlowOutcome {
    pub(super) fn skip_reason(selected: &SelectedFlow) -> Option<String> {
        let describe = |skip: &Skip| match skip {
            Skip::Init(x) => format!("`init` input `{x}`"),
            Skip::Sample(x) => format!("`sample` input `{x}` is not floating-point"),
        };
        (!selected.skip.is_empty()).then(|| selected.skip.iter().map(describe).collect::<Vec<_>>().join(", "))
    }

    pub fn status(&self) -> &'static str {
        match (&self.failure, &self.reason) {
            (Some(_), _) => TestStatus::Failed.as_str(),
            (_, Some(_)) => "skipped",
            _ => TestStatus::Ok.as_str(),
        }
    }
}

pub(super) fn run(
    m: &Module,
    flows: &[SelectedFlow],
    opts: &TestOptions,
    cmp: &mut Comparison,
) -> Result<Vec<FlowOutcome>, String> {
    // The live render frame holds the inputs. Defer comparison until the interpreter checks pass.
    let request = Cell::new(None);
    let observe = |r: onsa_interp::Rendered| {
        request.set(Some(wire::request(m, &r)));
        Ok(())
    };
    let mut it = Interp::with_fp(m, opts.fp);
    if opts.backends.is_some() {
        it.on_render(&observe);
    }
    let mut outcomes = Vec::new();
    for selected in flows {
        let (module, name) = selected.key();
        let reason = FlowOutcome::skip_reason(selected);
        let mut result = FlowOutcome { module: module.into(), name: name.into(), failure: None, reason };
        if result.reason.is_none() {
            let flow = &m.flows[selected.index];
            for (i, case) in inputs(&it, selected, opts.seed).into_iter().enumerate() {
                let checked = check(&it, flow, &case, opts);
                let input = request.take();
                let (mut failure, split) = match checked {
                    Err(f) => (*f, false),
                    Ok((_, Some(msg))) => (*assertion(flow, msg), true),
                    Ok(_) if opts.backends.is_none() => continue,
                    Ok((out, None)) => {
                        cmp.compared += usize::from(i == 0);
                        let Err(msg) = cmp.compare(m, selected.index, &out, &input.unwrap()) else { continue };
                        let mut f = assertion(flow, msg);
                        f.backend = Some(cmp.failure.take().unwrap()?);
                        (*f, false)
                    }
                };
                failure.input = Some(describe(m, flow, name, &case, opts, split));
                result.failure = Some(failure);
                break;
            }
        }
        outcomes.push(result);
    }
    Ok(outcomes)
}

// S-1450 (3): checks with no source expression point to the flow name.
fn assertion(flow: &FlowMeta, message: String) -> Box<TestFailure> {
    Box::new(TestFailure {
        message,
        span: flow.name_span,
        calls: vec![],
        origin: PanicOrigin::Assert,
        shown: None,
        input: None,
        backend: None,
        note: None,
    })
}

// Restrict every channel of an In, Out or planar signal to the same frames.
fn window(v: &mut Value, start: u32, len: u32) {
    match v {
        Value::Struct(xs) | Value::Array(ArrayData::Any(xs)) => {
            for x in xs {
                window(x, start, len);
            }
        }
        Value::Span(s) => {
            s.start = start;
            s.len = len;
        }
        _ => unreachable!(),
    }
}

pub(super) fn process_output(m: &Module, flow: &FlowMeta, size: u32) -> (Vec<Value>, Value) {
    let mut joined = Vec::new();
    for &(_, ty, planar) in &flow.outputs {
        let channel = || span(onsa_interp::value::zero_array(m, ty, size, Some(flow.name_span)));
        joined.push(match planar {
            Some(n) => Value::Array(ArrayData::Any((0..n).map(|_| channel()).collect())),
            None => channel(),
        });
    }
    let output_ty = flow.process_views.as_ref().unwrap().1.ty;
    let out = match m.tys.kind(output_ty) {
        TyKind::Struct(_) => Value::Struct(joined.clone()),
        _ => joined[0].clone(),
    };
    (joined, out)
}

fn check(
    it: &Interp,
    flow: &FlowMeta,
    case: &Case,
    _opts: &TestOptions,
) -> Result<(Value, Option<String>), Box<TestFailure>> {
    let m = it.m;
    let f = &flow.fns;
    let render = f.render.unwrap();
    let panic = |e: Failure| match e {
        Failure::Panic(p) => Box::new(failure_of(m, render, p, None)),
        _ => onsa_diag::internal::bug(Some(e.span()), format!("unexpected flow failure: {e:?}")),
    };
    let one = it.call(render, case.args.clone()).map_err(panic)?;
    let [prefix @ .., source, rate] = &case.args[..] else { unreachable!() };
    let state = slot(it.call(f.init, vec![rate.clone()]).map_err(panic)?);
    let (params, events) = prefix.split_at(usize::from(f.params.is_some()));
    let events = events.first().map(|v| {
        let Value::Span(s) = v else { unreachable!() };
        s.array()
    });
    let capacity = |frames, n| flow.out_per_frame.map_or(frames, |a| wire::event_capacity(a, frames, n));
    let size = capacity(FRAMES, events.as_ref().map_or(0, |a| a.len()));
    let (joined, mut out) = process_output(m, flow, size);
    let process = f.process.unwrap();
    let mut written = 0;
    for (start, len) in [(0, SPLIT), (SPLIT, FRAMES - SPLIT)] {
        let mut args = params.to_vec();
        let mut count = 0;
        if let Some(events) = &events {
            let mut block = Vec::new();
            for i in 0..events.len() {
                let mut e = events.get(i);
                let Value::Event { pos, .. } = &mut e else { unreachable!() };
                if (start..start + len).contains(pos) {
                    *pos -= start;
                    block.push(e);
                }
            }
            count = block.len() as u32;
            args.push(span(ArrayData::Any(block)));
        }
        if !flow.sig_inputs.is_empty() {
            let mut input = source.clone();
            window(&mut input, start, len);
            args.push(input);
        } else if flow.out_per_frame.is_some() {
            args.push(Value::U32(len));
        }
        let cap = capacity(len, count);
        window(&mut out, written, cap);
        args.push(out.clone());
        let used = it.call_inout(process, &state, args).map_err(panic)?;
        #[cfg(test)]
        let used = tests::edit(_opts, start, &out, used);
        if flow.out_per_frame.is_some() {
            let Value::U32(n) = used else { unreachable!() };
            if n > cap {
                return Err(assertion(flow, format!("out: {n} events exceed capacity {cap} at frame {start}")));
            }
            let Value::Span(s) = &out else { unreachable!() };
            let Value::Array(ArrayData::Any(xs)) = &mut *s.root.borrow_mut() else { unreachable!() };
            for event in &mut xs[written as usize..(written + n) as usize] {
                let Value::Tuple(pair) = event else { unreachable!() };
                let Value::U32(pos) = &mut pair[0] else { unreachable!() };
                *pos += start;
            }
            written += n;
        } else {
            written += len;
        }
    }
    let difference =
        verify(m, flow, one.struct_fields().unwrap(), &joined, written).map_err(|msg| assertion(flow, msg))?;
    Ok((one, difference))
}

// Check both runs for non-finite values before reporting any difference.
fn verify(
    m: &Module,
    flow: &FlowMeta,
    fields: &[Value],
    joined: &[Value],
    written: u32,
) -> Result<Option<String>, String> {
    let mut difference = None;
    for ((name, ty, _), (a, b)) in flow.outputs.iter().zip(fields.iter().zip(joined)) {
        let mut channel = |path: &str, a: &Value, b: &Value| {
            let (Value::Buf(buf), Value::Span(s)) = (a, b) else { unreachable!() };
            let Value::Array(xs) = &*buf.borrow() else { unreachable!() };
            if flow.out_per_frame.is_some() && xs.len() > s.len {
                return Err(format!("{path}: {} events exceed capacity {}", xs.len(), s.len));
            }
            let ys = s.array();
            let mut bits = Vec::new();
            for (data, len) in [(xs, xs.len()), (&*ys, written)] {
                for i in 0..len {
                    let v = data.get(i);
                    let x = if flow.out_per_frame.is_some() {
                        let Value::Tuple(pair) = &v else { unreachable!() };
                        &pair[1]
                    } else {
                        &v
                    };
                    if x.as_f32().is_some_and(|x| !x.is_finite()) || x.as_f64().is_some_and(|x| !x.is_finite()) {
                        return Err(format!("{path}[{i}] is {}", show(m, *ty, &v)));
                    }
                }
            }
            if difference.is_none() && xs.len() != written {
                difference = Some(format!("{path}.len is {} in one call and {written} in two", xs.len()));
            }
            for i in 0..written {
                if difference.is_some() {
                    break;
                }
                let (x, y) = (xs.get(i), ys.get(i));
                bits.clear();
                wire::write(&mut bits, &x);
                let mid = bits.len();
                wire::write(&mut bits, &y);
                if bits[..mid] != bits[mid..] {
                    let (a, b) = (show(m, *ty, &x), show(m, *ty, &y));
                    difference = Some(format!("{path}[{i}] is {a} in one call and {b} in two"));
                }
            }
            Ok(())
        };
        if let (Value::Array(ArrayData::Any(xs)), Value::Array(ArrayData::Any(ys))) = (a, b) {
            for (i, (x, y)) in xs.iter().zip(ys).enumerate() {
                channel(&format!("{name}[{i}]"), x, y)?;
            }
        } else {
            channel(name, a, b)?;
        }
    }
    Ok(difference)
}

fn describe(m: &Module, flow: &FlowMeta, name: &str, case: &Case, opts: &TestOptions, split: bool) -> String {
    let mut args = Vec::new();
    let mut values = case.args.iter();
    if !flow.params.is_empty() {
        let Some(Value::Struct(xs)) = values.next() else { unreachable!() };
        let fields = flow.params.iter().zip(xs).map(|((key, ty, _), x)| format!("{key}: {}", show(m, *ty, x)));
        args.push(format!("{name}.Params {{ {} }}", fields.collect::<Vec<_>>().join(", ")));
    }
    let mut order = "";
    if !flow.fns.constructors.is_empty() {
        order = if case.reversed { ", reverse events" } else { ", events in declaration order" };
        let Some(Value::Span(s)) = values.next() else { unreachable!() };
        let inputs: Vec<_> = onsa_core::export::event_inputs(m, &flow.fns).collect();
        let events = (0..s.len).map(|i| {
            let Value::Event { pos, input, value } = s.array().get(i) else { unreachable!() };
            let port = &inputs[input as usize];
            let word = |kind| std_events(kind).iter().find(|r| value.as_u32() == Some(r.1)).unwrap().2.into();
            let v = m.std_event(port.declared).map_or_else(|| show(m, port.storage, &value), word);
            format!("{name}.Event.{}({pos}, {v})", port.name)
        });
        args.push(format!("[{}]", events.collect::<Vec<_>>().join(", ")));
    }
    let input = |ty| {
        let (elem, channels) = match *m.tys.kind(ty) {
            TyKind::Array(t, n) => (t, Some(n)),
            _ => (ty, None),
        };
        let signal = match case.stimulus {
            Stimulus::Frames => unreachable!(),
            Stimulus::Silence => format!("[0.0; {FRAMES}]"),
            Stimulus::Noise => "noise".into(),
            Stimulus::Impulse => {
                let TyKind::Float(kind) = m.tys.kind(elem) else { unreachable!() };
                let t = kind.name();
                format!("array.from_fn::[{t}, {FRAMES}](fn(i) {{ if i == 0 {{ 1.0 }} else {{ 0.0 }} }})")
            }
        };
        if let Some(n) = channels { format!("[{signal}; {n}]") } else { signal }
    };
    args.push(match &flow.sig_inputs[..] {
        [] => FRAMES.to_string(),
        [(_, ty)] => input(*ty),
        many => {
            let fields = many.iter().map(|(key, ty)| format!("{key}: {}", input(*ty)));
            format!("{name}.In {{ {} }}", fields.collect::<Vec<_>>().join(", "))
        }
    });
    args.push(show(m, onsa_core::Types::float(FloatKind::F32), case.args.last().unwrap()));
    let point = match case.point {
        Point::Default => "default".into(),
        Point::Low => "low".into(),
        Point::High => "high".into(),
        Point::Random(i) => format!("random {i}"),
    };
    let stimulus = match case.stimulus {
        Stimulus::Noise => format!("noise (--filter {} --seed {})", flow.name, opts.seed),
        Stimulus::Impulse => "impulse (with `use std.array`)".into(),
        Stimulus::Frames => format!("{FRAMES} frames"),
        Stimulus::Silence => "silence".into(),
    };
    let blocks = if split { format!(", [{FRAMES}] vs [{SPLIT}, {}]", FRAMES - SPLIT) } else { String::new() };
    let fp = if matches!(opts.fp, onsa_interp::FpMode::Strict) { "" } else { ", strict-ftz" };
    let call = format!("{name}.render({})", args.join(", "));
    format!("at {point}, {stimulus}{order}{blocks}{fp}, {call}")
}

#[cfg(test)]
mod tests;
