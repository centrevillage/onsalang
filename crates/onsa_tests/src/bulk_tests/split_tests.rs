//! §12.4, R-90. Run the same flow with one and two state regions.
use crate::case::{collect, collect_files, repo_root};
use onsa_core::target::{Target, lay_out};
use onsa_core::*;
use onsa_driver::{Loaded, PackageInput, Purpose, analyze_loaded, lower_evaluated};
use onsa_interp::{ArrayData, Interp, SpanRef, Value, slot, zero};

fn pair(input: PackageInput, all: bool) -> (Module, Module) {
    let mut loaded = Loaded::from_input(input).unwrap();
    let a = analyze_loaded(&mut loaded).unwrap_or_else(|e| panic!("{}", e.render(&loaded.sources)));
    assert!(a.diagnostics.is_empty(), "{:?}", a.diagnostics);
    let m = lower_evaluated(&a, Purpose::Flows).unwrap_or_else(|e| panic!("{}", e.render(&loaded.sources)));
    let mut b = m.clone();
    if all {
        for (id, info) in b.flows.iter_mut().flat_map(|fl| &mut fl.states) {
            let TypeDefKind::Struct { fields } = &m.ty(*id).kind else { unreachable!() };
            for ((name, _), x) in fields.iter().zip(info) {
                x.bulk = name.ends_with(".buf");
            }
        }
    }
    let mut ds = vec![];
    lay_out(&mut b, &Target { bulk: true, ptr: 4 }, &a.analysis.defs, &a.pkg, &mut ds);
    assert!(ds.is_empty(), "{ds:?}");
    verify::target(&b).unwrap_or_else(|(e, d)| panic!("{e}\n{d}"));
    (m, b)
}

const N: u32 = 16;

fn input(m: &Module, t: CTy, i: u32) -> Value {
    match *m.tys.kind(t) {
        TyKind::Struct(id) => {
            let TypeDefKind::Struct { fields } = &m.ty(id).kind else { unreachable!() };
            Value::Struct(fields.iter().enumerate().map(|(k, f)| input(m, f.1, i + k as u32)).collect())
        }
        TyKind::Array(e, n) => Value::Array(ArrayData::Any((0..n).map(|k| input(m, e, i + k)).collect())),
        TyKind::Span(e) => {
            let xs = (0..N).map(|k| input(m, e, k + i)).collect();
            let root = slot(Value::Array(ArrayData::from_values(e, xs, None)));
            Value::Span(SpanRef { root, projs: vec![], start: 0, len: N })
        }
        TyKind::Bool => Value::Bool(i % 2 == 1),
        TyKind::Int(k) => onsa_interp::value::int_value(k, (i % 3 + 1).into()),
        TyKind::Float(FloatKind::F32) => Value::F32((i + 1) as f32 * 0.25),
        TyKind::Float(FloatKind::F64) => Value::F64((i + 1) as f64 * 0.25),
        _ => zero(m, t, None),
    }
}

fn bits(v: &Value, out: &mut Vec<u64>) {
    match v {
        Value::Buf(b) => bits(&b.borrow(), out),
        Value::Struct(fs) | Value::Tuple(fs) => fs.iter().for_each(|v| bits(v, out)),
        Value::Enum { tag, fields } => {
            out.push((*tag).into());
            fields.iter().for_each(|v| bits(v, out))
        }
        Value::Array(a) => (0..a.len()).for_each(|k| bits(&a.get(k), out)),
        Value::F32(x) => out.push(x.to_bits().into()),
        Value::F64(x) => out.push(x.to_bits()),
        Value::Bool(x) => out.push((*x).into()),
        Value::Char(x) => out.push(*x as u64),
        Value::Unit => out.push(0),
        _ => out.push(v.to_i128().unwrap() as u64),
    }
}

fn render(m: &Module, id: FnId) -> Result<Vec<u64>, (onsa_diag::Span, String)> {
    let p = &m.fn_(id).params;
    let third = if p[2].ty == Types::U32 { Value::U32(N) } else { input(m, p[2].ty, 0) };
    let args = vec![input(m, p[0].ty, 0), input(m, p[1].ty, 1), third, Value::F32(8.0)];
    let v = Interp::new(m).call(id, args).map_err(|e| match e {
        onsa_interp::Failure::Panic(p) => (p.span, p.message),
        _ => panic!("{e:?}"),
    })?;
    let mut out = vec![];
    bits(&v, &mut out);
    Ok(out)
}

fn sweep(all: bool) {
    let sample = |path: &str| {
        let hash = path.bytes().fold(905u32, |n, b| n.wrapping_mul(31).wrapping_add(b as u32));
        hash % 16 == 0 || path.ends_with("/mem_bulk_values.onsa")
    };
    let (cases, errors) = if all { collect(&repo_root()) } else { collect_files(&repo_root(), &sample) };
    assert!(errors.is_empty(), "{errors:?}");
    let (mut count, mut split, mut runs, mut samples) = (0, 0, 0, 0);
    let mut panics = 0;
    // The flow suites and runnable cases elsewhere, without expected diagnostics.
    for c in cases {
        let setup = c.setup.unwrap();
        let (test, input) = (setup.test, setup.input);
        let runs_flow = test.mode == crate::Mode::Test || test.conformance || !test.host.is_empty();
        if !(runs_flow || test.mode == crate::Mode::Check && c.path.starts_with("tests/spec/flow"))
            || test.unlowered.is_some()
            || !input.files.iter().any(|f| f.text.contains("flow"))
            || input.files.iter().any(|f| !crate::parse_markers(&f.text).unwrap().expected.is_empty())
            || input.manifest.as_ref().is_some_and(|f| !crate::parse_manifest_markers(&f.text).unwrap().is_empty())
        {
            continue;
        }
        let (m, b) = pair(input, true);
        count += usize::from(!m.flows.is_empty());
        for (fl, l) in m.flows.iter().zip(&b.layouts().flows) {
            for (id, _) in &fl.states {
                let TypeDefKind::Struct { fields } = &b.ty(*id).kind else { unreachable!() };
                assert!(fields.iter().all(|f| !f.0.ends_with(".buf")), "{} {}", c.path, fl.name);
            }
            if l.bulk_size == 0 {
                continue;
            }
            split += 1;
            // Event and derived-port flows have no render entry.
            let Some(id) = fl.fns.render else { continue };
            let want = render(&m, id);
            assert_eq!(want, render(&b, id), "{} {}", c.path, fl.name);
            if let Ok(values) = want {
                assert!(!values.is_empty(), "{} {}", c.path, fl.name);
                runs += 1;
                samples += values.len();
            } else {
                panics += 1;
            }
        }
    }
    eprintln!("bulk: {count} cases, {split} split states, {runs} renders, {samples} samples, {panics} matching panics");
    assert!(count > 0 && split > 0 && samples > 0);
}

#[test]
fn bulk_render() {
    onsa_diag::stack::run(|| sweep(false));
}

#[test]
#[ignore = "heavy: the gate item `heavy` runs every flow case"]
fn heavy_bulk_render() {
    onsa_diag::stack::run(|| sweep(true));
}

const NEST: &str = r#"flow line(x: F32 at sample) -> F32 at sample {
  @mem(bulk) let y = vdelay~(x, 1.5, 8)
  let z = delay~(y, 4)
  y + z
}

pub flow voice(x: F32 at sample) -> F32 at sample {
  let a = line~(x)
  let b = line~(a)
  let bank = par~ i in 1..<3 { line~(x * F32.round_from(i)) }
  let c = if~ true { delay~(x, 3) } else { 0.0 }
  a + b + bank[0] + bank[1] + c
}
"#;

fn blocks(m: &Module, flow: usize, reset: bool) -> Vec<u64> {
    let f = &m.flows[flow].fns;
    let it = Interp::new(m);
    let init = m.fn_(f.init);
    let mut args = vec![zero(m, init.params[0].ty, None), Value::F32(8.0)];
    if let Some(p) = init.params.get(2) {
        args.push(onsa_interp::value::unset(m, &onsa_interp::value::state_types(m), p.ty));
    }
    let state = slot(it.call(f.init, args).unwrap());
    let id = f.process.unwrap();
    let mut out = vec![];
    for step in 0..2 {
        if step == 1 && reset {
            it.call_inout(f.reset, &state, vec![]).unwrap();
        }
        let p = &m.fn_(id).params;
        let mut args = vec![zero(m, p[1].ty, None), input(m, p[2].ty, step * 2)];
        let dst = slot(Value::Array(ArrayData::F32(vec![0.0; N as usize])));
        args.push(Value::Span(SpanRef { root: dst.clone(), projs: vec![], start: 0, len: N }));
        it.call_inout(id, &state, args).unwrap();
        bits(&dst.borrow(), &mut out);
    }
    assert_eq!(out.len(), 2 * N as usize);
    out
}

#[test]
fn reset_and_process_twice() {
    for all in [false, true] {
        let (m, b) = pair(PackageInput::single_file("dsp.onsa", NEST), all);
        let d = dump(&b);
        assert_eq!(d.matches("_bulk: ref ").count(), 2);
        assert!(d.contains("type dsp.voice.bank.__State = struct { line_0: dsp.line.State"), "{d}");
        assert_eq!(d.matches(" = ref bulk").count(), 2);
        assert_eq!(b.layouts().flows[1].bulk_size, if all { 220 } else { 144 });
        for flow in 0..2 {
            for reset in [true, false] {
                assert_eq!(blocks(&m, flow, reset), blocks(&b, flow, reset));
            }
            assert_ne!(blocks(&b, flow, true), blocks(&b, flow, false));
        }
    }
}

/// A module with no mark stays as it is, the functions out of the reach too.
#[test]
fn no_mark_no_split() {
    let src = NEST.replace("@mem(bulk) ", "") + "\npub fn unused() -> U32 {\n  1\n}\n";
    let (m, b) = pair(PackageInput::single_file("dsp.onsa", src), false);
    assert!(dump(&m).contains("dsp.unused"));
    assert_eq!(dump(&m), dump(&b));
}

fn body(m: &mut Module, id: FnId) -> &mut Vec<Stmt> {
    &mut m.fns[id.0 as usize].body.as_mut().unwrap().stmts
}

#[test]
fn reject_broken_regions() {
    let (_, m) = pair(PackageInput::single_file("dsp.onsa", NEST), false);
    let child = m.flows[0].fns.init;
    let parent = m.flows[1].fns.init;
    let invalid = |rule, change: &dyn Fn(&mut Module)| {
        let mut b = m.clone();
        change(&mut b);
        let (e, d) = verify::target(&b).expect_err("invalid split");
        assert_eq!(e.rule, rule, "{e}\n{d}");
    };
    // The region the first call of an `init` takes.
    fn region(stmts: &mut [Stmt]) -> &mut Expr {
        let args = stmts.iter_mut().find_map(|s| match &mut s.kind {
            StmtKind::Assign(_, Expr { kind: ExprKind::Call { args, .. }, .. }) => args.last_mut(),
            _ => None,
        });
        &mut args.unwrap().expr
    }
    invalid(Rule::V15, &|b| {
        let inner = body(b, parent).iter_mut().find_map(|s| match &mut s.kind {
            StmtKind::ForRange { body, .. } => Some(&mut body.stmts),
            _ => None,
        });
        let ExprKind::Field { base, .. } = &mut region(inner.unwrap()).kind else { unreachable!() };
        let ExprKind::Index { index, .. } = &mut base.kind else { unreachable!() };
        index.kind = ExprKind::Lit(Lit::Int(0));
    });
    // The region of the other child of the same type.
    invalid(Rule::V15, &|b| {
        let ExprKind::Field { index, .. } = &mut region(body(b, parent)).kind else { unreachable!() };
        *index += 1;
    });
    invalid(Rule::V15, &|b| {
        let ss = body(b, parent);
        let part = region(ss).clone();
        ss.push(Stmt { span: part.span, kind: StmtKind::Expr(part) });
    });
    invalid(Rule::V15, &|b| {
        let ss = body(b, child);
        ss.push(ss[0].clone());
    });
    invalid(Rule::V15, &|b| {
        let s = b.flows[0].fns.state;
        let TypeDefKind::Struct { fields } = &mut b.types[s.0 as usize].kind else { unreachable!() };
        fields.push(fields[0].clone());
        let info = &mut b.flows[0].states[0].1;
        info.push(super::StateField { init: super::FieldInit::Later, ..info[0] });
    });
    invalid(Rule::V17, &|b| {
        body(b, child).remove(1);
    });
    invalid(Rule::V15, &|b| {
        b.flows[0].states[1].1[0].bulk = false;
    });
}
