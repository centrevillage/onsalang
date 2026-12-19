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
    lay_out(&mut b, &Target { bulk: true, ptr: 4, ..Default::default() }, &a.analysis.defs, &a.pkg, &mut ds);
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
            let len = match m.tys.kind(e) {
                TyKind::Struct(id) if matches!(m.ty(*id).kind, TypeDefKind::Event { .. }) => 0,
                _ => N,
            };
            let xs = (0..len).map(|k| input(m, e, k + i)).collect();
            let root = slot(Value::Array(ArrayData::from_values(e, xs, None)));
            Value::Span(SpanRef { root, projs: vec![], start: 0, len })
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

fn render(m: &Module, id: FnId, fns: &FlowFns) -> Result<Vec<u64>, (onsa_diag::Span, String)> {
    let p = &m.fn_(id).params;
    let [prefix @ .., src, _] = &p[..] else { panic!("render signature") };
    let mut args: Vec<_> = prefix.iter().enumerate().map(|(i, p)| input(m, p.ty, i as u32)).collect();
    args.push(if src.ty == Types::U32 { Value::U32(N) } else { input(m, src.ty, 0) });
    args.push(Value::F32(8.0));
    let v = Interp::new(m).call(id, args).map_err(|e| match e {
        onsa_interp::Failure::Panic(p) => (p.span, p.message),
        _ => panic!("{e:?}"),
    })?;
    let mut out = vec![];
    // An event output can be empty. Compare its length even then (§11.6).
    if m.fn_(fns.process.unwrap()).ret == Types::U32 {
        let Value::Struct(fields) = &v else { panic!("Rendered") };
        let [Value::Buf(buf)] = &fields[..] else { panic!("event output") };
        let Value::Array(a) = &*buf.borrow() else { panic!("event buffer") };
        out.push(a.len().into());
    }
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
        for fl in &m.flows {
            for (id, _) in &fl.states {
                let TypeDefKind::Struct { fields } = &b.ty(*id).kind else { unreachable!() };
                assert!(fields.iter().all(|f| !f.0.ends_with(".buf")), "{} {}", c.path, fl.name);
            }
            if b.bulk_of(b.fn_(fl.fns.init).ret).is_none() {
                continue;
            }
            split += 1;
            // Derived-port flows have no render entry.
            let Some(id) = fl.fns.render else { continue };
            let want = render(&m, id, &fl.fns);
            assert_eq!(want, render(&b, id, &fl.fns), "{} {}", c.path, fl.name);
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
    let mut args = Vec::new();
    if f.config.is_some() {
        args.push(zero(m, init.params[0].ty, None));
    }
    args.push(Value::F32(8.0));
    if let Some(p) = init.params.get(args.len()) {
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
        let mut args = vec![input(m, p[1].ty, step * 2)];
        let dst = slot(Value::Array(ArrayData::Unset(N)));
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
        let t = b.fn_(b.flows[1].fns.init).ret;
        assert_eq!(size_align(&b, b.bulk_of(t).unwrap().ty).0, if all { 220 } else { 144 });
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

/// §12.4, §14.2. First two consecutive blocks, then the second input again after reset.
#[test]
fn split_c() {
    use crate::{c, capi};
    use onsa_backend_c::{CUnit, EmitOptions};
    use onsa_core::export::PanicMode;
    use std::process::Command;
    let src = format!(
        "pub {NEST}\npub flow wide(x: F64 at sample) -> F64 at sample {{\n  \
         if~ x < 2.0 {{ delay~(x, 11) }} else {{ delay~(x, 7) }}\n}}\n"
    );
    let (m, mut b) = pair(PackageInput::single_file("dsp.onsa", src.replace("pub flow ", "@export pub flow ")), true);
    onsa_core::target::place_module(
        &mut b,
        &Target { bulk: true, ptr: size_of::<usize>() as u32, ..Default::default() },
    );
    let opts = EmitOptions { package: "dsp".into(), prefix: Some("t_".into()), ..Default::default() };
    let unit = onsa_backend_c::emit(&b, &opts.plan(&b, PanicMode::Poison, true), &opts).unwrap();
    let mut driver = c::driver_preamble(&unit.headers.iter().map(|h| h.0.as_str()).collect::<Vec<_>>());
    driver.push_str("int main(void) {\n  if (!onsa_driver_signals()) return 1;\n");
    let mut expected = Vec::new();
    assert_eq!(unit.flows.len(), 3);
    assert_eq!(unit.flows.len(), m.exports.flows.len());
    for (api, &(_, i)) in unit.flows.iter().zip(&m.exports.flows) {
        assert_eq!(m.flows[i].name, api.flow);
        let ty = &api.process_args.input.as_ref().unwrap().signals()[0].c_type;
        let reset = blocks(&m, i, true);
        for x in blocks(&m, i, false).iter().chain(&reset[N as usize..]) {
            match ty.as_str() {
                "float" => expected.extend_from_slice(&(*x as u32).to_ne_bytes()),
                "double" => expected.extend_from_slice(&x.to_ne_bytes()),
                _ => panic!("unexpected sample type {ty}"),
            }
        }
        use onsa_core::export::{ApiName::*, name};
        let p = capi::state_type(api);
        assert!(capi::params_type(api).is_none());
        let bulk_size = name(&api.symbol, BulkSize);
        let new = name(&api.symbol, New);
        let free = name(&api.symbol, Free);
        let storage = capi::storage(api, "mem", "bulk");
        assert!(api.config_fields.is_none());
        let init =
            |b| capi::init(&mut String::new(), api, "s", b, capi::Cfg::Values(&|_| unreachable!()), "8.0f").unwrap();
        let process =
            capi::process(api, "s", "&params", &|a| Some(if a.output { "y".into() } else { "x".into() }), "N");
        let reset = capi::reset(api, "s");
        driver.push_str(&format!(
            r#"  {{
    {storage}
    enum {{ N = {N} }};
    {p}* s = ({p}*)mem;
    {ty} x[N] = {{0}}, y[N];
    memset(mem, 0xab, sizeof mem);
    memset(y, 0xab, sizeof y);
    if ({null} != 2 || {process} != 1) return 2;
    for (size_t i = 0; i < sizeof mem; ++i) if (mem[i]) return 3;
    for (int i = 0; i < N; ++i) if (y[i] != 0) return 4;
    memset(bulk, 0xab, sizeof bulk);
    if (!{bulk_size} || {init}) return 5;
    for (int k = 0; k < 3; ++k) {{
      if (k == 2) {reset}
      for (int i = 0; i < N; ++i) x[i] = (i + (k ? 3 : 1)) * 0.25f;
      if ({process} || bulk[{bulk_size}] != 0xab) return 6;
      onsa_driver_write(y, sizeof y);
    }}
    s = {new}(8.0f);
    if (!s || {process}) return 7;
    {free}(s);
  }}
"#,
            null = init("NULL"),
            init = init("bulk")
        ));
    }
    driver.push_str("  return 0;\n}\n");
    let dir = c::scratch_dir("onsa_test", "split");
    let mut files = unit.files(&opts);
    files.push(("driver.c".into(), driver));
    c::write_files(&dir, &files).unwrap();
    let mut cmd = Command::new("clang");
    cmd.current_dir(&dir).args(c::CFLAGS).arg(CUnit::source_name("t_", "dsp")).args(["driver.c", "-o", "run", "-lm"]);
    c::compile(&mut cmd, "split").unwrap();
    let run =
        c::run_program(&dir.join("run"), &[], c::Runner::Native, vec![], std::time::Duration::from_secs(5)).unwrap();
    assert!(run.status.is_some_and(|s| s.success()), "{run:?}");
    assert_eq!(run.stdout, expected);
    if let Some(note) = c::keep_or_remove(&dir, "split") {
        eprintln!("{note}");
    }
}
