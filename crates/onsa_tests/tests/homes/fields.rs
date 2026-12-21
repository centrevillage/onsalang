//! §12.7, R-636. Keep the original parameter reads in the input of both lowerings.
use super::*;
use onsa_core::{ExprKind, StmtKind, walk};

const CODE: &str = r#"
pub struct Pos: Default { w: U32 }
pub struct Ring: Default { buf: [F32; 4], w: U32, pos: Pos }

rt fn push_b(r: Ring, x: F32) -> Ring {
  var o = r
  o.buf[r.w] = x
  o.w = (r.w + 1) % 4
  o
}
rt fn push_c2(r: Ring, x: F32) -> Ring {
  var o = r
  o.w = (r.w + 1) % 4
  o.buf[r.w] = x
  o
}
rt fn next(i: U32) -> U32 { (i + 1) % 4 }
rt fn push_n(r: Ring, x: F32) -> Ring {
  var o = r
  o.pos.w = next(r.pos.w)
  if x != 0.0 { o.buf[r.pos.w] = x }
  o
}
rt fn twice(r: Ring, x: F32) -> Ring {
  var o = r
  o.buf[(r.w + r.pos.w) % 4] = x
  o.w = next(r.w)
  o.pos.w = next(next(r.pos.w))
  o
}
rt fn early(r: Ring, x: F32) -> Ring {
  if r.w >= 4 { return r }
  var o = r
  o.buf[r.w] = x
  o.w = r.w + 1
  o
}
rt fn push_e(r: Ring, x: F32) -> Ring {
  var o = r
  o.buf[r.w] = x + r.buf[(r.w + 1) % 4]
  o
}
fn read_only(inout r: Ring) -> Ring {
  var o = r
  o.pos.w = r.w
  o
}
fn apply(f: fn!(U32) -> U32) -> U32 { f.(1) }
fn capture(r: Ring) -> Ring {
  var o = r
  o.w = next(r.w)
  o.pos.w = apply(fn(i) { r.w + i })
  o
}
rt fn changed(inout r: Ring, x: F32) -> Ring {
  var o = r
  r.w = 3
  o.buf[r.w] = x
  r.pos.w = 2
  o.buf[3] = o.buf[3] + F32.from(r.pos.w)
  o
}
rt fn after_write(r: Ring, x: F32) -> Ring {
  var s = r
  changed(inout s, x)
}
fn take(move w: U32) -> U32 { w }
fn consume(r: Ring) -> Ring {
  var o = r
  o.w = take(r.w)
  o
}
fn aggregate(r: Ring) -> Ring {
  var o = r
  o.w = next(r.w)
  o.pos = r.pos
  o
}
fn copy_after(r: Ring) -> Ring {
  var o = r
  let q = r
  o.w = next(r.w)
  o.pos = q.pos
  o
}
fn copy_before(r: Ring) -> Ring {
  let q = r
  let w = next(q.w)
  var o = r
  o.w = w
  o.pos.w = next(r.pos.w)
  o
}
fn different(r: Ring) -> Pos {
  var o = r
  o.pos.w = r.w
  o.pos
}
fn scalar(r: Ring) -> U32 {
  var o = r
  o.pos.w = r.w
  o.pos.w
}
fn nested(r: Ring, yes: Bool) -> Ring {
  if yes {
    var o = r
    o.pos.w = r.w
    o
  } else { r }
}
fn view(r: Ring) -> Ring {
  let v = r.buf.slice(0,4)
  var o = r
  o.buf[r.w] = v[0]
  o
}
"#;

fn source() -> String {
    let mut text = String::from(
        r#"// onsa.toml
// [package]
// name = "fields"
// edition = "2026"
// [export]
// prefix = "f_"
// [targets.t]
// kind = "source"
// lang = "c"
// platform = "host"
// panic = "poison"
// provides = []
// [test]
// spec = ["§11.4", "§11.6", "§12.7"]
// host = [
"#,
    );
    let mut code = String::from(CODE);
    for (name, index) in [
        ("push_b", "(r.w+3)%4"),
        ("push_c2", "(r.w+3)%4"),
        ("push_n", "(r.pos.w+3)%4"),
        ("twice", "(r.w+r.pos.w+1)%4"),
        ("early", "(r.w+3)%4"),
        ("after_write", "3"),
    ] {
        writeln!(
            code,
            "@export\npub flow f_{name}(x: F32 at sample) -> F32 at sample {{
  let r = {name}(prev~(^r), x)
  r.buf[{index}]
}}"
        )
        .unwrap();
        writeln!(
            text,
            r#"// {{ name = "{name}", target = "t", flow = "fields.f_{name}", steps = [
// {{ call = "init", config = {{}}, sample_rate = 48000.0, status = 0 }},
// {{ call = "process", params = {{}}, frames = 3, input = [1.0,2.0,3.0], status = 0, output = [] }},
// {{ call = "process", params = {{}}, frames = 2, input = [-4.0,5.0], status = 0, output = [] }},
// {{ call = "reset" }},
// {{ call = "process", params = {{}}, frames = 5, input = [6.0,7.0,8.0,9.0,-10.0], status = 0, output = [] }},
// ] }},"#
        )
        .unwrap();
    }
    code.push_str("struct Many { a: U32,b: U32,c: U32,d: U32,e: U32,f: U32,g: U32,h: U32,i: U32 }\n");
    for (name, extra) in [("eight", ""), ("nine", "+r.i")] {
        writeln!(
            code,
            "fn {name}(r: Many) -> Many {{\n var o = r\n o.a = r.a+r.b+r.c+r.d+r.e+r.f+r.g+r.h{extra}\n o\n}}"
        )
        .unwrap();
    }
    format!("{text}// ]\n{code}")
}

#[test]
fn saved_fields() {
    onsa_diag::stack::run(|| {
        let text = source();
        let mut frag = fragment::parse(&text).unwrap().unwrap();
        let mut loaded = onsa_driver::Loaded::from_input(onsa_driver::PackageInput {
            manifest: frag.manifest_source("fields.onsa"),
            files: vec![onsa_driver::SourceFile { path: "fields.onsa".into(), text }],
            ..Default::default()
        })
        .unwrap();
        let a = onsa_driver::analyze_loaded(&mut loaded).unwrap();
        assert!(a.diagnostics.is_empty(), "{}", onsa_diag::to_text(&loaded.sources, &a.diagnostics));
        let original = onsa_driver::lower_evaluated(&a, onsa_driver::Purpose::TestUnnormalized).unwrap();
        let out = onsa_driver::build_analyzed(&loaded, &a, "t").unwrap();
        let m = &out.module;
        let bound = onsa_interp::with_homes(m);
        let plain = Interp::new(m);
        assert_eq!(frag.test.host.len(), 6);
        for seq in &mut frag.test.host {
            let want = super::reuse::samples(&Interp::new(&original), seq);
            let mut xs = [1., 2., 3., -4., 5., 6., 7., 8., 9., -10.];
            if seq.name == "early" {
                xs[4] = -4.;
                xs[9] = 9.;
            } else if seq.name == "after_write" {
                xs = xs.map(|x| x + 2.);
            }
            assert_eq!(want, xs.map(f32::to_bits), "{}", seq.name);
            for it in [&plain, &Interp::new(&bound)] {
                assert_eq!(super::reuse::samples(it, seq), want, "{}", seq.name);
            }
            let mut values = xs.into_iter().map(|x| toml::Value::Float(x.into()));
            for step in &mut seq.steps {
                if let host::Call::Process = step.call {
                    step.output =
                        Some(toml::Value::Array(values.by_ref().take(step.frames.unwrap() as usize).collect()));
                }
            }
            assert!(values.next().is_none());
        }
        let run = host::run_target("t", &frag.test.host.iter().collect::<Vec<_>>(), &out);
        assert_eq!(run.results.len(), frag.test.host.len(), "{run:?}");
        for seq in &run.results {
            assert!(matches!(seq.outcome, host::Outcome::Passed { compared } if compared > 0), "{run:?}");
        }
        for (name, saves, reuse) in [
            ("push_b", 1, true),
            ("push_c2", 1, true),
            ("push_n", 1, true),
            ("twice", 2, true),
            ("early", 0, false),
            ("eight", 8, true),
            ("nine", 0, false),
            ("push_e", 0, false),
            ("changed", 0, false),
            ("consume", 0, false),
            ("aggregate", 0, false),
            ("copy_after", 0, false),
            ("copy_before", 1, true),
            ("read_only", 0, false),
            ("capture", 0, false),
            ("different", 0, false),
            ("scalar", 0, false),
            ("nested", 0, false),
            ("view", 0, false),
        ] {
            let f = m.fn_(plain.fn_by_name(&format!("fields.{name}")).unwrap());
            let r = f.params[0].local;
            let mut n = 0;
            walk::walk_decls(f.body.as_ref().unwrap(), &mut |d| {
                if let walk::Met::Decl(s, _) = d
                    && let StmtKind::Let(_, e) = &s.kind
                    && matches!(e.kind, ExprKind::Field { .. })
                    && e.place_root() == Some(r)
                {
                    assert!(m.tys.is_scalar(e.ty), "{name}");
                    n += 1;
                }
            });
            assert_eq!(n, saves, "{name}");
            assert_eq!(f.reuse, reuse.then_some(r), "{name}");
            if name == "copy_before" {
                let stmts = &f.body.as_ref().unwrap().stmts;
                let result = f.ret_local.unwrap().local;
                let k = stmts.iter().position(|s| matches!(s.kind, StmtKind::Let(l, _) if l == result)).unwrap();
                assert!(
                    matches!(&stmts[k - 1].kind, StmtKind::Let(_, e) if e.place_root() == Some(r) && m.tys.is_scalar(e.ty))
                );
            }
        }
    });
}
