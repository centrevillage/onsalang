use super::*;
use crate::Failure;
use onsa_core::{PanicOrigin, lower};

fn panic_of(f: Failure) -> crate::Panic {
    let Failure::Panic(p) = f else { panic!("{f:?}") };
    p
}

#[test]
fn render_observation() {
    onsa_diag::stack::run(|| {
        use onsa_sema::{Module as Source, Package, parse_file};
        use std::cell::Cell;

        let src = r#"use std.test.{check, gen}
flow g(x: F32 at sample) -> F32 at sample { x }
flow bad(x: I32 at sample) -> I32 at sample { 1 / x }
flow ev(x: U32 at sample) -> U32 at event { Some(x) }
test "direct" { let _ = g.render([1.0], 8.0) }
test "value" {
  let f = g.render
  let _ = f.([1.0], 8.0)
}
fn apply(f: fn!() -> F32 uses {Alloc}) -> F32 uses {Alloc} { f.() }
test "closure" {
  let x: F32 = 1.0
  assert apply(fn() -> F32 { g.render([x], 8.0).out[0] }) == 1.0
}
test "property" {
  check(1, gen.u32(1, 1), fn(i: U32) -> Bool {
    g.render([F32.from(i)], 8.0).out[0] == 1.0
  })
}
test "panic" { let _ = bad.render([0], 8.0) }
test "events" { let _ = ev.render([1], 8.0) }
"#;
        let mut sources = onsa_diag::SourceMap::default();
        let std = onsa_sema::std_modules()
            .iter()
            .map(|m| {
                let id = sources.add(m.file, m.text);
                Source::new(
                    m.segments.iter().map(|s| s.to_string()).collect(),
                    id,
                    m.text.into(),
                    parse_file(id, m.text),
                )
            })
            .collect();
        let id = sources.add("t.onsa", src);
        let user = Source::new(vec!["t".into()], id, src.into(), parse_file(id, src));
        let pkg = Package::new("t", vec![user], vec![Package::std(std).into()]);
        let a = onsa_sema::analyze(&pkg);
        assert!(a.diagnostics.is_empty(), "{}", onsa_diag::to_text(&sources, &a.diagnostics));
        let m = lower(&pkg, &a).unwrap();
        let plain = Interp::new(&m);
        let seen = Cell::new(0);
        let mut it = Interp::new(&m);
        let observe = |r: crate::Rendered| {
            seen.set(seen.get() + 1);
            let f = m.fn_(m.flows[r.flow].fns.render.unwrap());
            assert!(r.args().map(|(ty, _)| ty).eq(f.params.iter().map(|p| p.ty)));
            assert_eq!(r.args().last().unwrap().1.as_f32(), Some(8.0));
            assert!(matches!(&r.out.struct_fields().unwrap()[0], Value::Buf(_)));
            Ok(())
        };
        it.on_render(&observe);
        for (i, flow) in m.flows.iter().enumerate() {
            let Some(g) = flow.fns.render else { continue };
            let body = m.fn_(g).body.as_ref().unwrap();
            assert_eq!(plain.code(g).len(), plain.translate(WBlock(body, true), None).len());
            assert!(matches!(plain.code(g).last(), Some(Op::End)));
            assert!(!plain.code(g).iter().any(|op| matches!(op, Op::Rendered(_) | Op::Return)));
            assert_eq!(it.code(g).len(), plain.code(g).len() + 1);
            assert!(matches!(it.code(g), [.., Op::Rendered(j), Op::End] if *j == i));
        }
        let test =
            |name| FnId(m.fns.iter().position(|f| f.test.as_ref().is_some_and(|t| t.name == name)).unwrap() as u32);
        for name in ["direct", "value", "closure", "property", "events"] {
            it.call(test(name), vec![]).unwrap();
            assert_eq!(seen.replace(0), 1, "{name}");
        }
        assert_eq!(panic_of(it.call(test("panic"), vec![]).unwrap_err()).message, "division by zero");
        assert_eq!(seen.get(), 0);
        let mut failing = Interp::new(&m);
        failing.on_render(&|_| Err("different".into()));
        for (name, site, outer) in [
            ("direct", "g.render([1.0], 8.0)", None),
            ("value", "f.([1.0], 8.0)", None),
            ("closure", "g.render([x], 8.0)", Some("f.()")),
            ("property", "g.render([F32.from(i)], 8.0)", Some("check(")),
        ] {
            let p = panic_of(failing.call(test(name), vec![]).unwrap_err());
            assert_eq!(p.message, "different");
            assert_eq!(p.origin, PanicOrigin::Panic);
            assert_eq!(p.calls[0].span.text_in(src), site);
            assert_eq!(p.calls.len(), 1 + usize::from(outer.is_some()) + usize::from(name == "closure"));
            if let Some(call) = outer {
                assert!(p.calls[1].span.text_in(src).starts_with(call));
            }
            assert_eq!(p.input.as_deref(), (name == "property").then_some("1"));
        }
    });
}

#[test]
#[should_panic(expected = "on_render after evaluation started")]
fn render_observation_must_precede_execution() {
    let m = onsa_core::Module::default();
    let mut it = Interp::new(&m);
    it.enter(|| Ok(())).unwrap();
    it.on_render(&|_| Ok(()));
}
