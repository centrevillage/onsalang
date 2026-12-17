//! An unused declaration is a root only for its own layout (§12.1, S-939).
use super::*;
use crate::{Loaded, PackageInput, Purpose};

#[test]
fn unused_types_do_not_stop_check_build_or_other_layouts() {
    let mut src = String::from("pub struct G0[T] { x: T }\n");
    for i in 1..=11 {
        src.push_str(&format!("pub struct G{i}[T] {{ x: G{}[(T, T)] }}\n", i - 1));
    }
    src.push_str(
        "pub struct SharedField { s: Str }\npub struct Deep { x: G11[F32] }\n\
         pub struct Width { f: fn(F32) -> F32 }\npub struct Good { x: U8, y: F32 }\n",
    );
    let manifest = crate::ManifestSource {
        path: "onsa.toml".into(),
        text: "[package]\nname = \"p\"\nedition = \"2026\"\n[targets.t]\nkind = \"source\"\nlang = \"c\"\nplatform = \"host\"\n".into(),
        form: crate::ManifestForm::File,
    };
    let files = vec![crate::SourceFile { path: "a.onsa".into(), text: src }];
    let mut loaded =
        Loaded::from_input(PackageInput { manifest: Some(manifest), files, ..Default::default() }).unwrap();
    let a = crate::analyze_loaded(&mut loaded).unwrap();
    assert!(a.diagnostics.is_empty(), "{:?}", a.diagnostics);
    crate::lower_evaluated(&a, Purpose::Check).unwrap();
    crate::build::build_analyzed(&loaded, &a, "t").unwrap();
    let ids =
        ["SharedField", "Deep", "Width"].map(|name| {
            DefId(a.analysis.defs.iter().position(|d| d.name == name && a.analysis.modules.is_own(d.module)).unwrap()
                as u32)
        });
    let layouts = onsa_core::lower::type_layouts(&a.pkg, &a.analysis, &ids, &Default::default(), &Default::default());
    let [shared, deep, width] = ids.map(|id| layouts[&id].as_ref());
    assert_eq!(shared.unwrap_err().code, onsa_diag::Code::E0200);
    assert_eq!(deep.unwrap_err().code, onsa_diag::Code::E0422);
    assert!(width.unwrap().pointer);
    let checked = crate::lower_for_check(&a, Purpose::Interface).unwrap();
    let iface = checked_interface(&loaded.sources, &a, &checked).unwrap();
    let mut seen = 0;
    for item in &iface.modules[0].items {
        if let Item::Struct(t) = item
            && t.generics.is_empty()
        {
            seen += 1;
            if t.name == "Good" {
                assert_eq!((t.size, t.align, t.fields[1].offset), (Some(8), Some(4), Some(4)));
            } else {
                assert_eq!((t.size, t.align), (None, None), "{}", t.name);
            }
        }
    }
    assert_eq!(seen, 4);
}

fn sizes(src: &str) -> (String, serde_json::Value) {
    let mut loaded = Loaded::from_input(PackageInput::single_file("dsp.onsa", src)).unwrap();
    let a = crate::analyze_loaded(&mut loaded).unwrap();
    let checked = crate::lower_for_check(&a, Purpose::Interface).unwrap();
    let iface = checked_interface(&loaded.sources, &a, &checked).unwrap();
    let json: serde_json::Value = serde_json::from_str(&render_json(&iface)).unwrap();
    assert_eq!(json["diagnostics"], serde_json::json!([]));
    (render_text(&iface), json["modules"][0]["items"].clone())
}

#[test]
fn size_failure_and_width_are_local_to_the_type() {
    let (text, items) = sizes(
        "pub struct Over { a: [[U8; 65536]; 65536] }\n\
         pub struct Heap { buf: Buf[F32] }\n\
         pub struct Generic[T] { x: T }\n",
    );
    assert!(text.lines().any(|l| l == "pub struct Over  // Copy; no size: E0409 at dsp.onsa:1:12"));
    assert!(text.lines().any(|l| l == "pub struct Heap  // Affine; size depends on the pointer width"));
    let item = |name: &str| items.as_array().unwrap().iter().find(|t| t["name"] == name).unwrap();
    assert_eq!(
        item("Over")["no_size"],
        serde_json::json!({
            "code": "E0409", "span": {"file":"dsp.onsa","line":1,"col":12,"end_line":1,"end_col":16}
        })
    );
    assert_eq!(item("Heap")["size_depends_on"], serde_json::json!(["pointer"]));
    for name in ["Over", "Heap", "Generic"] {
        let t = item(name);
        assert_eq!(t.get("size"), Some(&serde_json::Value::Null));
        assert_eq!(t.get("align"), Some(&serde_json::Value::Null));
        assert_eq!(t.get("no_size").is_some(), name == "Over");
        assert_eq!(t.get("size_depends_on").is_some(), name == "Heap");
    }
}

#[test]
fn size_of_state_and_ordinary_record_containing_it() {
    let (text, items) = sizes(
        "pub flow echo(x: F32 at sample) -> F32 at sample { x }\n\
         pub struct Rack { states: [echo.State; 2], gain: F32 }\n",
    );
    assert!(
        text.lines().any(|l| l.trim() == "pub struct echo.State  // Affine; size 2, bulk 0, align 1, bulk align 1")
    );
    assert!(text.lines().any(|l| l == "pub struct Rack  // Affine; size 8, align 4"));
    let items = items.as_array().unwrap();
    let members = items.iter().find(|t| t["name"] == "echo").unwrap()["members"].as_array().unwrap();
    let state = members.iter().find(|t| t["name"] == "echo.State").unwrap();
    assert_eq!(state["bulk_align"], 1);
    let rack = items.iter().find(|t| t["name"] == "Rack").unwrap();
    assert_eq!(rack["fields"][1]["offset"], 4);
    assert!(rack.get("bulk_align").is_none());
}

#[test]
fn named_bulk_conditions() {
    let (text, items) = sizes(
        "pub flow tap(x: F32 at sample) -> F32 at sample {
  @mem(bulk) let d = delay~(x, 3)
  d
}
pub flow outer(x: F32 at sample) -> F32 at sample { tap~(x) }
pub flow plain(x: F32 at sample) -> F32 at sample { x }
pub struct Rack { state: outer.State }
pub struct Both { rack: Rack, buf: Buf[F32] }
",
    );
    let item = |name: &str| items.as_array().unwrap().iter().find(|t| t["name"] == name).unwrap();
    let state =
        |name: &str| item(name)["members"].as_array().unwrap().iter().find(|t| t["flow_ty"] == "State").unwrap();
    for t in [state("tap"), state("outer"), item("Rack")] {
        assert_eq!(t["size_depends_on"], serde_json::json!(["bulk"]));
        assert!(t["size"].is_number());
    }
    assert!(state("plain").get("size_depends_on").is_none());
    assert_eq!(item("Both")["size_depends_on"], serde_json::json!(["pointer", "bulk"]));
    assert!(item("Both")["size"].is_null());
    assert_eq!(text.matches("differs with bulk memory").count(), 4);
    assert!(text.contains("pub struct Both  // Affine; size depends on the pointer width; differs with bulk memory"));
}
