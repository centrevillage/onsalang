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
    let iface = checked_interface(&a, &checked).unwrap();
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
