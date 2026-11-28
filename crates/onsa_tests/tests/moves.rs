//! Copy bookkeeping (T4-9, spec §12.7): `Poly.new` builds every `voice.State`
//! in place (no copy of 48 bytes or more), while returning one of two locals
//! must copy.

use std::path::Path;

use onsa_core::MoveKind;

fn lower(mut loaded: onsa_driver::Loaded) -> onsa_core::Module {
    let analyzed = onsa_driver::analyze_loaded(&mut loaded).unwrap_or_else(|e| panic!("{}", e.render(&loaded.sources)));
    assert!(analyzed.diagnostics.is_empty(), "{}", onsa_diag::to_text(&loaded.sources, &analyzed.diagnostics));
    onsa_driver::lower_core(&analyzed).unwrap_or_else(|e| panic!("{}", e.render(&loaded.sources)))
}

#[test]
#[ignore = "W8-05: the normal form (W8-03 U7a1) flattens the block of `array.from_fn` into a local that the struct literal copies, as the C of before and after does; building it in place is W8-05's"]
fn poly_new_builds_states_in_place() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let module = lower(onsa_driver::load(Some(&root.join("tests/spec/examples/voice.onsa"))).unwrap());
    let big: Vec<_> =
        module.moves.iter().filter(|m| module.fn_(m.fn_).name.ends_with("Poly.new") && m.bytes >= 48).collect();
    assert!(big.is_empty(), "unexpected copies in Poly.new: {big:?}");
}

#[test]
fn returning_one_of_two_locals_copies() {
    let input = onsa_driver::PackageInput {
        manifest: None,
        files: vec![onsa_driver::SourceFile {
            path: "pick.onsa".into(),
            text: r#"
pub flow v(x: F32 at sample) -> F32 at sample {
  delay~(x, 16)
}

pub fn pick(c: Bool) -> v.State {
  let a = v.init(48000.0)
  let b = v.init(48000.0)
  if c { a } else { b }
}

pub fn keep() -> v.State {
  let a = v.init(48000.0)
  a
}
"#
            .into(),
        }],
        ..Default::default()
    };
    let module = lower(onsa_driver::Loaded::from_input(input).unwrap());
    let pick: Vec<_> = module.moves.iter().filter(|m| module.fn_(m.fn_).name.ends_with("pick")).collect();
    assert_eq!(pick.len(), 1, "{pick:?}");
    assert_eq!(pick[0].kind, MoveKind::Branch);
    assert!(pick[0].bytes >= 48, "{:?}", pick[0]);
    let keep: Vec<_> = module.moves.iter().filter(|m| module.fn_(m.fn_).name.ends_with("keep")).collect();
    assert!(keep.is_empty(), "NRVO: {keep:?}");
}
