//! §6.4, §11.4, §12.7 (R-655). Compile only. A row alone exceeds the
//! frame limit, even when the outer array fits the C initializer cutoff.
use onsa_tests::c;

const SOURCE: &str = r#"
struct Row: Default { data: [F32; 32768], k: F32 = 3.0 }
struct Declared: Default { data: [F32; 32768] = [1.0; 32768] }
enum E { Off, On(Row) }
impl Default for E {
  rt fn default() -> E { E.On(Row.default()) }
}

rt fn make[T: Default]() -> T { T.default() }
struct Manual { data: [[F32; 32768]; 2], built: [[F32; 32768]; 2], empty: E }
impl Default for Manual {
  rt fn default() -> Manual {
    Manual {
      data: make::[[[F32; 32768]; 2]](),
      built: [par i in 0 ..< 32768 { F32.from(i) }; 2],
      empty: E.Off,
    }
  }
}

struct Mem: Default {
  layer: [[F32; 32768]; 2],
  one: [[F32; 32768]; 1],
  eight: [[F32; 32768]; 8],
  nine: [[F32; 32768]; 9],
  rows: [Row; 9],
  pair: ([F32; 32768], F32),
  declared: Declared,
  choice: E,
  manual: Manual,
}

rt fn put(m: Mem, i: U32, x: F32) -> Mem {
  var n = m
  n.layer[0][i % 32768] = x
  n
}

@export
pub flow f(x: F32 at sample) -> F32 at sample {
  let i = prev~(^i) +% 1
  let m: Mem = prev~(^n)
  let y = m.layer[0][(i +% 1) % 32768]
  let n = put(m, i, x)
  y
}

@export
pub flow ring(x: F32 at sample) -> F32 at sample {
  let m: Row = delay~(^n, 2)
  let n = Row { data: [x; 32768], k: x }
  m.data[0]
}

rt fn make_row(x: F32) -> Row { Row { data: [x; 32768], k: x } }

@export
pub flow saved_delay(x: F32 at sample) -> F32 at sample {
  let m: Row = delay~(^n, 2, make_row(sample_rate()))
  let n = make_row(x)
  m.data[0]
}
"#;

#[test]
fn default_frames() {
    onsa_diag::stack::run(|| {
        let mut loaded = onsa_driver::Loaded::from_input(onsa_driver::PackageInput {
            manifest: Some(onsa_driver::ManifestSource {
                path: "onsa.toml".into(),
                text: r#"[package]
name = "sd"
edition = "2026"
[export]
prefix = "sd_"
[targets.host]
kind = "source"
lang = "c"
platform = "host"
"#
                .into(),
                form: onsa_driver::ManifestForm::File,
            }),
            files: vec![onsa_driver::SourceFile { path: "m.onsa".into(), text: SOURCE.into() }],
            ..Default::default()
        })
        .unwrap();
        let a = onsa_driver::analyze_loaded(&mut loaded).unwrap();
        assert!(a.diagnostics.is_empty(), "{}", onsa_diag::to_text(&loaded.sources, &a.diagnostics));
        let mut out = onsa_driver::build_analyzed(&loaded, &a, "host").unwrap();
        let (name, source) = out.files.iter_mut().find(|(n, _)| n.ends_with(".c")).unwrap();
        // The ring ticks need the old row on the stack (M11-02).
        // Keep the actual initializers, resets and all their callees.
        for name in [" m__ring____tick(", " m__saved_delay____tick("] {
            let tick = source.lines().find(|l| l.contains(name) && l.ends_with('{')).unwrap();
            let start = source.find(tick).unwrap() + tick.len();
            let end = start + source[start..].find("\n}").unwrap();
            source.replace_range(start..end, " (void)s; return x;");
        }
        let name = name.clone();
        let dir = c::scratch_dir("onsa_test", "frames");
        c::write_files(&dir, &out.files).unwrap();
        for (item, opt) in [("c-gcc", "-O2"), ("c-clang", "-O0")] {
            let c::Check::Unit(tool) = c::item(item).unwrap().check else { unreachable!() };
            c::require(tool.cc).unwrap();
            // c-gcc also compiles at -O0.
            let mut flags = out.settings.platform.cflags.clone();
            flags.extend([opt.into(), "-Wframe-larger-than=65536".into()]);
            c::compile_object(&tool, &flags, &dir, &name).unwrap();
        }
        c::keep_or_remove(&dir, "frames");
    });
}
