//! R-709 (§12.4, §12.5, §12.7). A table read both where it is made and
//! at sample has one home, including inside a replica.

const TABLE: &str = r#"rt fn table(sr: F32) -> [F32; 512] {
  var t = [sr; 512]
  t[3] = 0.5
  t
}

@export
pub flow f(x: F32 at sample, k: U32 at sample"#;
const PARAM: &str = ", @param(min: 0.0, max: 1.0, default: 0.5) p: F32 at param";
const READ: &str = "let g = tab[2] * 2.0\n  x * g + tab[k % 512]";

fn flow(port: &str, body: &str) -> String {
    format!("{TABLE}{port}) -> F32 at sample {{\n  {body}\n}}\n")
}

fn build(src: &str, bulk: bool) -> (String, String) {
    use onsa_driver::{Loaded, ManifestForm, ManifestSource, PackageInput};
    let mut input = PackageInput::single_file("t.onsa", src);
    input.manifest = Some(ManifestSource {
        path: "onsa.toml".into(),
        text: format!(
            "[package]\nname = 't'\nedition = '2026'\n[export]\nprefix = 't_'\n\
                       [targets.c]\nkind = 'source'\nlang = 'c'\nplatform = 'aarch64-unknown-linux-gnu'\nmemory.bulk = {bulk}\n"
        ),
        form: ManifestForm::File,
    });
    let mut loaded = Loaded::from_input(input).unwrap();
    let (_, files, note) = onsa_driver::build::web(&mut loaded, "c".into(), false).unwrap_or_else(|e| panic!("{e:?}"));
    let (_, c) = files.into_iter().find(|(name, _)| name == "t_t.c").unwrap();
    (String::from_utf8(c).unwrap(), note.unwrap())
}

fn direct(src: &str, bulk: bool, dest: &str) {
    let (c, note) = build(src, bulk);
    assert_eq!(c.matches("t__table(&").count(), 1);
    assert!(c.contains(&format!("t__table(&{dest},")), "{src}");
    assert!(!c.lines().any(|l| l.trim() == "onsa__arr_f32_512 tab;" || l.ends_with(" = tab;")));
    assert!(!note.contains("§12.5") && !note.contains("§12.7"), "{note}");
}

const START: &str = r#"
test "table" {
  var st = f.init(48000.0)
  let xs: [F32; 1] = [2.0]
  let ks: [U32; 1] = [3]
  var ys: [F32; 1] = [0.0]
"#;

#[test]
fn init_table_seeds_a_delay_or_a_gain() {
    let delay = flow("", "let tab = table(sample_rate())\n  let y = delay~(x, 4, tab[2])\n  y + tab[k % 512]");
    let gain = flow("", &format!("@mem(bulk) let tab = table(sample_rate())\n  {READ}"));
    direct(&delay, false, "out->tab");
    direct(&gain, false, "out->tab");
    direct(&gain, true, "out->_bulk->tab");
    for (src, expected) in [(delay, "48000.5"), (gain, "192000.5")] {
        let step = format!("  f.process(inout st, f.In {{ x: xs, k: ks }}, inout ys)\n  assert ys[0] == {expected}");
        super::all_pass(&format!("{src}{START}{step}\n  f.reset(inout st)\n{step}\n}}\n"));
    }
}

#[test]
fn an_inner_table_is_saved_for_the_feedback_store() {
    let src = flow(
        "",
        "let y = {
    let t = table(sample_rate())
    let a = prev~(^b + t[1], t[3])
    let b = a * 0.5 + x
    b + t[k % 512]
  }
  y",
    );
    let (_, note) = build(&src, false);
    assert!(note.contains("t.onsa:10:5: the value here (2 KiB) may use the stack"), "{note}");
    let step = "  f.process(inout st, f.In { x: xs, k: ks }, inout ys)";
    super::all_pass(&format!("{src}{START}{step}\n  assert ys[0] == 2.75\n{step}\n  assert ys[0] == 24003.625\n}}\n"));
}

#[test]
fn remaining_copies_and_stack_values_point_to_the_read() {
    let scale = "flow scale(x: F32 at sample, t: [F32; 512] at param) -> F32 at sample { x * t[3] }";
    let arg = flow(PARAM, "let t = table(p)\n  let g = t[1]\n  scale~(x, t) + g + t[k % 512]");
    let (_, note) = build(&format!("{scale}\n{arg}"), false);
    assert!(note.contains("t.onsa:12:13: `t` (2 KiB) is copied"), "{note}");

    for (value, expected) in
        [("p", "`o` (2 KiB) is copied and may use the stack"), ("sample_rate()", "`t` (2 KiB) may use the stack")]
    {
        let body = format!(
            "let o: Option[[F32; 512]] = if {value} > 0.0 {{ Some(table({value})) }} else {{ None }}
  let g = match o {{ Some(t) => t[1], None => 7.0 }}
  let y = match o {{ Some(t) => x * t[k % 512], None => x }}
  y + g + p"
        );
        let (_, note) = build(&flow(PARAM, &body), false);
        assert!(note.contains(&format!("t.onsa:10:17: {expected}")), "{note}");
    }
}

#[test]
fn param_table_tracks_each_call_and_replica() {
    let body = format!("let tab = table(p)\n  {READ}");
    let par = |range| {
        format!("let res = par i in {range} {{\n  let tab = table(p + F32.from(i))\n  {READ}\n}}\n  res[0] + res[1]")
    };
    for (body, dest, first, second) in [
        (body.clone(), "s->tab", 1.5, 3.5),
        (format!("let res = {{\n  {body}\n}}\n  res"), "s->res__tab", 1.5, 3.5),
        (format!("let res = if p > 0.0 {{\n  {body}\n}} else {{ x }}\n  res"), "s->res__tab", 1.5, 3.5),
        (par("0 ..< 2"), "s->res__par_0.a[i].tab", 7.0, 11.0),
        (par("2 ..< 4"), "s->res__par_0.a[onsa__wsub_u32(i, UINT32_C(2))].tab", 23.0, 27.0),
    ] {
        let src = flow(PARAM, &body);
        direct(&src, false, dest);
        super::all_pass(&format!(
            "{src}{START}\
  f.process(inout st, f.Params {{ p: 0.25 }}, f.In {{ x: xs, k: ks }}, inout ys)
  assert ys[0] == {first:.1}
  f.process(inout st, f.Params {{ p: 0.75 }}, f.In {{ x: xs, k: ks }}, inout ys)
  assert ys[0] == {second:.1}
}}
"
        ));
    }
}

#[test]
fn a_match_reads_the_same_param_field_for_its_part() {
    let src = r#"flow scale(x: F32 at sample, g: F32 at param) -> F32 at sample { x * g }

@export
pub flow f(x: F32 at sample, @param(min: 0, max: 7, default: 2) k: U32 at param) -> F32 at sample {
  let o: Option[U32] = if k > 0 { Some(k) } else { None }
  match o {
    Some(n) => scale~(x, F32.from(n)),
    None => x,
  }
}
"#;
    let (c, _) = build(src, false);
    assert!(c.contains("s->o = ") && !c.contains("__chosen"));
}

#[test]
fn other_stages_patterns_and_reads_keep_their_storage() {
    let b = flow("", "let tab = table(sample_rate())\n  let y = delay~(x, 4)\n  y + tab[k % 512]");
    direct(&b, false, "out->tab");
    let (loaded, analyzed) = super::load(&b);
    let m = onsa_driver::lower_evaluated(&analyzed, onsa_driver::Purpose::Check)
        .unwrap_or_else(|e| panic!("{}", e.render(&loaded.sources)));
    assert!(onsa_core::dump(&m).contains("let tab at s.0"));
    for src in [
        flow(", p: F32 at event", &format!("let tab = table(p)\n  {READ}")),
        flow(
            PARAM,
            "let tab = table(p + F32.from(sample_tick() at (sample / 2)))\n  let g = tab[2] * 2.0\n  x * (g at sample) + (tab at sample)[k % 512]",
        ),
        flow(
            PARAM,
            "let res = par i in 0 ..< 2 {\n  let tab = table(p + F32.from(i))\n  x + tab[k % 512]\n}\n  res[0] + res[1]",
        ),
    ] {
        let (c, note) = build(&src, false);
        assert!(c.contains("t__table(&tab,") && c.contains("tab = tab;"), "{src}");
        assert!(note.contains("§12.5") && note.contains("§12.7"), "{note}");
    }
    let (c, _) = build(&flow(PARAM, &format!("let (tab, z) = (table(p), p)\n  {READ} + z")), false);
    assert!(c.contains("s->tab = g__tuple.f0;"));
}

#[test]
fn a_later_stage_reads_the_original_field_at_its_generated_position() {
    let src = flow(
        PARAM,
        "let o: Option[[F32; 512]] = Some(table(p))
  match o { Some(t) => t[k % 512] + x, None => x }",
    );
    let (_, note) = build(&src, false);
    assert!(note.contains("t.onsa:7:1: the payload taken here (2 KiB) is copied"), "{note}");
}
