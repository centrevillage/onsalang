//! tools §2, S-1507, S-1522. Name the bytes independently of the matcher.
use onsa_core::{CTy, Module, TyKind};
use onsa_driver::flow_plan::{FlowPlan, Head, Kind};
use onsa_driver::{AuditionForm, Loaded, PackageInput};
use onsa_sema::flow::Part;
use std::collections::BTreeMap;
use toml_edit::{DocumentMut, Table};

type Address = (bool, u32);
struct Leaf {
    name: String,
    size: u32,
    below: Option<u32>,
    write_index: bool,
}

type Leaves = BTreeMap<Address, Leaf>;
type Marks = BTreeMap<u32, String>;

fn display_path(mut path: String) -> String {
    while let Some(start) = path.find('[') {
        path.replace_range(start..=path.find(']').unwrap(), "");
    }
    path
}

fn leaves(m: &Module, plan: &FlowPlan, root: CTy) -> (Leaves, Marks) {
    let mut out = Leaves::new();
    let mut marks = Marks::new();
    let mut stack = vec![(root, 0, String::new(), [0, 0])];
    while let Some((ty, id, prefix, base)) = stack.pop() {
        let (_, fields) = m.layouts().state_fields(m, ty);
        let mut fields = fields
            .iter()
            .filter(|f| !matches!(f.layout.name.as_str(), "_sample_rate" | "_latency" | "_poisoned" | "_initialized"));
        for row in &plan.bodies[id].rows {
            let field = fields.next().unwrap();
            let p = &field.layout;
            assert_eq!((row.bulk, row.offset, row.size), (p.bulk, p.offset, p.size));
            let mut name = format!("{prefix}{}", p.name);
            if let Some(at) = row.ready {
                let (_, child) = m.layouts().state_fields(m, field.ty);
                let flag = child.iter().find(|f| f.layout.name == "_initialized").unwrap();
                assert_eq!(at, p.offset + flag.layout.offset);
                assert!(marks.insert(base[0] + at, display_path(name.clone())).is_none());
            }
            let offset = base[usize::from(p.bulk)] + p.offset;
            let bulk = base[1] + p.peer.map_or(0, |peer| peer.0);
            match row.kind {
                Kind::Node(Head::Child(i), _) => stack.push((field.ty, i, format!("{name}."), [offset, bulk])),
                Kind::Node(Head::Par { body, .. }, _) => {
                    let TyKind::Array(elem, n) = *m.tys.kind(field.ty) else { panic!() };
                    for j in 0..n {
                        let at = [
                            offset + j * onsa_core::size_align(m, elem).0,
                            bulk + j * onsa_core::target::bulk_size_align(m, elem).0,
                        ];
                        stack.push((elem, body, format!("{name}[{j}]."), at));
                    }
                }
                Kind::Piece(_, Part::K | Part::F) => continue,
                _ => {
                    let write_index = matches!(row.kind, Kind::Piece(_, Part::W));
                    if write_index || matches!(row.kind, Kind::Node(Head::Delay(_) | Head::Vdelay(_), _)) {
                        name = name.rsplit_once('.').unwrap().0.into();
                    }
                    let leaf = Leaf { name, size: p.size, below: row.below, write_index };
                    assert!(out.insert((p.bulk, offset), leaf).is_none());
                }
            }
        }
        assert!(fields.next().is_none());
    }
    (out, marks)
}

fn plan(common: &str, src: &str) -> (FlowPlan, (Leaves, Marks)) {
    let input = PackageInput::single_file("m.onsa", format!("{common}\n{src}"));
    let mut loaded = Loaded::from_input(input).unwrap();
    let a = onsa_driver::analyze_loaded(&mut loaded).unwrap();
    assert!(a.diagnostics.is_empty(), "{:?}", a.diagnostics);
    let out = onsa_driver::audition(&loaded, &a, "f", AuditionForm::Wasm).unwrap();
    // The plan of the last round of the analysis (§11.3, §11.5): its fields are those of the module.
    let a = out.revised.as_deref().unwrap_or(&a);
    let m = out.module;
    let [(_, root)] = m.exports.flows[..] else { panic!() };
    let p = onsa_driver::flow_plan(a, &m, root).unwrap();
    p.check_indices().unwrap();
    let names = leaves(&m, &p, m.fn_(m.flows[root].fns.init).ret);
    (p, names)
}

fn check(common: &str, case: &Table) {
    let get = |k: &str| case[k].as_str().unwrap();
    eprintln!("{} ({})", get("name"), get("from"));
    let (old, (src, marks)) = plan(common, get("old"));
    let (new, (dst, _)) = plan(common, get("new"));
    let table = onsa_driver::state_map(&old, &new);
    if case.get("none").is_some_and(|n| n.as_bool().unwrap()) {
        assert!(["moves", "init", "ready"].iter().all(|k| !case.contains_key(k)));
        assert!(table.is_none(), "{table:?}");
        return;
    }
    let table = table.expect("expected a state map");
    assert_eq!((&table.from, &table.to), (&old.id, &new.id));
    let mut sources = BTreeMap::new();
    for copy in table.copies {
        let a = src.get(&(copy.old_bulk, copy.old)).unwrap_or_else(|| panic!("missing source {copy:?}"));
        let addr = (copy.new_bulk, copy.new);
        let b = dst.get(&addr).unwrap_or_else(|| panic!("missing destination {copy:?}"));
        assert_eq!((a.size, b.size, b.below, a.write_index), (copy.size, copy.size, copy.below, b.write_index));
        assert!(sources.insert(addr, (&a.name, copy.ready)).is_none(), "duplicate destination {}", b.name);
    }
    let mut names = BTreeMap::new();
    for (addr, leaf) in &dst {
        let from = sources.get(addr);
        if let Some(previous) = names.insert(&leaf.name, from) {
            assert_eq!(previous, from, "inconsistent ring {}", leaf.name);
        }
    }
    let mut moves = vec![];
    let mut init = vec![];
    let mut ready = vec![];
    for (to, from) in names {
        if let Some((_, flags)) = from
            && !flags.is_empty()
        {
            let parts: Vec<_> = flags.iter().map(|at| marks[at].as_str()).collect();
            ready.push(format!("{to} if {}", parts.join(", ")));
        }
        match from.map(|x| x.0) {
            Some(s) if s == to => moves.push(s.clone()),
            Some(s) => moves.push(format!("{s} -> {to}")),
            None => init.push(to.clone()),
        }
    }
    // §11.6 display paths omit replica indices. A name covers a whole
    // component, never a second entry below another displayed name.
    let covers =
        |name: &str, leaf: &str| leaf.strip_prefix(name).is_some_and(|s| s.is_empty() || s.starts_with(['.', '[']));
    for (i, name) in table.init.iter().enumerate() {
        assert!(init.iter().any(|leaf| covers(name, &display_path(leaf.clone()))), "{name} outside {init:?}");
        assert!(!table.init.iter().enumerate().any(|(j, other)| i != j && covers(other, name)));
    }
    match get("name") {
        "key_let_renamed" => assert_eq!(table.init, ["c"]),
        "type_child_delay_length" => assert_eq!(table.init, ["c.d"]),
        "par_part_added_inside" => assert_eq!(table.init, ["v.prev_0"]),
        "value_param_becomes_event" => assert_eq!(table.init, ["v"]),
        "count_added_in_body_under_when" => assert_eq!(table.init, ["a.q"]),
        "upstream_constant_edited" | "mod_when_added" => assert!(table.init.is_empty()),
        _ => {}
    }
    for (key, mut actual) in [("moves", moves), ("init", init), ("ready", ready)] {
        if !case.contains_key(key) && key == "ready" {
            assert!(actual.is_empty(), "{} {key}: {actual:?}", get("name"));
            continue;
        }
        let mut expected: Vec<_> = case[key].as_array().unwrap().iter().map(|x| x.as_str().unwrap()).collect();
        actual.sort();
        expected.sort();
        assert_eq!(actual, expected, "{} {key}", get("name"));
    }
}

#[test]
fn statemap() {
    let doc = include_str!("statemap/cases.toml").parse::<DocumentMut>().unwrap();
    let common = doc.get("common").map_or("", |v| v.as_str().unwrap());
    let cases = doc["case"].as_array_of_tables().unwrap();
    assert!(!cases.is_empty());
    for case in cases {
        check(common, case);
    }
}

#[test]
fn outermost_in_source_order() {
    let (old, _) = plan("", "flow f(x: F32 at sample) -> F32 at sample { x }");
    let (new, _) = plan(
        "",
        r#"
flow g(x: F32 at sample) -> F32 at sample { prev~(x) + delay~(x, 3) }
flow f(x: F32 at sample) -> F32 at sample {
  let z = g~(x)
  let b = g~(x) + g~(x)
  let v = par i in 0..<2 { g~(x) }
  z + b + v[0]
}
"#,
    );
    let table = onsa_driver::state_map(&old, &new).unwrap();
    assert_eq!(table.init, ["z", "b.g_0", "b.g_1", "v"]);
}

#[test]
fn one_over_copy_limit() {
    // One prev per replica and no other state.
    let (p, _) =
        plan("", "flow f(x: F32 at sample) -> F32 at sample {\n  let v = par i in 0..<100001 { prev~(x) }\n  v[0]\n}");
    assert!(onsa_driver::state_map(&p, &p).is_none());
}

#[test]
fn when_inside_down_drives_child() {
    let (p, _) = plan(
        "",
        r#"
flow blk(x: F32 at (sample * 4)) -> F32 at (sample * 4) {
  [x[0], x[1], x[2], x[3]]
}
flow slow() -> F32 at sample {
  let n = prev~(^n) + 1.0
  let b = blk~(n).down~(4)
  n + b
}
flow f(x: F32 at sample) -> F32 at sample {
  let c = true
  let a = (slow~().when~(c).down~(4) at sample)
  a + x
}
"#,
    );
    let table = onsa_driver::state_map(&p, &p).unwrap();
    let rows = &p.bodies[0].rows;
    let guard = rows.iter().find(|r| matches!(r.kind, Kind::Piece(_, Part::Count(0)))).unwrap();
    let (child, base) = rows
        .iter()
        .find_map(|r| match r.kind {
            Kind::Node(Head::Child(i), _) => Some((i, r.offset)),
            _ => None,
        })
        .unwrap();
    let tick = p.bodies[child].rows.iter().find(|r| r.kind == Kind::Tick).unwrap();
    assert!(table.copies.iter().any(|c| c.old == guard.offset && c.new == base + tick.offset));
}

#[test]
fn either_plan_with_a_nested_binding_in_a_child_blocks_the_swap_map() {
    let make = |value| {
        plan(
            "",
            &format!("flow g(x: F32 at sample) -> F32 at sample {{\nlet a = prev~(x)\n{value}\n}}\nflow f(x: F32 at sample) -> F32 at sample {{ g~(x) }}"),
        ).0
    };
    let plain = make("a * a");
    let nested = make("{\nlet t = a\nt * t\n}");
    let bytes = serde_json::to_vec(&nested).unwrap();
    let nested = serde_json::from_slice(&bytes).unwrap();
    assert!(onsa_driver::state_map(&plain, &plain).is_some());
    assert!(onsa_driver::state_map(&plain, &nested).is_none());
    assert!(onsa_driver::state_map(&nested, &plain).is_none());
    assert!(onsa_driver::state_map(&nested, &nested).is_none());
}
