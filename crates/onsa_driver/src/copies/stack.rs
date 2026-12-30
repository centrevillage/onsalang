//! S-1537: large aggregate locals and temporaries of the evaluated Core.
//! The C compiler can eliminate them. Arrays added by the C backend itself
//! (such as output ports) are outside this list.
use super::*;
use onsa_core::walk::*;
use onsa_core::{Block, CTy, FnDef, ItemGraph, LetStorage, Local, StmtKind};

struct Value<'a> {
    span: Span,
    local: Option<&'a Local>,
    part: Option<u32>,
    bytes: u32,
}

struct Locals<'a> {
    m: &'a Module,
    def: &'a FnDef,
    values: Vec<Value<'a>>,
}

impl<'a> Locals<'a> {
    fn add(&mut self, span: Span, local: Option<&'a Local>, part: Option<u32>, ty: CTy) {
        if self.m.tys.is_aggregate(ty) {
            let bytes = onsa_core::size_align(self.m, ty).0;
            if bytes >= NOTED_COPY_BYTES {
                self.values.push(Value { span, local, part, bytes });
            }
        }
    }

    fn block(&mut self, b: &Block) {
        for st in &b.stmts {
            if let StmtKind::Let(l, e) = &st.kind {
                let local = &self.def.locals[l.0 as usize];
                match self.def.let_storage(*l, &self.m.tys) {
                    LetStorage::Declare => self.add(e.span, Some(local), None, local.ty),
                    LetStorage::Split(parts) => {
                        for (i, (ty, home)) in (0..).zip(parts) {
                            if home.is_none() {
                                self.add(e.span, Some(local), Some(i), ty);
                            }
                        }
                    }
                    LetStorage::At(_) | LetStorage::Result => {}
                }
                if self.def.skips_fill(*l) {
                    continue;
                }
            }
            stmt_children(st, &mut |c| self.child(c));
        }
        if let Some(e) = &b.value {
            self.child(Child::Expr(e, Eval::Always, Role::Dest));
        }
    }

    fn child(&mut self, c: Child<'_>) {
        match c {
            Child::Expr(_, Eval::Observed, _) => {}
            Child::Expr(e, _, role) => {
                if role != Role::Dest && (made_apart(e, &self.m.tys) || shape(e) == Shape::Literal) {
                    self.add(e.span, None, None, e.ty);
                }
                expr_children(e, &mut |c| self.child(c));
            }
            Child::Block(b, ..) => self.block(b),
            Child::Place(p, r) => place_children(p, r, &mut |c| self.child(c)),
        }
    }
}

fn stack(m: &Module, sources: &SourceMap) -> Vec<(Entry, NotedCopy)> {
    let graph = ItemGraph::of(m);
    let reach = |root| onsa_core::reach::from_graph(m, &graph, &[root]).fns;
    let mut cache = HashMap::new();
    let mut lines = BTreeMap::new();
    let mut visit = |id: FnId, name: &str, stage, entry| {
        let values = cache.entry(id).or_insert_with(|| {
            let def = m.fn_(id);
            let mut locals = Locals { m, def, values: vec![] };
            if let Some(body) = &def.body {
                locals.block(body);
            }
            locals.values
        });
        for &Value { span, local, part, bytes } in values.iter() {
            let key = (span, stage, entry, local.map(|l| (&l.name, l.written)), part);
            let line = lines.entry(key).or_insert_with(|| {
                let file = sources.file(span.file);
                let at = file.line_col(span.start);
                let text = local.filter(|l| l.written).map_or("", |l| l.name.as_str());
                NotedCopy {
                    file: file.name().into(),
                    line: at.line,
                    col: at.col,
                    span,
                    bytes,
                    stage,
                    flows: BTreeSet::new(),
                    what: what(text, MoveKind::Copy),
                    why: None,
                }
            });
            line.bytes = line.bytes.max(bytes);
            line.flows.insert(name.to_owned());
        }
    };
    for &(_, i) in &m.exports.flows {
        let fl = &m.flows[i];
        let f = &fl.fns;
        let mut process = f.c_process().map(&reach).unwrap_or_default();
        for (stage, root) in f.move_roots() {
            let entry = if root == f.reset { Entry::Reset } else { Entry::Flow };
            for id in reach(root) {
                process.remove(&id);
                visit(id, &fl.name, Some(stage), entry);
            }
        }
        for id in process {
            visit(id, &fl.name, None, Entry::Flow);
        }
        for id in f.params_default.into_iter().flat_map(&reach) {
            visit(id, &fl.name, Some(ClockStage::Init), Entry::Flow);
        }
    }
    for &(_, root, _) in &m.exports.fns {
        for id in reach(root) {
            visit(id, &m.fn_(root).name, None, Entry::Function);
        }
    }
    lines.into_iter().map(|((_, _, entry, ..), line)| (entry, line)).collect()
}

fn copy_lines(copies: &[NotedCopy], values: &[(Entry, NotedCopy)]) -> (Vec<String>, Vec<bool>) {
    // A generated span may cover several locals or several reasons for copying.
    // Join only a unique pair of lines, after grouping replicas and instances.
    let mut pairs = BTreeMap::new();
    for (i, c) in copies.iter().enumerate() {
        pairs.entry((c.span, c.stage, c.bytes, &c.flows)).or_insert((vec![], vec![])).0.push(i);
    }
    for (i, (entry, v)) in values.iter().enumerate() {
        if *entry == Entry::Flow
            && let Some(pair) = pairs.get_mut(&(v.span, v.stage, v.bytes, &v.flows))
        {
            pair.1.push(i);
        }
    }
    let mut lines: Vec<_> = copies.iter().map(NotedCopy::shown).collect();
    let mut merged = vec![false; values.len()];
    for (cs, vs) in pairs.values() {
        if let ([c], [v]) = (&cs[..], &vs[..]) {
            lines[*c] = copies[*c].render(Entry::Flow, "is copied and may use the stack", "§12.7");
            merged[*v] = true;
        }
    }
    (lines, merged)
}

/// The copies and their `build` lines for `audition` (S-1539).
pub fn audition_notes(m: &Module, sources: &SourceMap) -> (Vec<NotedCopy>, Vec<String>) {
    let copies = noted_copies(m, sources);
    if copies.is_empty() {
        return (copies, vec![]);
    }
    let (lines, _) = copy_lines(&copies, &stack(m, sources));
    (copies, lines)
}

pub(super) fn notes(m: &Module, sources: &SourceMap, copies: Vec<NotedCopy>) -> Vec<String> {
    let values = stack(m, sources);
    let (mut lines, merged) = copy_lines(&copies, &values);
    // Keep full spans and tuple parts for pairing. Only the remaining
    // stack lines share a position by their displayed start.
    let mut shown = BTreeMap::new();
    for (i, (entry, v)) in values.iter().enumerate() {
        if !merged[i] {
            let key = (&v.file, v.line, v.col, v.stage, *entry, &v.what, &v.flows);
            let best = shown.entry(key).or_insert((*entry, v));
            if v.bytes > best.1.bytes {
                best.1 = v;
            }
        }
    }
    lines.extend(shown.into_values().map(|(entry, v)| v.render(entry, "may use the stack", "§12.5")));
    lines
}

#[cfg(test)]
mod tests {
    use crate::{Loaded, ManifestForm, ManifestSource, PackageInput};

    #[test]
    fn stack_in_both_arms_and_both_initial_stages() {
        let src = r#"struct Seed { v: F32 }
impl Default for Seed {
  rt fn default() -> Seed {
    var init_buf = [0.0; 256]
    init_buf[42] = 1.0
    Seed { v: init_buf[42] }
  }
}
@export
pub flow seeded(x: F32 at sample) -> F32 at sample {
  let s = prev~(Seed { v: x })
  s.v
}
rt fn pick[const N: U32](a: [F32; N], x: F32) -> F32 {
  var copy = a
  copy[0] = x
  copy[0] + a[0]
}
fn dead(x: F32) -> F32 {
  let unseen = [x; 512]
  unseen[0]
}
fn smaller(x: F32) -> F32 {
  let small = [x; 256]
  small[3]
}
@export
pub fn root(x: F32) -> F32 {
  let low = [x; 255]
  if x > 0.0 {
    let left = [x; 256]
    pick(left, x) + low[0]
  } else {
    let right = [x; 512]
    pick(right, x) + smaller(x)
  }
}
"#;
        let mut input = PackageInput::single_file("m.onsa", src);
        input.manifest = Some(ManifestSource {
            path: "onsa.toml".into(),
            form: ManifestForm::File,
            text: "[package]\nname = 'm'\nedition = '2026'\n[export]\nprefix = 'm_'\n\
                   [targets.c]\nkind = 'source'\nlang = 'c'\nplatform = 'host'\n"
                .into(),
        });
        let mut loaded = Loaded::from_input(input).unwrap();
        let analyzed = crate::analyze_loaded(&mut loaded).unwrap_or_else(|e| panic!("{}", e.render(&loaded.sources)));
        let built = crate::build_analyzed(&loaded, &analyzed, "c").unwrap();
        let lines = crate::copies::notes(&built.module, &loaded.sources);
        assert_eq!(lines.len(), 6, "{lines:?}");
        for stage in ["`init`", "`reset`"] {
            assert!(lines.iter().any(|s| s.contains("`init_buf`") && s.contains(stage)), "{lines:?}");
        }
        for (local, size) in [("left", 1), ("right", 2), ("copy", 2), ("small", 1)] {
            assert!(
                lines.iter().any(|s| s.contains(&format!("`{local}` ({size} KiB)")) && s.contains("`m.root`")),
                "{lines:?}"
            );
        }
    }
}
