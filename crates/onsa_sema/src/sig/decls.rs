//! The order of the declarations of types and their cycles (§4.4, §18.1;
//! S-730, S-734, S-744; R-02, R-182, R-298, R-303), at the head of the stage
//! of the signatures, from the AST and the names alone: no type is lowered
//! to make it.
//!
//! A struct, an enum and a struct a flow generates of its inputs (`Config`,
//! `Params`, §11.6) is a point "as a value"; an alias is two, "as a value"
//! and "anywhere"; a constant one, "anywhere". A point as a value has an
//! edge to what its declaration holds as a value (a field, the contents of a
//! variant, a tuple, a fixed array, an argument of a generic type where that
//! type holds its parameter as a value, of `Option` and `Result`) and to the
//! constants a length or a const argument there reads (§4.4). A point
//! anywhere has an edge to every alias and constant its type names: what is
//! lowered before it; a constant has the edges of both from its type
//! (S-744). Whether a generic type holds a parameter as a value
//! depends on the others: each place is gathered with the arguments it is
//! under, and the least solution of those Horn clauses is found by counting.
//!
//! A strongly connected component with an edge in it is a cycle, and the
//! cycles that share a declaration are one: an E0311 each. The aliases and
//! the constants of the modules are lowered in the order of the components,
//! sinks first, so that none reads another not lowered and none recurses
//! (a chain of 20 000 aliases, R-298), each once (R-303). The graph is O(D +
//! T) (D declarations, T nodes of the types written in them), and every walk
//! is as deep as a type written (§2.5).

use onsa_syntax::ast::ExprId;
use onsa_syntax::constexpr::{ConstForm, NameChain};
use serde::{Deserialize, Serialize};

use super::*;
use crate::names::builtin_ty;
use crate::names::collect::reads_members;

/// What the order of the declarations leaves to the later stages.
#[derive(Debug, Default, Clone, Serialize, Deserialize)]
pub struct Decls {
    /// The declarations of a cycle: a name of one is the error type, and a
    /// constant of one has no value, with no diagnostic (§18.1).
    pub(crate) cyclic: HashSet<DefId>,
    /// The types written that name one of a cycle with the count of its
    /// parameters, as they would be: their arguments are judged as written
    /// (`Sema::wellformed`, R-327).
    pub(crate) cyclic_at: HashMap<(ModId, TypeId), TyId>,
    /// The aliases lowered (`true`) or being lowered (`false`).
    pub(crate) lowered: HashMap<DefId, bool>,
    /// The aliases in the order they were lowered: an alias after those its
    /// right side names (`Sema::wellformed`, S-757).
    pub(crate) aliases: Vec<DefId>,
    /// What the head of the right side of each alias names, through the
    /// aliases there ([`Sema::alias_heads`]).
    pub(crate) heads: HashMap<DefId, Option<Entity>>,
    /// The declaration the order lowers now: an alias it reads that is not
    /// lowered is an edge the graph missed (an internal error, R-440).
    #[serde(skip)]
    pub(crate) ordering: Option<DefId>,
    /// The graph of the declarations walked: of std's in a base, on which a
    /// continued analysis walks its own alone ([`Sema::order_declarations`]).
    pub(crate) graph: Walked,
}

/// The generic arguments `(e, k)` a place is under, a chain of
/// [`Graph::chains`] shared by the places under it (0: none): it is held as
/// a value when each of them is.
type Under = usize;

/// A point: a declaration, anywhere or as a value.
type Point = (DefId, bool);

/// The points, edges and clauses of the declarations walked, in the order
/// of their defs.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub(crate) struct Walked {
    points: HashMap<Point, usize>,
    of: Vec<Point>,
    edges: Vec<(usize, usize, Under)>,
    /// `(d, i)`: `d` holds its parameter `i` as a value if all of these do.
    clauses: Vec<((DefId, u32), Under)>,
    /// The last argument of a chain and the chain it is under.
    chains: Vec<((DefId, u32), Under)>,
}

impl Default for Walked {
    fn default() -> Self {
        let (points, of, edges, clauses) = Default::default();
        Walked { points, of, edges, clauses, chains: vec![((DefId(0), 0), 0)] }
    }
}

#[cfg(test)]
impl Walked {
    /// All but the table of the points, which [`Self::of`] tells.
    pub(crate) fn shown(&self) -> String {
        format!("{:?}", (&self.of, &self.edges, &self.clauses, &self.chains))
    }
}

struct Graph<'a> {
    a: &'a Analysis,
    w: Walked,
}

/// One walk, from the point `from`, in the module `m` of `ast`: the names of
/// the parameters in scope and what `Self` names.
struct From<'w> {
    m: ModId,
    ast: &'w Ast,
    from: usize,
    anywhere: bool,
    generics: Vec<&'w str>,
    this: Option<Entity>,
}

impl Graph<'_> {
    fn point(&mut self, p: Point) -> usize {
        let n = self.w.of.len();
        let of = &mut self.w.of;
        *self.w.points.entry(p).or_insert_with(|| {
            of.push(p);
            n
        })
    }

    fn edge(&mut self, w: &From, to: Point, under: Under) {
        let to = self.point(to);
        self.w.edges.push((w.from, to, if w.anywhere { 0 } else { under }));
    }

    fn ty(&mut self, w: &From, t: TypeId, value: bool, under: Under) {
        if !value && !w.anywhere {
            return;
        }
        match &w.ast.ty(t).kind {
            TypeKind::Tuple(ts) => ts.iter().for_each(|&x| self.ty(w, x, value, under)),
            TypeKind::Array { elem, len } => {
                self.ty(w, *elem, value, under);
                self.expr(w, *len, value, under);
            }
            TypeKind::Fn { params, ret, .. } => {
                params.iter().map(|p| p.1).chain(*ret).for_each(|x| self.ty(w, x, false, under));
            }
            TypeKind::ConstArg(e) => self.expr(w, *e, value, under),
            TypeKind::Path { path, args } => self.named(w, path, args, value, under),
            TypeKind::Unit | TypeKind::Error => {}
        }
    }

    fn named(&mut self, w: &From, path: &Path, args: &[TypeId], value: bool, under: Under) {
        if let [seg] = &path.segments[..]
            && let Some(i) = w.generics.iter().position(|g| *g == seg.name)
        {
            if value && !w.anywhere {
                self.w.clauses.push(((self.w.of[w.from].0, i as u32), under));
            }
            return;
        }
        let a = self.a;
        let mut held: Option<(DefId, &[GenericDef])> = None;
        let reached = self.reached(w, path);
        match reached.get(path.segments.len() - 1).copied() {
            Some(Entity::Def(d) | Entity::Member(d)) => match &a.def(d).kind {
                DefKind::Struct(_) | DefKind::Enum(_) => {
                    if !w.anywhere {
                        self.edge(w, (d, false), under);
                    }
                    held = Some((d, a.def(d).generics()));
                }
                DefKind::Alias(_) => self.edge(w, (d, w.anywhere), under),
                // A constant here is no type (§18.1); in a const argument, `read`.
                _ => {}
            },
            Some(Entity::Builtin(Builtin::Generic(_))) => {
                return args.iter().for_each(|&x| self.ty(w, x, false, under));
            }
            // `Al.N`: no type, whose error the names stage finds reading `Al` (R-456).
            None => {
                self.last_alias(w, &reached, under);
            }
            _ => {}
        }
        for (k, &x) in args.iter().enumerate() {
            match (held.and_then(|(d, gs)| Some((d, &gs.get(k)?.kind))), &w.ast.ty(x).kind) {
                (Some((d, GenericKind::Type { .. })), _) => {
                    self.w.chains.push(((d, k as u32), under));
                    self.ty(w, x, value, self.w.chains.len() - 1);
                }
                (Some((_, GenericKind::Const(_))), TypeKind::Path { path, args }) if args.is_empty() => {
                    if value || w.anywhere {
                        self.read(w, path, under);
                    }
                }
                (Some((_, GenericKind::Const(_))), _) => self.ty(w, x, value, under),
                _ => self.ty(w, x, false, under),
            }
        }
    }

    /// The constants the constant expression `e` reads, and anywhere the
    /// aliases its paths reach: of its chains by its grammar
    /// ([`Ast::const_form`]), as the names stage reads them; none under a
    /// form outside it, whose E0417 comes first (S-989, S-1016).
    fn expr(&mut self, w: &From, e: ExprId, value: bool, under: Under) {
        if !value && !w.anywhere {
            return;
        }
        match w.ast.const_form(e) {
            ConstForm::Chain(c) => {
                let p = self.chain(w, &c, value, under);
                self.read(w, &p, under);
            }
            ConstForm::Neg(x) => self.expr(w, x, value, under),
            ConstForm::Arith(_, lhs, rhs) => {
                self.expr(w, lhs, value, under);
                self.expr(w, rhs, value, under);
            }
            ConstForm::Lit(_) | ConstForm::Error | ConstForm::Outside => {}
        }
    }

    /// The path of the chain of names `c` without its type arguments
    /// (`Rg.CAP` of `Rg::[F32, K].CAP`, S-329), after what they read.
    fn chain(&mut self, w: &From, c: &NameChain, value: bool, under: Under) -> Path {
        for &(k, x) in &c.lists {
            let ExprKind::TypeArgs { args, .. } = &w.ast.expr(x).kind else { continue };
            self.listed(w, &c.path(w.ast, k + 1), &args.args, value, under);
        }
        c.path(w.ast, c.names.len())
    }

    /// The type arguments `args` of the type `path` in a constant expression
    /// (S-329): what its const arguments read, and anywhere what its types
    /// name; the type they make holds none of them as a value.
    fn listed(&mut self, w: &From, path: &Path, args: &[TypeId], value: bool, under: Under) {
        let a = self.a;
        let generics = match self.resolve(w, path) {
            Some(Entity::Def(d) | Entity::Member(d)) => a.def(d).generics(),
            _ => &[],
        };
        for (k, &x) in args.iter().enumerate() {
            match (generics.get(k).map(|g| &g.kind), &w.ast.ty(x).kind) {
                (Some(GenericKind::Const(_)), TypeKind::Path { path, args }) if args.is_empty() => {
                    self.read(w, path, under)
                }
                (Some(GenericKind::Const(_)), _) => self.ty(w, x, value, under),
                _ => self.ty(w, x, false, under),
            }
        }
    }

    /// The constant the path `p` of a constant expression reads (a const
    /// argument `B[K]` too), and anywhere the alias it reaches last from its
    /// head (`A`, `Al.N`, `m.Al.N.x`, [`Self::last_alias`]).
    fn read(&mut self, w: &From, p: &Path, under: Under) {
        if let [seg] = &p.segments[..]
            && w.generics.contains(&seg.name.as_str())
        {
            return;
        }
        let reached = self.reached(w, p);
        let mut read = reached.get(p.segments.len() - 1).copied();
        if let Some((k, al)) = self.last_alias(w, &reached, under) {
            // `Al.N`: of the type the alias stands for (R-299).
            let names = (&self.a.prelude, &self.a.defs[..], &self.a.builtin_key);
            let ty = self.a.decls.heads.get(&al).copied().flatten();
            let n = p.segments.get(k + 1).filter(|_| k + 2 == p.segments.len());
            read = ty.zip(n).and_then(|(t, n)| self.a.modules.member(t, n, w.m, names).ok());
        }
        if let Some(Entity::Def(c) | Entity::Member(c)) = read
            && matches!(self.a.def(c).kind, DefKind::Const(_))
        {
            self.edge(w, (c, true), under);
        }
    }

    /// The alias `reached` ([`Self::reached`]) ends at and its index: the
    /// last a path reaches from its head, whose type the names stage reads
    /// there for the names after it (`Analysis::typed_members`); anywhere an
    /// edge to it, written before or after (R-440, R-456).
    fn last_alias(&mut self, w: &From, reached: &[Entity], under: Under) -> Option<(usize, DefId)> {
        let (k, &Entity::Def(al)) = reached.iter().enumerate().next_back()? else { return None };
        if !matches!(self.a.def(al).kind, DefKind::Alias(_)) {
            return None;
        }
        if w.anywhere {
            self.edge(w, (al, true), under);
        }
        Some((k, al))
    }

    /// What `p` names from its head, one for each name up to the last that
    /// is found ([`crate::resolve::Modules::members`]); `Self` and `Self.N`
    /// through the type of the `impl` (§2.2), whose members are named before
    /// ([`Sema::name_members`]).
    fn reached(&self, w: &From, p: &Path) -> Vec<Entity> {
        let a = self.a;
        let [head, rest @ ..] = &p.segments[..] else { return Vec::new() };
        let Some(this) = w.this.filter(|_| crate::names::is_self_type(&head.name)) else {
            let Some(first) = a.modules.lookup(w.m, &head.name, &a.prelude) else { return Vec::new() };
            let names = (&a.prelude, &a.defs[..], &a.builtin_key);
            return std::iter::once(first).chain(a.modules.members(first, rest, w.m, names).0).collect();
        };
        let table = match this {
            Entity::Def(d) => a.modules.assoc.get(&d),
            e => builtin_ty(a, e).and_then(|t| a.modules.assoc_builtin.get(&t)),
        };
        let member = rest.first().and_then(|n| table?.get(&n.name)).map(|&d| Entity::Member(d));
        std::iter::once(this).chain(member).collect()
    }

    /// What `p` names ([`Self::reached`]).
    fn resolve(&self, w: &From, p: &Path) -> Option<Entity> {
        self.reached(w, p).get(p.segments.len() - 1).copied()
    }
}

/// The least solution of the clauses, by counting: whether each chain holds
/// (its argument and the chain it is under do; chain 0 does).
fn solve(g: &Walked) -> Vec<bool> {
    let n = g.chains.len();
    let (mut left, mut holds) = (vec![2u8; n], vec![false; n]);
    let (mut below, mut gives) = (vec![Vec::new(); n], vec![Vec::new(); n]);
    let mut watch: HashMap<(DefId, u32), Vec<usize>> = HashMap::default();
    for (c, &(arg, up)) in g.chains.iter().enumerate().skip(1) {
        below[up].push(c);
        watch.entry(arg).or_default().push(c);
    }
    g.clauses.iter().for_each(|&(param, under)| gives[under].push(param));
    let (mut queue, mut params) = (vec![0], HashSet::default());
    while let Some(c) = queue.pop() {
        holds[c] = true;
        let freed = gives[c].iter().filter(|&&p| params.insert(p)).flat_map(|p| watch.get(p).into_iter().flatten());
        for &j in freed.chain(&below[c]) {
            left[j] -= 1;
            if left[j] == 0 {
                queue.push(j);
            }
        }
    }
    holds
}

impl<'p> Sema<'p> {
    /// The graph of the declarations (the module's doc): its cycles reported,
    /// and the aliases and the constants of the modules lowered in its order.
    /// The graph has std's declarations in a continued analysis too: a
    /// type through one of std's generic types holds it as a value or not by
    /// their clauses. It walks its defs on the graph of the base's, std's
    /// first as in a fresh one: no edge of std's reads a def after them, as
    /// a package that writes in std's tables falls back.
    pub(super) fn order_declarations(&mut self) -> Result<(), crate::base::Fallback> {
        self.alias_heads();
        self.mark_unknown_impls();
        self.name_members()?;
        let w = std::mem::take(&mut self.a.decls.graph);
        let mut g = Graph { a: &*self.a, w };
        for d in self.a.new_defs() {
            self.walk_def(&mut g, d);
        }
        let w = g.w;
        let holds = solve(&w);
        let mut adj = vec![Vec::new(); w.of.len()];
        for (u, v, _) in w.edges.iter().filter(|e| holds[e.2]) {
            adj[*u].push(*v);
        }
        let (comp, cycled) = crate::names::cyclic(&adj);
        let of = &w.of;
        let cyclic: Vec<usize> = (0..of.len()).filter(|&p| cycled[p]).collect();
        let mut mods: HashMap<usize, Vec<ModId>> = HashMap::default();
        cyclic.iter().for_each(|&p| mods.entry(comp[p]).or_default().push(self.a.def(of[p].0).module));
        // A cycle in modules that are one cycle of the imports: its E0310 is
        // the one (§18.1, S-734).
        let silent: HashSet<usize> =
            mods.iter().filter(|(_, ms)| self.a.modules.across_one_cycle(ms)).map(|e| *e.0).collect();
        // The other cycles that share a declaration are one (a union of components).
        let mut root: Vec<usize> = (0..of.len()).collect();
        let find = |root: &mut Vec<usize>, mut c: usize| {
            while root[c] != c {
                (root[c], c) = (root[root[c]], root[c]);
            }
            c
        };
        let mut first: HashMap<DefId, usize> = HashMap::default();
        for &p in &cyclic {
            let d = of[p].0;
            self.a.decls.cyclic.insert(d);
            if matches!(self.a.def(d).kind, DefKind::Alias(_)) {
                self.a.decls.lowered.insert(d, true);
            }
            if silent.contains(&comp[p]) {
                continue;
            }
            let c = find(&mut root, comp[p]);
            let other = *first.entry(d).or_insert(c);
            let other = find(&mut root, other);
            root[c] = other;
        }
        let mut groups: Vec<Vec<DefId>> = vec![Vec::new(); of.len()];
        for (&d, &c) in &first {
            groups[find(&mut root, c)].push(d);
        }
        let mut order: Vec<usize> = (0..of.len()).filter(|&p| of[p].1).collect();
        order.sort_by_key(|&p| comp[p]);
        let order: Vec<DefId> = order.into_iter().map(|p| of[p].0).collect();
        for decls in groups.into_iter().filter(|ds| !ds.is_empty()) {
            if !decls.iter().any(|&d| self.a.is_new(d)) {
                continue;
            }
            let what = (onsa_diag::Stage::Names, Code::E0311, "cyclic type, §4.4");
            let (first, d) = crate::names::cycle_diagnostic((self.a, &self.flat), what, decls, None);
            self.report(first, d);
        }
        for d in order {
            if self.a.decls.cyclic.contains(&d) || !self.a.is_new(d) {
                continue;
            }
            let _scope = onsa_diag::internal::item_scope(self.a.def(d).span);
            self.a.decls.ordering = Some(d);
            match self.a.def(d).kind {
                DefKind::Alias(_) => _ = self.alias_ty(d),
                DefKind::Const(_) => self.const_ty(d),
                _ => {}
            }
        }
        self.a.decls.ordering = None;
        self.a.decls.graph = w;
        Ok(())
    }

    /// The edges from the declaration `d`.
    fn walk_def(&self, g: &mut Graph<'_>, d: DefId) {
        let def = self.a.def(d);
        let Some(module) = self.module(def.module) else { return };
        let ast = &module.parsed.ast;
        let kind = def.item.map(|i| item_kind(&ast.item(i).kind));
        let walk = |g: &mut Graph<'_>,
                    at: (bool, &'p [GenericParam], Option<Entity>),
                    ts: &mut dyn Iterator<Item = TypeId>| {
            let (anywhere, gs, this) = at;
            let generics = gs.iter().map(|g| crate::names::param_name(g).name.as_str()).collect();
            let at = (d, anywhere || matches!(def.kind, DefKind::Const(_)));
            let held = g.w.clauses.len();
            let w = From { m: def.module, ast, from: g.point(at), anywhere, generics, this };
            ts.for_each(|t| g.ty(&w, t, true, 0));
            // What a heading whose parameters are an E0304 holds of its
            // arguments is not known (§18.1): none.
            if !crate::names::param_clashes(self.a, def.module, gs, &[]).is_empty() {
                g.w.clauses.truncate(held);
            }
        };
        match (&def.kind, kind) {
            (DefKind::Alias(_) | DefKind::Const(_), _) if self.a.heading_failed(d) => _ = g.point((d, true)),
            _ if self.a.heading_failed(d) => {}
            (DefKind::Struct(_), Some(ItemKind::Struct(s))) => {
                walk(g, (false, &s.generics, None), &mut s.fields.iter().map(|f| f.ty));
            }
            (DefKind::Enum(_), Some(ItemKind::Enum(e))) => {
                walk(g, (false, &e.generics, None), &mut e.variants.iter().flat_map(|v| v.fields.iter().copied()));
            }
            (DefKind::Alias(_), Some(ItemKind::TypeAlias { ty, .. })) => {
                walk(g, (false, &[], None), &mut std::iter::once(*ty));
                walk(g, (true, &[], None), &mut std::iter::once(*ty));
            }
            (DefKind::Const(_), Some(ItemKind::Const(c))) => {
                let owner = def.owner.map(|o| (o, self.a.def(o).item.map(|i| item_kind(&ast.item(i).kind))));
                let (gs, this, heading) = match owner {
                    Some((o, Some(ItemKind::Impl(i)))) => (&i.generics[..], self.impl_type(o), Some(i)),
                    _ => (&[][..], None, None),
                };
                walk(g, (true, gs, this), &mut std::iter::once(c.ty));
                // And what that type holds as a value (§4.4, S-744): `const K: S`.
                walk(g, (false, gs, this), &mut std::iter::once(c.ty));
                // The heading of its `impl`, lowered with it (`member_cx`).
                let consts = heading.into_iter().flat_map(|i| &i.generics).filter_map(|p| match p {
                    GenericParam::Const { ty, .. } => Some(*ty),
                    _ => None,
                });
                walk(g, (true, gs, this), &mut heading.map(|i| i.self_ty).into_iter().chain(consts));
            }
            (DefKind::Struct(sd), None) => {
                let clock = match sd.flow_ty {
                    Some(FlowTy::Event) => Some(ClockRef::Event),
                    other => other.and_then(FlowTy::input_clock).map(ClockRef::Name),
                };
                let (Some(clock), Some(flow)) = (clock, def.owner) else { return };
                let Some(ItemKind::Flow(f)) = self.a.def(flow).item.map(|i| item_kind(&ast.item(i).kind)) else {
                    return;
                };
                let rated = |p: &&Param| p.clock.as_ref().and_then(|c| crate::clock::resolve_at(c).ok()) == Some(clock);
                walk(g, (false, &[], None), &mut f.params.iter().filter(rated).filter_map(|p| p.ty));
            }
            (DefKind::Alias(_) | DefKind::Const(_), _) => _ = g.point((d, true)),
            _ => {}
        }
    }

    /// The type of the `impl` `id` names by its declaration, as written: of
    /// one whose members are read, or of any (`all`).
    fn impl_target(&self, id: DefId, all: bool) -> Option<Entity> {
        let def = self.a.def(id);
        let (ast, i) = self.impl_decl(id)?;
        let TypeKind::Path { path, .. } = &ast.ty(i.self_ty).kind else { return None };
        (all || reads_members(i)).then(|| self.a.resolve_path(def.module, path).ok()).flatten()
    }

    /// The types whose members and traits are not read for an `impl Tr for
    /// Ty` whose `Tr` names no trait by the names stage ([`names_trait`]):
    /// `Ty`, through an alias its head, when it is a struct or an enum of
    /// the module of the `impl` (§18.1, S-1019). From the names alone, before
    /// a type is lowered, so that one the order of the declarations lowers
    /// has it too.
    fn mark_unknown_impls(&mut self) {
        for d in self.a.new_defs() {
            let Some((_, i)) = self.impl_decl(d) else { continue };
            let m = self.a.def(d).module;
            let Some(tr) = &i.trait_ else { continue };
            // A kind constraint is no trait (`Sema::copy_impl`).
            if kind_constraint(tr).is_some() || names_trait(self.a, d, &i.generics, tr) {
                continue;
            }
            let ty = self.impl_target(d, true).and_then(|e| self.head(e)).and_then(|e| self.type_key(e));
            if let Some((Some(t), _)) = ty
                && self.a.def(t).module == m
            {
                self.a.modules.unknown_impls.insert(t);
            }
        }
    }

    /// The AST of the `impl` `id`: none of what a derive makes.
    pub(super) fn impl_decl(&self, id: DefId) -> Option<(&'p Ast, &'p ImplDecl)> {
        let def = self.a.def(id);
        let ast = &self.module(def.module)?.parsed.ast;
        match item_kind(&ast.item(def.item?).kind) {
            ItemKind::Impl(i) => Some((ast, i)),
            _ => None,
        }
    }

    /// What the head of the right side of each alias names ([`Decls::heads`]),
    /// from the AST and the names alone (S-748): through an alias there, to
    /// what is no alias, also when the alias is the error type (`type A =
    /// S[I32]`, S-752); none for a type with no name (a tuple, an array), a
    /// cycle of aliases and a heading that failed. Each alias once, with no
    /// recursion (a chain of 20 000, R-298).
    fn alias_heads(&mut self) {
        for d in self.a.new_defs() {
            let (mut cur, mut chain) = (d, Vec::new());
            let head = loop {
                if let Some(&h) = self.a.decls.heads.get(&cur) {
                    break h;
                }
                if !matches!(self.a.def(cur).kind, DefKind::Alias(_)) {
                    break Some(Entity::Def(cur));
                }
                self.a.decls.heads.insert(cur, None);
                chain.push(cur);
                match self.alias_rhs(cur) {
                    Some(Entity::Def(d)) => cur = d,
                    e => break e,
                }
            };
            chain.into_iter().for_each(|d| _ = self.a.decls.heads.insert(d, head));
        }
    }

    /// What the head of the right side of the alias `d` names: none for a
    /// type with no name, and when its heading failed.
    fn alias_rhs(&self, d: DefId) -> Option<Entity> {
        let def = self.a.def(d);
        let ast = &self.module(def.module)?.parsed.ast;
        let Some(ItemKind::TypeAlias { ty, .. }) = def.item.map(|i| item_kind(&ast.item(i).kind)) else { return None };
        let TypeKind::Path { path, .. } = &ast.ty(*ty).kind else { return None };
        (!self.a.heading_failed(d)).then(|| self.a.resolve_path(def.module, path).ok()).flatten()
    }

    /// The names of the members of every `impl` read (the one place,
    /// D-15), each in the table of its type ([`Sema::member_key`]), before
    /// any signature is lowered: a type and a constant read them in the
    /// order of the declarations (`Self.N`, `S.N`; §4.4). Those of an `impl`
    /// whose heading is an E0307 too (§18.1, S-748). In the order of the
    /// source (§6.2, R-307), std's first: a member of the name of one before,
    /// or of a variant of its enum, is an E0304 (S-134, S-737), and the first
    /// of the name is no name where it is used (§18.1). The E0304 of a name of
    /// std is so of the user's member, in the unit of its E0307 (§6.3). A
    /// continued analysis falls back at a table of std's: of a builtin type,
    /// or of a type of std.
    fn name_members(&mut self) -> Result<(), crate::base::Fallback> {
        let (mut subs, mut trait_impls) = (Vec::new(), Vec::new());
        for d in self.a.new_defs() {
            let DefKind::Impl(imp) = &self.a.def(d).kind else { continue };
            // What a derive makes goes first: an overlap is the fault of the
            // member written, wherever it is (§6.2, S-851).
            if let Some(ty) = self.a.def(d).derived_impl_of() {
                let members = imp.fns.iter().map(|&f| (self.a.def(f).name.clone(), f)).collect::<Vec<_>>();
                self.a.modules.assoc.entry(ty).or_default().extend(members);
                continue;
            }
            let Some(key) = self.member_key(d) else { continue };
            if self.a.std_tables().is_some_and(|std| key.1.is_some() || key.0.is_some_and(|t| std.contains(t))) {
                return Err(crate::base::Fallback);
            }
            subs.extend(imp.fns.iter().chain(&imp.consts).map(|&sub| (key, sub)));
            trait_impls.extend(imp.of.zip(key.0).map(|(b, ty)| (d, b, ty)));
        }
        subs.sort_by_cached_key(|&(_, d)| {
            let m = self.a.def(d).module;
            (!self.a.modules.is_std(m), self.file_key(m), self.a.def(d).name_span.start)
        });
        let mut variants: HashMap<DefId, HashMap<String, Span>> = HashMap::default();
        for ((def, builtin), sub) in subs {
            let (name, at) = (self.a.def(sub).name.clone(), self.a.def(sub).name_span);
            let variant = def.and_then(|d| {
                variants.entry(d).or_insert_with(|| self.variants(d).into_iter().collect()).get(&name).copied()
            });
            let Some(table) = self.assoc_table(def, builtin) else { continue };
            let first = *table.entry(name.clone()).or_insert(sub);
            let note = match variant {
                Some(v) => (v, format!("the variant `{name}`")),
                None if first != sub => (self.a.def(first).name_span, self.first_defined(first)),
                None => continue,
            };
            self.a.modules.clashed_assoc.insert(first);
            let msg = format!("`{name}` is defined twice for this type");
            self.report(sub, Diagnostic::new(Stage::Names, Code::E0304, at, msg).with_note(note.0, note.1));
        }
        self.name_trait_impls(trait_impls);
        Ok(())
    }

    /// The note of the member `first` an E0304 of another is the overlap of.
    pub(super) fn first_defined(&self, first: DefId) -> String {
        match self.a.def(first).as_fn().and_then(|f| f.derived) {
            Some(made) => format!("the derive of `{}` makes `{}`", made.item().bound.name(), made.item().name),
            None => "first defined here".to_string(),
        }
    }

    /// The names of the variants of `d` when it is an enum, as written (the
    /// variants are lowered later).
    pub(crate) fn variants(&self, d: DefId) -> Vec<(String, Span)> {
        let def = self.a.def(d);
        let Some(ast) = self.module(def.module).map(|m| &m.parsed.ast) else { return Vec::new() };
        let Some(ItemKind::Enum(e)) = def.item.map(|i| item_kind(&ast.item(i).kind)) else { return Vec::new() };
        e.variants.iter().map(|v| (v.name.name.clone(), v.name.span)).collect()
    }

    /// The names of the fields of `d` when it is a struct, as written.
    pub(crate) fn field_names(&self, d: DefId) -> Vec<String> {
        let def = self.a.def(d);
        let Some(ast) = self.module(def.module).map(|m| &m.parsed.ast) else { return Vec::new() };
        let Some(ItemKind::Struct(s)) = def.item.map(|i| item_kind(&ast.item(i).kind)) else { return Vec::new() };
        s.fields.iter().map(|f| f.name.name.clone()).collect()
    }

    /// The table of the members of the inherent `impl` `id` (D-15): of the
    /// struct or enum it names, of the builtin type by its key. None for
    /// another type.
    pub(super) fn member_key(&self, id: DefId) -> Option<(Option<DefId>, Option<TyId>)> {
        if self.std_array_impl(id) {
            return Some((None, self.a.array_key));
        }
        self.type_key(self.impl_type(id)?)
    }

    /// The table of the members of the type `e` ([`Self::member_key`]).
    pub(super) fn type_key(&self, e: Entity) -> Option<(Option<DefId>, Option<TyId>)> {
        match e {
            Entity::Def(d) | Entity::Member(d)
                if matches!(self.a.def(d).kind, DefKind::Struct(_) | DefKind::Enum(_)) =>
            {
                Some((Some(d), None))
            }
            e => builtin_ty(self.a, e).map(|t| (None, Some(t))),
        }
    }

    /// Whether the inherent `impl` `id` is std's of the arrays (`impl[T,
    /// const N: U32] [T; N]`), which std alone writes (§15.2, S-861).
    pub(super) fn std_array_impl(&self, id: DefId) -> bool {
        let Some((ast, i)) = self.impl_decl(id) else { return false };
        i.trait_.is_none()
            && matches!(ast.ty(i.self_ty).kind, TypeKind::Array { .. })
            && self.a.modules.is_std(self.a.def(id).module)
    }

    /// The type the inherent `impl` `id` is of: what it names, and of an
    /// alias (E0307), what the alias stands for ([`Decls::heads`]).
    fn impl_type(&self, id: DefId) -> Option<Entity> {
        self.head(self.impl_target(id, false)?)
    }

    /// What `e` names: of an alias, what it stands for ([`Decls::heads`]).
    fn head(&self, e: Entity) -> Option<Entity> {
        match e {
            Entity::Def(al) if matches!(self.a.def(al).kind, DefKind::Alias(_)) => {
                self.a.decls.heads.get(&al).copied().flatten()
            }
            e => Some(e),
        }
    }

    /// The visibility of the type of a table of members (`member_key`): a
    /// builtin type's is `pub`.
    pub(super) fn type_vis(&self, (def, builtin): (Option<DefId>, Option<TyId>)) -> Option<Vis> {
        def.map(|d| self.a.def(d).vis).or(builtin.map(|_| Vis::Pub))
    }

    /// The type of the constant `id`, lowered in the order of the
    /// declarations: of a module, or a member of an inherent `impl` in the
    /// context of its members.
    fn const_ty(&mut self, id: DefId) {
        let def = self.a.def(id);
        let cx = match def.owner {
            None => self.cx_for(id, Vec::new(), None),
            Some(o) => self.member_cx(o, id),
        };
        let Some(cx) = cx else { return };
        let Some(item) = self.a.def(id).item.map(|i| cx.ast.item(i)) else { return };
        let ItemKind::Const(c) = item_kind(&item.kind) else { return };
        let hot = item.attrs.first().is_some_and(|attr| {
            if let Some(d) = crate::flow::MemSite::Const.error(attr, cx.text) {
                self.report(id, d);
                return false;
            }
            true
        });
        let ty = self.lower_type(&cx, c.ty);
        let param = c.value.and_then(|v| self.param_value(&cx, v));
        if let DefKind::Const(cd) = &mut self.a.defs[id.0 as usize].kind {
            cd.hot = hot;
            (cd.ty, cd.ty_span, cd.param) = (ty, Some(cx.ast.ty(c.ty).span), param);
        }
        // The heading of its `impl`, which a constant expression may read
        // before the `impl` is lowered (`constarg::impl_args`): as it lowers it.
        let owner = self.a.def(id).owner.map(|o| &mut self.a.defs[o.0 as usize].kind);
        if let (Some(DefKind::Impl(imp)), Some(self_ty)) = (owner, cx.self_ty) {
            (imp.generics, imp.self_ty) = (cx.generics.clone(), self_ty);
        }
    }

    /// The const parameter in scope whose name alone (in parentheses too)
    /// the initializer `v` is, as the walk of the names reads it (D-15): a
    /// constant expression reads its argument ([`ConstDef::param`]). An
    /// error of the name is not reported here: the walk of the body does.
    fn param_value(&self, cx: &Cx<'p>, v: ExprId) -> Option<u32> {
        let ExprKind::Path(p) = &cx.ast.expr(v).kind else { return None };
        let param = |g: &GenericDef| matches!(g.kind, GenericKind::Const(_)) && g.name == p.segments[0].name;
        if p.segments.len() != 1 || !cx.generics.iter().any(param) {
            return None;
        }
        let names = crate::names::body::const_names(self.a, cx.def, (cx.ast, cx.text), cx.consts(), v);
        match names.names.paths.get(&v) {
            Some(&crate::names::body::PathRes::ConstParam(i)) if names.failure.is_none() => Some(i),
            _ => None,
        }
    }

    /// The context of the constant `id`, a member of the `impl` `o`: none
    /// of an `impl` not read (`Sema::lower_def`). How far it reaches is
    /// reported (E0020) with the `impl`.
    fn member_cx(&mut self, o: DefId, id: DefId) -> Option<Cx<'p>> {
        let cx = self.cx_for(o, Vec::new(), None)?;
        let (_, i) = self.impl_decl(o)?;
        if !reads_members(i) {
            return None;
        }
        let cx = self.impl_cx(cx, i);
        let key = self.member_key(o).unwrap_or((None, None));
        let reach = self.type_vis(key).map(|t| crate::resolve::narrower(self.a.def(id).vis, t));
        Some(Cx { def: id, reach, ..cx })
    }
}

/// The kind of an item, out of `target` (§14).
pub(crate) fn item_kind(kind: &ItemKind) -> &ItemKind {
    match kind {
        ItemKind::Target(inner) => inner,
        k => k,
    }
}
