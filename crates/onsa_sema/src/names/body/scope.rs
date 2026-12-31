//! The scopes of a body: the tree of the scopes, the declaration of a
//! binding, the lookup of a local name and the captures of the anonymous
//! functions (§5.1, §5.3).

use onsa_diag::hash::{HashMap, HashSet};
use onsa_diag::{Code, Diagnostic, Edit, Fix, Span, Stage};
use onsa_syntax::ast::{Ast, ExprId, Ident, PatId, PatKind};

use super::{Binding, BindingId, BindingKind, BodyNames, Fail, Origin, ScopeId, ScopeInfo, Stop, W, Walker};
use crate::names::clash::hides;

/// A name a declaration hid, and the binding it named before (none if none).
type Hidden = (String, Option<BindingId>);

/// The state of the scopes while a body is walked.
#[derive(Default)]
pub(super) struct Scopes {
    /// The bindings visible here, by name.
    visible: HashMap<String, BindingId>,
    /// The open scopes, innermost last, each with what its declarations hid
    /// (a name declared again while visible, the E0304 of a `let` of a flow
    /// body declared ahead of it), to give back when it closes.
    open: Vec<(ScopeId, Vec<Hidden>)>,
    /// The open anonymous functions (and `par`s outside a flow body, §7),
    /// innermost last, with the number of the bindings declared before each
    /// (those are outside it) and the bindings it captures so far.
    closures: Vec<(ExprId, u32, HashSet<BindingId>)>,
}

impl Scopes {
    /// The binding `name` names here, not read ([`Walker::lookup`] reads it).
    pub(super) fn visible(&self, name: &str) -> Option<BindingId> {
        self.visible.get(name).copied()
    }
}

impl Walker<'_> {
    pub(super) fn open_scope(&mut self) {
        let parent = self.scopes.open.last().map(|(s, _)| *s);
        let id = ScopeId(self.out.scopes.len() as u32);
        self.out.scopes.push(ScopeInfo { parent, bindings: Vec::new() });
        self.scopes.open.push((id, Vec::new()));
    }

    pub(super) fn close_scope(&mut self) {
        let (_, hidden) = self.scopes.open.pop().expect("an open scope");
        for (name, prev) in hidden.into_iter().rev() {
            match prev {
                Some(b) => self.scopes.visible.insert(name, b),
                None => self.scopes.visible.remove(&name),
            };
        }
    }

    /// Declare a binding in the innermost scope, `site` the pattern that
    /// binds it: E0304 when it hides a name it sees (§5.1, no shadowing: a
    /// local or a parameter of the heading visible here, a name of the
    /// module, a builtin name of a flow for an input, a `let` and the index
    /// of a `par` of a flow;
    /// [`hides`]), which stops the walk ([`Walker::fail_at_let`]).
    pub(super) fn declare(
        &mut self,
        name: &Ident,
        kind: BindingKind,
        origin: Origin,
        site: Option<PatId>,
    ) -> Result<BindingId, Stop> {
        let id = BindingId(self.out.bindings.len() as u32);
        if let Some(mut d) = self.hidden(name, kind) {
            // A use above it reads the name it hides (`flow_order.rs`).
            let hidden = self.scopes.visible.get(&name.name).copied();
            if kind == BindingKind::FlowLet
                && let Some(b) = hidden.map(|h| &self.out.bindings[h.0 as usize])
                && let Origin::Let(s) = b.origin
                && b.scope != self.scopes.open.last().unwrap().0
                && !self.order.defined.contains(&s)
            {
                d = d.with_rule("a flow `let` is visible throughout its block, even above its declaration (§5.1)");
            }
            self.out.clashes.insert(id, hidden);
            self.fail_at_let(Fail::Report(d))?;
        }
        let (scope, hidden) = self.scopes.open.last_mut().expect("an open scope");
        self.out.bindings.push(Binding {
            name: name.name.clone(),
            span: name.span,
            kind,
            sites: site.into_iter().collect(),
            origin,
            scope: *scope,
            reads: 0,
        });
        self.out.scopes[scope.0 as usize].bindings.push(id);
        let prev = self.scopes.visible.insert(name.name.clone(), id);
        hidden.push((name.name.clone(), prev));
        Ok(id)
    }

    /// The E0304 of the binding `name` of `kind` declared here ([`hides`]).
    pub(super) fn hidden(&self, name: &Ident, kind: BindingKind) -> Option<Diagnostic> {
        let local = self.scopes.visible.get(&name.name).map(|b| self.out.bindings[b.0 as usize].span);
        let visible = local.or_else(|| self.generics.iter().find(|g| g.name == name.name).map(|g| g.span));
        let flow = match kind {
            BindingKind::FlowInput | BindingKind::FlowLet => true,
            BindingKind::ParVar | BindingKind::MatchBind => self.flow,
            _ => false,
        };
        hides(self.a, self.m, name, visible, flow)
    }

    /// Check the names `declare` declares before the walk reads what is
    /// after them in the text and before them in the walk (the value of a
    /// `let` or a `var`, the iterated value of a `for`, the range of a
    /// `par`): the first error of a unit is the first in the text (§18.1,
    /// R-289). They are declared in a scope of their own and taken back with
    /// their records; the walk declares them again after the value.
    pub(super) fn ahead(&mut self, declare: impl FnOnce(&mut Self) -> W) -> W {
        let (bindings, scopes) = (self.out.bindings.len(), self.out.scopes.len());
        self.open_scope();
        declare(self)?;
        self.close_scope();
        for b in self.out.bindings.drain(bindings..) {
            for p in b.sites {
                self.out.pats.remove(&p);
            }
        }
        self.out.scopes.truncate(scopes);
        Ok(())
    }

    /// Whether `name`, at the head of a path of a type, is a binding visible
    /// here or a parameter of the heading walked: a use of it (an E0320
    /// renames it, S-729), no read.
    pub(super) fn sees_local(&self, name: &Ident) -> bool {
        let heading = self.heading.get(&name.name).copied();
        let visible = self.scopes.visible.get(&name.name).map(|id| self.out.bindings[id.0 as usize].span);
        let Some(decl) = heading.or(visible) else { return false };
        self.a.note_use(decl, name.span);
        true
    }

    /// The bindings visible here, from the outermost scope (a typed hole).
    pub(super) fn visible(&self) -> Vec<BindingId> {
        let scopes = self.scopes.open.iter().map(|(s, _)| &self.out.scopes[s.0 as usize].bindings);
        scopes.flat_map(|bs| bs.iter().copied()).collect()
    }

    /// The local binding `name` names here, read (a use of it, which an E0320
    /// renames): the read counts for
    /// E0309 and, for a binding outside the open anonymous functions, is a
    /// capture of each of them. A binding an open function captures already
    /// is captured by those around it that it is outside of, so the marking
    /// stops at the first that has it.
    pub(super) fn lookup(&mut self, name: &Ident) -> Option<BindingId> {
        let id = *self.scopes.visible.get(&name.name)?;
        let b = &mut self.out.bindings[id.0 as usize];
        b.reads += 1;
        self.a.note_use(b.span, name.span);
        for (closure, base, seen) in self.scopes.closures.iter_mut().rev() {
            if id.0 >= *base || !seen.insert(id) {
                break;
            }
            self.out.captures.entry(*closure).or_default().push(id);
        }
        Some(id)
    }

    /// Take back the read of the binding `name` names here, which was the
    /// root of the target of an assignment (no read, §5.1).
    pub(super) fn unread(&mut self, name: &str) {
        if let Some(id) = self.scopes.visible.get(name) {
            let b = &mut self.out.bindings[id.0 as usize];
            b.reads = b.reads.saturating_sub(1);
        }
    }

    /// Enter the anonymous function `e` (before its parameters).
    pub(super) fn open_closure(&mut self, e: ExprId) {
        self.out.captures.entry(e).or_default();
        self.scopes.closures.push((e, self.out.bindings.len() as u32, HashSet::default()));
    }

    pub(super) fn close_closure(&mut self) {
        self.scopes.closures.pop();
    }
}

/// How E0309 counts a binding of a kind (§5.1): by its reads, by whether
/// it is reached (a `let` of a flow body, also read where nothing reached
/// reads it), or not at all (a parameter, an input, the index of a `par`).
enum Counted {
    Reads,
    Reached,
    No,
}

fn counted(k: BindingKind) -> Counted {
    match k {
        BindingKind::Let | BindingKind::Var | BindingKind::For { .. } | BindingKind::MatchBind => Counted::Reads,
        BindingKind::FlowLet => Counted::Reached,
        BindingKind::Param(_)
        | BindingKind::SelfParam(_)
        | BindingKind::ClosureParam(_)
        | BindingKind::FlowInput
        | BindingKind::ParVar => Counted::No,
    }
}

/// Each binding, with the `let`s that read it, for its E0309
/// ([`unused_binding`]), of the complete record `out` of a body that
/// is not used (§5.1, S-129): never read, or, of a `let` of a flow body, not
/// reached (`unreached` gives the `let`s that read it then, `None` when it is
/// reached). It is of the last stage (§18.1, S-726): the unit reports the
/// first, and none when it has another error. At the name where it is first
/// bound; the candidate renames every site to `_` (each branch of a choice),
/// and a `var` has none (`var _` is no form, S-714).
pub(crate) fn unused<'a>(
    out: &'a BodyNames,
    unreached: &'a dyn Fn(&Binding) -> Option<Vec<Span>>,
) -> impl Iterator<Item = (&'a Binding, Vec<Span>)> + 'a {
    out.bindings.iter().filter_map(move |b| {
        let readers = match counted(b.kind) {
            Counted::Reads if b.reads == 0 => Vec::new(),
            Counted::Reached => unreached(b)?,
            Counted::Reads | Counted::No => return None,
        };
        Some((b, readers))
    })
}

pub(crate) fn unused_binding(b: &Binding, ast: &Ast, readers: Vec<Span>) -> Diagnostic {
    let message = match b.reads {
        0 => format!("`{}` is bound and never read; a value that is not used is bound to `_` (§5.1)", b.name),
        _ => format!(
            "`{}` is read only where the output and no `let _` reach; a value that is not used is bound to `_` (§5.1)",
            b.name
        ),
    };
    let d = Diagnostic::new(Stage::Unused, Code::E0309, b.span, message).with_found(b.name.clone());
    if b.kind == BindingKind::Var {
        return d.with_rule("a `var` cannot be named `_`: write `let _ = e` for a value that is not used");
    }
    // S-1145: a binding that is read (by a `let` nothing reached reads) has
    // no candidate, which would leave the reads of the name with no binding
    // (E0302); a note shows the first `let` that reads it, and the number of
    // the others (one note, however many read it).
    if b.reads > 0 {
        let Some(&first) = readers.first() else { return d };
        let more = match readers.len() - 1 {
            0 => String::new(),
            n => format!(" (and {n} more)"),
        };
        let note = format!("`{}` is read by this `let`{more}, which the output and no `let _` reach", b.name);
        return d.with_note(first, note);
    }
    let names = b.sites.iter().filter_map(|&p| match &ast.pat(p).kind {
        PatKind::Bind(name) => Some(Edit::replace(name.span, "_")),
        _ => None,
    });
    d.with_fix(Fix::new("rename to `_`", names.collect()))
}
