//! Flow declarations for the IDE (S-1530). The syntax supplies every statement,
//! including those the analysis did not reach.
use std::collections::{HashMap, HashSet};

use onsa_diag::{SourceMap, Span};
use onsa_sema::def::{Fields, FlowInput};
use onsa_sema::{Clock, DefId, FlowId, Ty, TyId};
use onsa_syntax::ast::{Ast, Block, ExprKind, PatId, PatKind, StmtKind};
use serde::Serialize;

use crate::interface::{StateTypes, written};
use crate::{Analyzed, Loaded, graph};

mod walk;
pub use walk::{Argument, ModifierCall, Read, ValueBox};

type Range = [u32; 4];

#[derive(Serialize)]
pub struct Flow {
    pub path: String,
    file: String,
    name: String,
    export: bool,
    span: Range,
    name_span: Range,
    #[serde(skip_serializing_if = "Option::is_none")]
    body_span: Option<Range>,
    pub read: bool,
    pub inputs: Vec<Input>,
    out: Port,
    pub lets: Vec<Binding>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub output: Option<Vec<ValueBox>>,
}

#[derive(Serialize)]
pub struct Input {
    pub name: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    span: Option<Range>,
    #[serde(flatten)]
    port: Port,
}

#[derive(Serialize)]
struct Port {
    #[serde(skip_serializing_if = "Option::is_none")]
    ty: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    clock: Option<String>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    fields: Vec<(String, String)>,
}

#[derive(Serialize)]
pub struct Binding {
    pub value: Vec<ValueBox>,
    pub names: Vec<String>,
    span: Range,
    name_span: Range,
    #[serde(skip_serializing_if = "Option::is_none")]
    ty: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    clock: Option<String>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    fields: Vec<(String, String)>,
}

/// In interface order, but including private declarations.
pub fn declarations(loaded: &Loaded, analyzed: &Analyzed) -> Vec<Flow> {
    let a = &analyzed.analysis;
    let mut ids: Vec<_> =
        graph::own_flows(a).filter(|&id| loaded.focus.is_none_or(|file| a.def(id).span.file == file)).collect();
    ids.sort_by_key(|&id| {
        let d = a.def(id);
        (&a.modules.get(d.module).path, d.span.start)
    });
    ids.into_iter().map(|id| declaration(&loaded.sources, analyzed, id)).collect()
}

fn declaration(sources: &SourceMap, analyzed: &Analyzed, id: DefId) -> Flow {
    let a = &analyzed.analysis;
    let d = a.def(id);
    let f = d.as_flow().expect("flow declaration");
    let module = a.ast(&analyzed.pkg, d.module).expect("user module");
    let mut b = Builder {
        flow: id,
        locals: f.inputs.iter().map(|i| i.name.clone()).collect(),
        sources,
        ast: &module.parsed.ast,
        types: StateTypes { a, module: d.module },
    };
    let body = b.ast.expr(f.body);
    let block = match &body.kind {
        ExprKind::Block(block) => Some(block),
        _ => None,
    };
    Flow {
        path: a.qualified_name(id),
        file: sources.file(d.span.file).name().into(),
        name: d.name.clone(),
        export: d.export.is_some(),
        span: b.range(d.span),
        name_span: b.range(d.name_span),
        body_span: block.map(|_| b.range(body.span)),
        read: block.is_some(),
        inputs: f.inputs.iter().map(|i| b.input(i, Some(b.range(i.name_span)))).collect(),
        out: b.port(f.out, f.out_clock, d.name_span),
        lets: block.map_or_else(Vec::new, |block| b.bindings(block)),
        output: block.and_then(|block| block.tail).map(|e| b.value(e)),
    }
}

struct Builder<'a> {
    flow: DefId,
    locals: HashSet<String>,
    sources: &'a SourceMap,
    ast: &'a Ast,
    types: StateTypes<'a>,
}

fn clock(c: Clock, at: Span) -> Option<String> {
    (written(c) && c != Clock::Const).then(|| c.written(at))
}

impl StateTypes<'_> {
    fn known_ty(&self, t: TyId) -> Option<TyId> {
        let types = &self.a.types;
        (!types.over_limit(t) && self.resolved(t)).then_some(t)
    }
}

impl Builder<'_> {
    fn range(&self, span: Span) -> Range {
        onsa_diag::json_span(self.sources, span).range()
    }

    fn input(&self, i: &FlowInput, span: Option<Range>) -> Input {
        Input { name: i.name.clone(), span, port: self.port(i.ty, i.caller_clock(), i.name_span) }
    }

    fn port(&self, t: TyId, c: Clock, at: Span) -> Port {
        let t = self.types.a.bad_clock_types.get(&at).copied().unwrap_or(t);
        Port { ty: self.types.known_ty(t).map(|t| self.types.ty(t)), clock: clock(c, at), fields: self.fields(t) }
    }

    fn fields(&self, t: TyId) -> Vec<(String, String)> {
        let a = self.types.a;
        let mut fields = Vec::new();
        if let Ty::Named(id, _) = a.types.get(t)
            && let Some(s) = a.def(*id).as_struct()
            && s.generics.is_empty()
            && let Fields::Named(named) = &s.fields
        {
            let owner = a.def(*id).module;
            for field in named {
                if a.modules.visible(field.vis, owner, self.types.module)
                    && let Some(ty) = self.types.known_ty(field.ty)
                {
                    fields.push((field.name.clone(), self.types.ty(ty)));
                }
            }
        }
        fields
    }

    fn bindings(&mut self, block: &Block) -> Vec<Binding> {
        let flow = self.flow;
        let plan = self.types.a.plan(FlowId::decl(flow));
        let checked: HashMap<_, _> = plan.iter().flat_map(|p| p.all_lets()).map(|l| (l.init, l)).collect();
        // Feedback can name a later binding. Collect every outer name first.
        let mut pending = Vec::new();
        for &id in &block.stmts {
            let stmt = self.ast.stmt(id);
            let StmtKind::Let { pat, init, ty: annotation, .. } = stmt.kind else { continue };
            let mut names = Vec::new();
            self.names(pat, &mut names);
            pending.push((stmt.span, pat, init, annotation, names));
        }
        let mut bindings = Vec::with_capacity(pending.len());
        for (span, pat, init, annotation, names) in pending {
            // Type checking can stop before clocks. A component of a pattern
            // cannot supply the type of the whole initializer.
            let known = checked.get(&init);
            let ty = known
                .and_then(|l| self.types.known_ty(l.ty))
                .or_else(|| self.types.known_ty(*plan?.body.expr_types.get(&init)?))
                .or_else(|| self.types.known_ty(self.types.a.body_annotation(flow, annotation?)?))
                .or_else(|| {
                    let PatKind::Bind(_) = self.ast.pat(pat).kind else { return None };
                    let body = &plan?.body;
                    let local = body.pat_locals.get(&pat)?;
                    self.types.known_ty(body.locals[local.0 as usize].ty)
                });
            bindings.push(Binding {
                value: self.value(init),
                names,
                span: self.range(span),
                name_span: self.range(self.ast.pat(pat).span),
                ty: ty.map(|t| self.types.ty(t)),
                clock: known.and_then(|l| clock(l.clock, span)),
                fields: ty.map_or_else(Vec::new, |t| self.fields(t)),
            });
        }
        bindings
    }

    fn names(&mut self, pat: PatId, names: &mut Vec<String>) {
        let mut todo = vec![pat];
        while let Some(pat) = todo.pop() {
            match &self.ast.pat(pat).kind {
                PatKind::Bind(i) => {
                    names.push(i.name.clone());
                    if !self.types.a.clashing_binding(self.flow, pat) {
                        self.locals.insert(i.name.clone());
                    }
                }
                PatKind::Tuple(elems) | PatKind::TupleStruct { elems, .. } | PatKind::Or(elems) => {
                    todo.extend(elems.iter().rev().copied());
                }
                PatKind::Struct { fields, .. } => {
                    todo.extend(fields.iter().rev().map(|&(_, p)| p));
                }
                PatKind::Wild | PatKind::Path(_) | PatKind::Lit(_) | PatKind::Neg(_) => {}
            }
        }
    }
}
