//! S-1530. Walk ordinary expressions in source order, queuing boxes for
//! the next level. A queued call owns its arguments, even inside a delay.
use std::collections::VecDeque;

use onsa_sema::def::FlowDef;
use onsa_sema::flow_names::{Delay, FlowBuiltin, Modifier};
use onsa_sema::{Entity, named, receiver};
use onsa_syntax::ast::{Arg, CallKind, ExprId, ExprKind};
use serde::Serialize;

use super::{Builder, Input, Port, Range};

#[derive(Serialize, Default)]
#[serde(rename_all = "lowercase")]
enum Kind {
    #[default]
    Expr,
    Flow,
    Delay,
}

#[derive(Serialize, Default)]
pub struct ValueBox {
    span: Range,
    kind: Kind,
    #[serde(skip_serializing_if = "Option::is_none")]
    name: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    flow: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    out: Option<Port>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub args: Vec<Argument>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub modifiers: Vec<ModifierCall>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub reads: Vec<Read>,
}

#[derive(Serialize)]
pub struct ModifierCall {
    name: String,
    span: Range,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub args: Vec<Argument>,
}

#[derive(Serialize)]
pub struct Argument {
    span: Range,
    #[serde(skip_serializing_if = "Option::is_none")]
    port: Option<Input>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub reads: Vec<Read>,
}

#[derive(Serialize)]
pub struct Read {
    pub name: String,
    span: Range,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    fields: Vec<String>,
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    pub back: bool,
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    whole: bool,
}

impl Builder<'_> {
    pub(super) fn value(&self, root: ExprId) -> Vec<ValueBox> {
        let mut boxes = Vec::new();
        let mut calls = VecDeque::new();
        let reads = self.reads(root, false, &mut calls);
        if calls.front() != Some(&(root, false)) {
            boxes.push(ValueBox {
                kind: Kind::Expr,
                span: self.range(self.ast.expr(root).span),
                reads,
                ..Default::default()
            });
        }
        while let Some((call, back)) = calls.pop_front() {
            boxes.push(self.call(call, back, &mut calls));
        }
        boxes
    }

    fn modifier(&self, call: ExprId, name: &str) -> Option<Modifier> {
        self.types.a.modifier_of(self.flow, call).map(|m| m.0).or_else(|| Modifier::named(name))
    }

    fn call(&self, mut call: ExprId, back: bool, calls: &mut VecDeque<(ExprId, bool)>) -> ValueBox {
        let a = self.types.a;
        let span = self.range(self.ast.expr(call).span);
        let mut chain = Vec::new();
        let (callee, args) = loop {
            let ExprKind::Call { callee, args, .. } = &self.ast.expr(call).kind else { unreachable!() };
            if let ExprKind::Field { base, name } = &self.ast.expr(*callee).kind
                && matches!(self.ast.expr(*base).kind, ExprKind::Call { kind: CallKind::Flow, .. })
                && let Some(m) = self.modifier(call, &name.name)
            {
                chain.push((m, name.span, args));
                call = *base;
            } else {
                break (*callee, args);
            }
        };
        let c = self.ast.chain(callee).expect("boxed call has a named head");
        let path = c.path(self.ast, c.names.len());
        let name = path.dotted();
        let builtin = a.flow_builtin(self.flow, named(self.ast, callee));
        let delay = match builtin {
            Some(b) => matches!(b, FlowBuiltin::Delay(_)),
            None => Delay::named(&name).is_some(),
        };
        let target = a
            .instance_of(self.flow, call)
            .or_else(|| {
                if delay {
                    return None;
                }
                match a.resolve_path(self.types.module, &path) {
                    Ok(Entity::Def(id)) => Some(id),
                    _ => None,
                }
            })
            .and_then(|id| Some((id, a.def(id).as_flow()?)));
        // The head reads its own arguments. Modifier conditions are read
        // where the chain occurs, possibly in the saved value of a delay.
        let args = self.arguments(args, target.map(|(_, f)| f), |k| delay && k == Delay::SAVED, calls);
        let modifiers = chain
            .into_iter()
            .rev()
            .map(|(m, s, args)| ModifierCall {
                name: m.name().into(),
                span: self.range(s),
                args: self.arguments(args, None, |_| back, calls),
            })
            .collect();
        ValueBox {
            span,
            kind: if delay { Kind::Delay } else { Kind::Flow },
            name: Some(name),
            flow: target.map(|(id, _)| a.qualified_name(id)),
            out: target.map(|(id, f)| self.port(f.out, f.out_clock, a.def(id).name_span)),
            args,
            modifiers,
            reads: Vec::new(),
        }
    }

    fn arguments(
        &self,
        args: &[Arg],
        flow: Option<&FlowDef>,
        back: impl Fn(usize) -> bool,
        calls: &mut VecDeque<(ExprId, bool)>,
    ) -> Vec<Argument> {
        args.iter()
            .enumerate()
            .map(|(k, arg)| Argument {
                span: self.range(arg.span),
                port: flow.and_then(|f| f.inputs.get(k)).map(|i| self.input(i, None)),
                reads: self.reads(arg.expr, back(k), calls),
            })
            .collect()
    }

    // A modifier on a value stays in the surrounding expression, including
    // the receiver and all arguments. A module-qualified call is still a box.
    fn boxed(&self, mut e: ExprId) -> bool {
        while let ExprKind::Call { kind: CallKind::Flow, callee, .. } = self.ast.expr(e).kind {
            if let Some(c) = self.ast.chain(callee) {
                return c.names.len() == 1 || !self.locals.contains(&c.names[0].1.name);
            }
            let ExprKind::Field { base, ref name } = self.ast.expr(callee).kind else { return false };
            if self.modifier(e, &name.name).is_none() {
                return false;
            }
            e = base;
        }
        false
    }

    fn reads(&self, root: ExprId, back: bool, calls: &mut VecDeque<(ExprId, bool)>) -> Vec<Read> {
        let mut reads = Vec::new();
        let mut todo = vec![(root, back)];
        while let Some((e, back)) = todo.pop() {
            let expr = self.ast.expr(e);
            match &expr.kind {
                ExprKind::Call { kind: CallKind::Flow, .. } if self.boxed(e) => {
                    calls.push_back((e, back));
                    continue;
                }
                ExprKind::Call { callee, args, .. } => {
                    todo.extend(args.iter().rev().map(|arg| (arg.expr, back)));
                    // In a method call the final name is not a field read.
                    todo.push((receiver(self.ast, *callee).unwrap_or(*callee), back));
                    continue;
                }
                ExprKind::Path(_) | ExprKind::Feedback(_) | ExprKind::Field { .. } | ExprKind::TupleIndex { .. } => {
                    let mut base = e;
                    let mut fields = Vec::new();
                    let name = loop {
                        match &self.ast.expr(base).kind {
                            ExprKind::Field { base: x, name } => {
                                fields.push(name.name.clone());
                                base = *x;
                            }
                            ExprKind::TupleIndex { base: x, index, .. } => {
                                fields.push(index.to_string());
                                base = *x;
                            }
                            ExprKind::Feedback(i) => break Some(i),
                            ExprKind::Path(p) => break p.segments.first(),
                            _ => {
                                todo.push((base, back));
                                break None;
                            }
                        }
                    };
                    if let Some(i) = name
                        && self.locals.contains(&i.name)
                    {
                        fields.reverse();
                        let span = if fields.is_empty() { i.span } else { expr.span };
                        reads.push(Read {
                            name: i.name.clone(),
                            span: self.range(span),
                            fields,
                            back,
                            whole: e == root,
                        });
                    }
                    continue;
                }
                _ => {}
            }
            todo.extend(self.ast.sub_exprs(e).into_iter().rev().map(|x| (x, back)));
        }
        reads
    }
}
