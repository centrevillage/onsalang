//! Verified, evaluated Core to a standalone WebAssembly module (§14.4).
mod boundary;
mod float;
mod flow;
mod function;
mod homes;
mod inline;
mod int;
mod memory;
mod place;
mod prims;
mod regs;
mod section;
pub use section::{table, worklet};
mod span;
use place::Loc;

use onsa_core::{export::ExportPlan, *};
use onsa_diag::{SourceMap, Span};
use std::collections::{BTreeMap, HashMap};
use wasm_encoder::{
    self as w,
    BlockType::Empty,
    Encode, Instruction as Ins,
    ValType::{F32, F64, I32, I64},
};

type Result<T = ()> = std::result::Result<T, (Span, String)>;

use onsa_core::prims::Check;

/// Emit the reached functions of a verified and evaluated WASM build.
/// Unsupported features are build diagnostics. A missing translation after
/// this check is a compiler error at the Core node.
pub fn emit(
    m: &Module,
    plan: &ExportPlan,
    sources: &SourceMap,
) -> std::result::Result<Vec<u8>, Vec<onsa_diag::Diagnostic>> {
    emit_with_table(m, plan, sources).map(|(bytes, _)| bytes)
}

/// Return the same JSON as the module's `onsa` section, including any notices.
pub fn emit_with_table(
    m: &Module,
    plan: &ExportPlan,
    sources: &SourceMap,
) -> std::result::Result<(Vec<u8>, String), Vec<onsa_diag::Diagnostic>> {
    emit_inner(m, plan, sources, false)
}

/// Test harness only: observe stack restoration and dirty the stack between calls.
#[doc(hidden)]
pub fn emit_for_test(
    m: &Module,
    plan: &ExportPlan,
    sources: &SourceMap,
) -> std::result::Result<Vec<u8>, Vec<onsa_diag::Diagnostic>> {
    emit_inner(m, plan, sources, true).map(|(bytes, _)| bytes)
}

fn emit_inner(
    m: &Module,
    plan: &ExportPlan,
    sources: &SourceMap,
    test: bool,
) -> std::result::Result<(Vec<u8>, String), Vec<onsa_diag::Diagnostic>> {
    let mut roots: Vec<_> = plan.fns.iter().map(|f| f.fn_).collect();
    for e in &plan.flows {
        let f = &m.flows[e.flow].fns;
        roots.extend([f.init, f.reset, f.c_process().unwrap()]);
        roots.extend(f.params_default);
    }
    let ds = onsa_core::prims::check(m, &roots, prims::supports, prims::unsupported_type);
    if !ds.is_empty() {
        return Err(ds);
    }
    generate(m, plan, sources, roots, test)
}

fn translated<T>(result: Result<T>) -> T {
    result.unwrap_or_else(|(at, what)| onsa_diag::internal::bug(Some(at), format!("missing WASM translation: {what}")))
}

fn generate(
    m: &Module,
    plan: &ExportPlan,
    sources: &SourceMap,
    mut roots: Vec<FnId>,
    test: bool,
) -> std::result::Result<(Vec<u8>, String), Vec<onsa_diag::Diagnostic>> {
    let mut reached = reach(m, &roots);
    let start = roots.len();
    function::walk(m, &reached, &mut |e| {
        if let ExprKind::Prim { prim: prim::Prim::Math(f, k), .. } = e.kind
            && !f.is_exact()
        {
            roots.push(soft(m, f, k, e.span));
        }
    });
    let ported = roots.len() != start;
    if ported {
        reached = reach(m, &roots);
    }
    let public: std::collections::HashSet<_> = roots[..start].iter().copied().collect();
    let mut values = function::Values::default();
    let mut out = Sections::default();
    boundary::panic_function(&mut out);
    translated(values.collect(m, &reached, &mut out));
    let inline = inline::plan(m, &reached, &roots, &values);

    for &id in &reached.fns {
        let f = m.fn_(id);
        let (params, caps) = f.env_split().unwrap();
        let a = translated(abi(
            m,
            params.iter().map(|p| (p.mode, p.ty)),
            f.ret,
            f.span,
            out.funcs.len(),
            !caps.is_empty(),
            public.contains(&id),
        ));
        if inline.keep.contains(&id) {
            out.signature(&a.types, &a.ret);
        }
        values.calls.insert(id, a);
    }
    let frames: BTreeMap<_, _> =
        values.calls.iter().map(|(&id, a)| (id, memory::Frame::new(m, m.fn_(id), a, &values))).collect();
    let wrappers: Vec<_> = plan.flows.iter().map(|e| flow::frame(m, e)).collect();
    let memory = memory::Memory::new(m, &frames, &reached, &values, &wrappers, plan)?;
    let cx = Context {
        inline,
        frames,
        values,
        memory,
        m,
        sources,
        ported,
        fmod: out.funcs.len(),
        uses_fmod: Default::default(),
    };
    let processes: HashMap<_, _> = plan
        .flows
        .iter()
        .map(|e| {
            let f = &m.flows[e.flow].fns;
            (f.c_process().unwrap(), f)
        })
        .collect();
    for (&id, a) in &cx.values.calls {
        if cx.inline.keep.contains(&id) {
            out.code.function(&translated(cx.function(id, a, processes.get(&id).copied())));
        }
    }
    if cx.uses_fmod.get() {
        float::fmod(&mut out);
    }
    Ok(boundary::finish(out, &cx, plan, &wrappers, test))
}

#[derive(Default)]
struct Sections {
    types: w::TypeSection,
    funcs: w::FunctionSection,
    code: w::CodeSection,
}

impl Sections {
    fn signature(&mut self, params: &[w::ValType], ret: &[w::ValType]) {
        self.funcs.function(self.types.len());
        self.function_type(params, ret);
    }

    fn function_type(&mut self, params: &[w::ValType], ret: &[w::ValType]) {
        self.types.ty().function(params.iter().copied(), ret.iter().copied());
    }
}

struct Context<'a> {
    inline: inline::Plan,
    frames: BTreeMap<FnId, memory::Frame>,
    values: function::Values,
    memory: memory::Memory,
    m: &'a Module,
    sources: &'a SourceMap,
    /// A function of `std.math.soft`, ported from other projects, is in the module.
    ported: bool,
    fmod: u32,
    uses_fmod: std::cell::Cell<bool>,
}

struct Abi {
    index: u32,
    params: Vec<Option<Loc>>,
    types: Vec<w::ValType>,
    ret: Vec<w::ValType>,
    sret: Option<Loc>,
}

// Frame layout and instruction selection must agree on whose address a call takes.
enum Passing {
    Value,
    Address,
    Copy,
}

fn is_place(x: &Expr) -> bool {
    walk::chain(x) || matches!(x.kind, ExprKind::Move(_))
}

impl Abi {
    fn arguments<'a>(&'a self, args: &'a [Arg]) -> impl Iterator<Item = (&'a Expr, Passing)> {
        args.iter().zip(&self.params).map(|(arg, param)| {
            let how = match param {
                Some(Loc::Mem(..)) if arg.mode == Mode::Move => Passing::Copy,
                Some(Loc::Mem(..)) => Passing::Address,
                _ => Passing::Value,
            };
            (&arg.expr, how)
        })
    }
}

fn paired(kind: &TyKind) -> bool {
    matches!(kind, TyKind::Span(_) | TyKind::Closure(_))
}

fn value_types(m: &Module, ty: CTy, at: Span) -> Result<&'static [w::ValType]> {
    scalar_types(m, ty).ok_or_else(|| (at, dump::type_name(m, ty)))
}

fn scalar_types(m: &Module, ty: CTy) -> Option<&'static [w::ValType]> {
    match m.tys.kind(ty) {
        TyKind::Unit => Some(&[]),
        k if paired(k) => Some(&[I32, I32]),
        TyKind::Int(IntKind::I64 | IntKind::U64) => Some(&[I64]),
        TyKind::Int(_) | TyKind::Bool | TyKind::Char | TyKind::FnPtr(_) | TyKind::Ref(_) => Some(&[I32]),
        TyKind::Float(FloatKind::F32) => Some(&[F32]),
        TyKind::Float(FloatKind::F64) => Some(&[F64]),
        _ => None,
    }
}

// Reject signatures and bodies beyond engine limits (S-1492).
const MAX_PARAMS: usize = 1_000;

fn limit(at: Span, what: &str, n: usize, max: usize) {
    if n > max {
        onsa_diag::internal::bug(Some(at), format!("WASM {what} limit exceeded: {n} > {max}"));
    }
}

// Exported functions with aggregates (now E0200) will need address/leaf conversion for indirect calls.
fn abi(
    m: &Module,
    args: impl Iterator<Item = (Mode, CTy)> + Clone,
    result: CTy,
    at: Span,
    index: u32,
    env: bool,
    public: bool,
) -> Result<Abi> {
    let leaves = |ty| if !public && m.tys.is_aggregate(ty) { regs::leaves(m, ty) } else { None };
    let mut types = Vec::new();
    let mut sret = None;
    let ret = if let Some(v) = leaves(result) {
        v
    } else if m.tys.sret(result) {
        sret = Some(Loc::Mem(Reg::allocate(&mut types, I32), 0, result));
        vec![]
    } else {
        value_types(m, result, at)?.to_vec()
    };
    let mut params = Vec::new();
    for (mode, ty) in args.clone() {
        params.push(
            if mode != Mode::Inout
                && let Some(v) = leaves(ty)
            {
                let first = Reg(types.len() as u32);
                types.extend(v);
                Some(Loc::Regs(first, ty))
            } else if mode.by_address(&m.tys, ty) || m.tys.is_aggregate(ty) {
                Some(Loc::Mem(Reg::allocate(&mut types, I32), 0, ty))
            } else {
                Loc::allocate(&mut types, ty, value_types(m, ty, at)?)
            },
        );
    }
    // Always leave room for an environment: the two arms of a closure
    // call, with it and without, must pass the arguments alike.
    if !public && types.len() >= MAX_PARAMS {
        return abi(m, args, result, at, index, env, true);
    }
    if env {
        types.push(I32);
    }
    limit(at, "parameter", types.len(), MAX_PARAMS);
    Ok(Abi { index, params, types, ret, sret })
}

fn soft(m: &Module, f: prim::MathFn, k: FloatKind, at: Span) -> FnId {
    *m.soft
        .get(&(f, k))
        .unwrap_or_else(|| onsa_diag::internal::bug(Some(at), format!("missing soft binding: {f:?} {k:?}")))
}

#[derive(Clone, Copy, PartialEq)]
struct Reg(u32);

impl Reg {
    fn allocate(types: &mut Vec<w::ValType>, ty: w::ValType) -> Self {
        let l = Self(types.len() as u32);
        types.push(ty);
        l
    }

    fn load(self) -> Ins<'static> {
        Ins::LocalGet(self.0)
    }

    fn store(self) -> Ins<'static> {
        Ins::LocalSet(self.0)
    }
}

#[derive(PartialEq)]
enum Label {
    Exit,
    Failed,
    Break,
    Continue,
    Head,
    Switch,
    Leave,
    Pick,
    Other,
}

struct Body<'a> {
    cx: &'a Context<'a>,
    fp: Reg,
    frame: &'a memory::Frame,
    def: Option<FnId>, // Entry wrappers have no Core body.
    saved: HashMap<LocalId, &'a Expr>,
    split: HashMap<(LocalId, u32), Loc>,
    locals: Vec<Option<Loc>>,
    ret: Option<Loc>,
    labels: Vec<Label>,
    // The one statement guarded by the nullable process parameter (§14.2).
    ctl: Option<(*const Stmt, Loc)>,
    leaving: Option<Loc>,
    bytes: Vec<u8>,
    // Arithmetic scratch is live only after both operands have been evaluated.
    small: [Reg; 3],
    wide: [Reg; 3],
    float: [Reg; 2],
    types: Vec<w::ValType>,
    limits: [Vec<Reg>; 2],
    free: HashMap<CTy, Vec<Loc>>,
}

impl Context<'_> {
    fn function(&self, id: FnId, abi: &Abi, flow: Option<&FlowFns>) -> Result<w::Function> {
        let f = self.m.fn_(id);
        let mut code = Body::new(self, &self.frames[&id], abi.types.clone());
        let ret = match abi.sret {
            Some(l) => Some(l),
            None => code.fresh(f.ret, f.span)?,
        };
        code.content(id, &abi.params, ret, flow)?;
        if let Some(r) = ret
            && abi.sret.is_none()
        {
            code.push_parts(r, f.span);
        }
        code.put([Ins::End]);
        limit(f.span, "local", code.types.len(), 50_000);
        let mut fun = w::Function::new_with_locals_types(code.types.into_iter().skip(abi.types.len()));
        fun.raw(code.bytes);
        Ok(fun)
    }
}

impl<'a> Body<'a> {
    fn fresh(&mut self, ty: CTy, at: Span) -> Result<Option<Loc>> {
        let m = self.cx.m;
        Ok(if m.tys.is_aggregate(ty) {
            Some(regs::allocate(&mut self.types, m, ty))
        } else {
            Loc::allocate(&mut self.types, ty, value_types(m, ty, at)?)
        })
    }

    fn content(&mut self, id: FnId, params: &[Option<Loc>], ret: Option<Loc>, flow: Option<&FlowFns>) -> Result {
        let code = self;
        let m = code.cx.m;
        let f = m.fn_(id);
        let frame = code.frame;
        code.def = Some(id);
        let body = f.body.as_ref().ok_or_else(|| (f.span, format!("target {}", f.name)))?;
        let mut locals = vec![None; f.locals.len()];
        for (p, &loc) in f.params.iter().zip(params) {
            locals[p.local.0 as usize] = loc;
        }
        // A result whose address is taken lives in the frame. Its return
        // expression copies it to ret, just like any other returned value.
        if let Some(l) = f.result_local()
            && frame.locals[l.0 as usize].is_none()
        {
            locals[l.0 as usize] = ret;
        }
        code.saved = f.saved_reads();
        code.ret = ret;
        code.locals = locals;
        if let Some((i, p)) = flow.and_then(|fns| export::param_call(m, fns, f, body)) {
            code.ctl = Some((&body.stmts[i], code.local(p).unwrap()));
        }
        code.enter(f.span);
        code.captures(f, &code.cx.values.calls[&id]);
        for (i, (l, &offset)) in f.locals.iter().zip(&frame.locals).enumerate() {
            let id = LocalId(i as u32);
            if let Some(h) = f.homes_of(id).iter().find(|h| homes::binds(m, f, h)) {
                if h.part.is_some() {
                    code.locals[i] = Some(Loc::Split(id));
                }
            } else if let Some(off) = offset {
                let dst = Loc::Mem(code.fp, off, l.ty);
                if let Some(src) = code.locals[i].replace(dst) {
                    code.copy(dst, src, size_align(m, l.ty).0, f.span);
                }
            } else if code.locals[i].is_none()
                && l.kind.holds_value()
                && (frame.declared[i] || !homes::uses_home(m, l.ty))
            {
                // A large local the body does not declare has no storage (R-666).
                code.locals[i] = code.fresh(l.ty, f.span)?;
            }
        }
        for &(id, k, off, ty) in &frame.split {
            code.split.insert((id, k), Loc::Mem(code.fp, off, ty));
        }
        for &(id, k, ty) in &frame.parts {
            code.split.insert((id, k), regs::allocate(&mut code.types, m, ty));
        }
        // Only flow init (non-rt, never inlined) uses Fields. Its locals start at zero.
        if let Some(ResultLocal { local, by: ResultBy::Fields }) = f.ret_local
            && let Some(l @ Loc::Mem(..)) = code.local(local)
        {
            code.address(l, f.span);
            code.put([Ins::I32Const(0), Ins::I32Const(size_align(m, f.ret).0 as i32), Ins::MemoryFill(0)]);
        }
        code.open(Ins::Block(Empty), Label::Exit);
        code.block(body, ret)?;
        code.end();
        code.leave();
        Ok(())
    }

    fn new(cx: &'a Context<'a>, frame: &'a memory::Frame, mut types: Vec<w::ValType>) -> Self {
        let fp = if frame.size == 0 { Reg(0) } else { Reg::allocate(&mut types, I32) };
        let small = std::array::from_fn(|_| Reg::allocate(&mut types, I32));
        let wide = std::array::from_fn(|_| Reg::allocate(&mut types, I64));
        Self {
            cx,
            frame,
            fp,
            def: None,
            saved: HashMap::new(),
            split: HashMap::new(),
            locals: vec![],
            ctl: None,
            ret: None,
            labels: vec![],
            leaving: None,
            bytes: vec![],
            small,
            wide,
            float: [Reg::allocate(&mut types, F32), Reg::allocate(&mut types, F64)],
            types,
            limits: Default::default(),
            free: HashMap::new(),
        }
    }
    fn put<const N: usize>(&mut self, ops: [Ins<'_>; N]) {
        for op in ops {
            op.encode(&mut self.bytes);
        }
    }

    fn open(&mut self, op: Ins<'_>, label: Label) {
        self.put([op]);
        self.labels.push(label);
    }

    fn end(&mut self) {
        self.labels.pop();
        self.put([Ins::End]);
    }

    fn depth(&self, label: Label, skip: u32) -> u32 {
        self.labels.iter().rev().enumerate().filter(|(_, l)| **l == label).nth(skip as usize).unwrap().0 as u32
    }

    fn local(&self, id: LocalId) -> Option<Loc> {
        self.locals[id.0 as usize]
    }

    fn build(&mut self, dst: Option<Loc>, e: &Expr) -> Result {
        match &e.kind {
            ExprKind::IfExpr { cond, then, else_ } => self.branch(cond, then, else_, dst),
            ExprKind::Block(b) => self.block(b, dst),
            ExprKind::Switch { scrutinee, arms, default } => self.switch(scrutinee, arms, default.as_ref(), dst),
            ExprKind::Exits { arms } => {
                self.open(Ins::Block(Empty), Label::Leave);
                let outer = std::mem::replace(&mut self.leaving, dst);
                for arm in arms {
                    self.block(arm, None)?;
                }
                self.leaving = outer;
                self.end();
                Ok(())
            }
            ExprKind::Unset => Ok(()),
            _ if self.cx.m.tys.is_aggregate(e.ty) => self.aggregate(dst, e),
            ExprKind::Logic { op, lhs, rhs } if !matches!(dst, Some(Loc::Mem(..))) => {
                self.expr(lhs)?;
                let or = *op == LogicOp::Or;
                if or {
                    self.put([Ins::I32Eqz]);
                }
                self.open(Ins::If(Empty), Label::Other);
                self.build(dst, rhs)?;
                if let Some(Loc::Local(l)) = dst {
                    self.put([Ins::Else, Ins::I32Const(i32::from(or)), l.store()]);
                }
                self.end();
                Ok(())
            }
            _ => self.store(dst, e),
        }
    }

    fn branch(&mut self, cond: &Expr, then: &Block, else_: &Block, dst: Option<Loc>) -> Result {
        self.expr(cond)?;
        self.open(Ins::If(Empty), Label::Other);
        self.block(then, dst)?;
        self.put([Ins::Else]);
        self.block(else_, dst)?;
        self.end();
        Ok(())
    }

    fn block(&mut self, block: &Block, dst: Option<Loc>) -> Result {
        use StmtKind::*;
        for s in &block.stmts {
            let ctl = self.ctl.filter(|(stmt, _)| std::ptr::eq(*stmt, s));
            if let Some((_, p)) = ctl {
                self.address(p, s.span);
                self.open(Ins::If(Empty), Label::Other);
            }
            match &s.kind {
                Let(l, e) => self.let_(*l, e, s.span)?,
                Assign(p, e) => self.put_value(p, e, s.span)?,
                Expr(e) => self.build(None, e)?,
                If(c, t, f) => self.branch(c, t, f, None)?,
                While(c, b) => {
                    self.open(Ins::Block(Empty), Label::Break);
                    self.open(Ins::Loop(Empty), Label::Continue);
                    self.expr(c)?;
                    self.put([Ins::I32Eqz, Ins::BrIf(self.depth(Label::Break, 0))]);
                    self.block(b, None)?;
                    self.put([Ins::Br(self.depth(Label::Continue, 0))]);
                    self.end();
                    self.end();
                }
                ForRange { local, lo, hi, body, inclusive } => self.range(*local, lo, hi, body, *inclusive)?,
                Break(n) => self.put([Ins::Br(self.depth(Label::Break, *n))]),
                Continue(n) => self.put([Ins::Br(self.depth(Label::Continue, *n))]),
                Return(e) => {
                    if let Some(e) = e {
                        self.build(self.ret, e)?;
                    }
                    self.put([Ins::Br(self.depth(Label::Exit, 0))]);
                }
                Alias(l, p) => self.locals[l.0 as usize] = self.place(p, s.span)?,
                Leave(e) => {
                    if let Some(e) = e {
                        self.build(self.leaving, e)?;
                    }
                    self.put([Ins::Br(self.depth(Label::Leave, 0))]);
                }
                Drop { .. } => return Err((s.span, "Drop".into())),
            }
            if ctl.is_some() {
                self.end();
            }
        }
        if let Some(e) = &block.value {
            self.build(dst, e)?;
        }
        Ok(())
    }

    fn range(&mut self, id: LocalId, lo: &Expr, hi: &Expr, b: &Block, inclusive: bool) -> Result {
        use Ins::*;
        let Some(Loc::Local(i)) = self.local(id) else { unreachable!() };
        let k = int::kind(lo.ty);
        let wide = k.bits() == 64;
        let limit = self.limits[wide as usize]
            .pop()
            .unwrap_or_else(|| Reg::allocate(&mut self.types, if wide { I64 } else { I32 }));
        self.build(Some(Loc::Local(i)), lo)?;
        self.build(Some(Loc::Local(limit)), hi)?;
        self.open(Block(Empty), Label::Break);
        self.open(Loop(Empty), Label::Head);
        let done = if inclusive { CmpOp::Gt } else { CmpOp::Ge };
        self.put([i.load(), limit.load(), int::cmp(done, lo.ty), BrIf(self.depth(Label::Break, 0))]);
        self.open(Block(Empty), Label::Continue);
        self.block(b, None)?;
        self.end();
        // Continue also comes here. Never increment an inclusive maximum.
        if inclusive {
            self.put([i.load(), limit.load(), int::cmp(CmpOp::Eq, lo.ty), BrIf(self.depth(Label::Break, 0))]);
        }
        self.put([
            i.load(),
            int::constant(k, 1),
            if wide { I64Add } else { I32Add },
            i.store(),
            Br(self.depth(Label::Head, 0)),
        ]);
        self.end();
        self.end();
        self.limits[wide as usize].push(limit);
        Ok(())
    }

    fn elements(&mut self, i: Reg, len: Ins<'_>, body: impl FnOnce(&mut Self) -> Result) -> Result {
        use Ins::*;
        self.put([I32Const(0), i.store()]);
        self.open(Block(Empty), Label::Break);
        self.open(Loop(Empty), Label::Head);
        self.put([i.load(), len, I32GeU, BrIf(self.depth(Label::Break, 0))]);
        body(self)?;
        self.put([i.load(), I32Const(1), I32Add, i.store(), Br(self.depth(Label::Head, 0))]);
        self.end();
        self.end();
        Ok(())
    }

    fn panic(&mut self, msg: &str, span: Span) {
        let file = self.cx.sources.file(span.file);
        let line = file.line_col(span.start).line;
        let ptr = |s: &str| {
            Ins::I32Const(if self.cx.m.exports.strip_panic_messages {
                0
            } else {
                self.cx.memory.string(s, span) as i32
            })
        };
        self.put([
            ptr(msg),
            ptr(file.name()),
            Ins::I32Const(line as i32),
            Ins::Call(boundary::PANIC),
            Ins::Unreachable,
        ]);
    }

    fn temp_regs(&mut self, ty: CTy) -> Loc {
        self.free.entry(ty).or_default().pop().unwrap_or_else(|| regs::allocate(&mut self.types, self.cx.m, ty))
    }

    // Address arguments, including a private copy for a move, are
    // prepared identically for a call and an inlined body.
    fn argument_address(&mut self, x: &Expr, how: Passing) -> Result<Option<Loc>> {
        match how {
            Passing::Address => Ok(Some(self.location(x)?)),
            Passing::Copy => {
                let l = self.temp(x);
                self.build(Some(l), x)?;
                Ok(Some(l))
            }
            Passing::Value => Ok(None),
        }
    }

    fn call(&mut self, callee: &Callee, args: &[Arg], dst: Option<Loc>, e: &Expr) -> Result {
        let a = self.cx.values.callee(callee);
        if let Callee::Fn(id) = callee
            && self.cx.inline.pairs.contains(&(self.def.unwrap(), *id))
        {
            return self.inline(*id, args, dst, e);
        }
        let target = if let Callee::Value(x) = callee {
            let loc = Loc::allocate(&mut self.types, x.ty, value_types(self.cx.m, x.ty, x.span)?);
            self.build(loc, x)?;
            loc
        } else {
            None
        };
        // A callee returning by address cannot write directly to locals.
        if a.sret.is_some() {
            let slot = dst.filter(|d| matches!(d, Loc::Mem(..))).unwrap_or_else(|| self.temp(e));
            self.address(slot, e.span);
        }
        for (x, how) in a.arguments(args) {
            if let Some(loc) = self.argument_address(x, how)? {
                self.address(loc, x.span);
            } else if !self.cx.m.tys.is_aggregate(x.ty) {
                self.expr(x)?;
            } else if is_place(x) {
                let l = self.location(x)?;
                self.push_parts(l, x.span);
            } else {
                let tmp = self.temp_regs(x.ty);
                self.build(Some(tmp), x)?;
                self.push_parts(tmp, x.span);
                self.free.get_mut(&x.ty).unwrap().push(tmp);
            }
        }
        match target {
            None => self.put([Ins::Call(a.index)]),
            Some(l) => self.indirect(l, a.index),
        }
        if a.sret.is_some() {
            if let Some(d @ Loc::Regs(..)) = dst {
                self.copy_parts(d, self.temp(e), e.span);
            }
        } else if self.cx.m.tys.is_aggregate(e.ty) {
            match dst {
                None => a.ret.iter().for_each(|_| self.put([Ins::Drop])),
                Some(d @ Loc::Mem(..)) => {
                    let tmp = self.temp_regs(e.ty);
                    self.pop_parts(tmp, e.span);
                    self.copy_parts(d, tmp, e.span);
                    self.free.get_mut(&e.ty).unwrap().push(tmp);
                }
                Some(d) => self.pop_parts(d, e.span),
            }
        }
        Ok(())
    }

    fn expr(&mut self, e: &Expr) -> Result {
        use ExprKind as E;
        use Ins::*;
        let m = self.cx.m;
        let ty = value_types(m, e.ty, e.span)?;
        match &e.kind {
            E::Lit(Lit::Int(n)) => self.put([int::constant(int::kind(e.ty), *n)]),
            E::Lit(Lit::Bool(b)) => self.put([I32Const(i32::from(*b))]),
            E::Lit(Lit::Char(c)) => self.put([I32Const(*c as i32)]),
            E::Lit(Lit::F32(x)) => self.put([F32Const((*x).into())]),
            E::Lit(Lit::F64(x)) => self.put([F64Const((*x).into())]),
            E::Lit(Lit::Unit) => {}
            E::Local(l) => {
                if let Some(l) = self.local(*l) {
                    self.load(l);
                }
            }
            E::RefOf(p) => {
                let l = self.place(p, e.span)?.unwrap();
                self.address(l, e.span);
            }
            E::SpanOf(x) => {
                let TyKind::Array(_, n) = *m.tys.kind(x.ty) else { return Err((x.span, dump::type_name(m, x.ty))) };
                let base = self.location(x)?;
                self.address(base, x.span);
                self.put([I32Const(n as i32)]);
            }
            E::Tag(x) => self.tag(x)?,
            E::Field { .. } | E::Index { .. } | E::Payload { .. } | E::EventRead(..) | E::Move(_) => {
                let l = self.location(e)?;
                self.load(l);
            }
            E::Const(c) if m.const_(*c).skipped() => self.put([Unreachable]),
            E::Const(c) => {
                let bits = match m.const_value(*c).map(|v| m.values.node(v)) {
                    Some(values::ValueNode::Scalar(bits)) => bits,
                    Some(values::ValueNode::Fn(id)) => {
                        self.put([I32Const(self.cx.values.table[id])]);
                        return Ok(());
                    }
                    _ => return Err((e.span, "Const".into())),
                };
                match *m.tys.kind(e.ty) {
                    TyKind::Int(k) => self.put([int::constant(k, values::integer(k, *bits))]),
                    TyKind::Float(FloatKind::F32) => self.put([F32Const(w::Ieee32::new(*bits as u32))]),
                    TyKind::Float(FloatKind::F64) => self.put([F64Const(w::Ieee64::new(*bits))]),
                    TyKind::Unit => {}
                    _ => self.put([I32Const(*bits as i32)]),
                }
            }
            E::Panic { msg, .. } => self.panic(&self.cx.m.messages[msg.0 as usize], e.span),
            E::Unary(UnOp::Neg, x) if m.tys.is_float(x.ty) => {
                self.expr(x)?;
                self.put([float::width(x.ty)(F32Neg, F64Neg)]);
            }
            E::Unary(op, x) => self.unary(*op, x, e.span)?,
            E::Binary { op, lhs, rhs, .. } if m.tys.is_float(lhs.ty) => self.float_binary(*op, lhs, rhs)?,
            E::Binary { op, overflow, lhs, rhs } => self.binary(*op, *overflow, lhs, rhs, e.span)?,
            E::Cast(x) if m.tys.is_int(x.ty) && m.tys.is_int(e.ty) => self.cast(x, e.ty)?,
            E::Cast(x) => self.convert_float(x, e.ty)?,
            E::Prim { prim, args } => self.prim(prim, args, e)?,
            E::Cmp { op, lhs, rhs } => {
                self.expr(lhs)?;
                self.expr(rhs)?;
                self.put([if m.tys.is_float(lhs.ty) { float::cmp(*op, lhs.ty) } else { int::cmp(*op, lhs.ty) }]);
            }
            E::Logic { .. } | E::IfExpr { .. } | E::Block(_) | E::Switch { .. } | E::Exits { .. } => {
                let dst = Loc::allocate(&mut self.types, e.ty, ty);
                self.build(dst, e)?;
                if let Some(l) = dst {
                    self.load(l);
                }
            }
            E::Call { callee, args } => self.call(callee, args, None, e)?,
            E::FnRef(id) => self.put([I32Const(self.cx.values.table[id])]),
            E::AsClosure(x) => {
                self.expr(x)?;
                self.put([I32Const(0)]);
            }
            E::Closure { fn_, caps } => self.closure(*fn_, caps, e)?,
            _ => return Err(unsupported(e)),
        }
        Ok(())
    }
}

fn unsupported(e: &Expr) -> (Span, String) {
    use ExprKind as E;
    let name = match &e.kind {
        E::ConstOnPath(_) => "ConstOnPath",
        E::Dup(_) => "Dup",
        E::Prim { prim, .. } => return (e.span, prim.name()),
        _ => unreachable!(),
    };
    (e.span, name.into())
}
