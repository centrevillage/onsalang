//! Verified, evaluated Core to a standalone WebAssembly module (M6-02).
mod boundary;
mod float;
mod int;
mod memory;
mod place;
use place::Loc;

use onsa_core::{export::ExportPlan, *};
use onsa_diag::{SourceMap, Span};
use std::collections::BTreeMap;
use wasm_encoder::{
    self as w,
    BlockType::Empty,
    Encode, Instruction as Ins,
    ValType::{F32, F64, I32, I64},
};

type Result<T = ()> = std::result::Result<T, (Span, String)>;

/// Runtime checks use negative message numbers. Positive numbers index
/// Module.messages (one-based), zero means no message.
#[derive(Clone, Copy)]
#[repr(i32)]
pub enum Check {
    Add = -1,
    Sub = -2,
    Mul = -3,
    Div = -4,
    Neg = -5,
    Zero = -6,
    Shift = -7,
    Abs = -8,
    Nan = -9,
    Range = -10,
    Index = -11,
    Stack = -12,
}

/// Emit only the functions reached from the export plan. Source positions
/// supply panic lines. Unsupported Core returns its span and shape.
pub fn emit(m: &Module, plan: &ExportPlan, sources: &SourceMap) -> Result<Vec<u8>> {
    if let Some(flow) = plan.flows.first() {
        return Err((flow.at, "flow".into()));
    }
    let roots: Vec<_> = plan.fns.iter().map(|f| f.fn_).collect();
    let mut calls = BTreeMap::new();
    let mut out = Sections::default();
    boundary::panic_function(&mut out);
    let reached = reach(m, &roots);
    for &id in &reached.fns {
        let a = abi(m, m.fn_(id), out.funcs.len())?;
        out.signature(&a.types, a.ret);
        calls.insert(id, a);
    }
    let frames: BTreeMap<_, _> = calls.keys().map(|&id| (id, memory::Frame::new(m, m.fn_(id), &calls))).collect();
    let memory = memory::Memory::new(m, &frames, &reached)?;
    let cx = Context { memory, m, sources, calls, fmod: out.funcs.len(), uses_fmod: Default::default() };
    for (&id, a) in &cx.calls {
        out.code.function(&cx.function(m.fn_(id), a, &frames[&id])?);
    }
    if cx.uses_fmod.get() {
        float::fmod(&mut out);
    }
    boundary::finish(out, &cx, plan)
}

#[derive(Default)]
struct Sections {
    types: w::TypeSection,
    funcs: w::FunctionSection,
    code: w::CodeSection,
}

impl Sections {
    fn signature(&mut self, params: &[w::ValType], ret: Option<w::ValType>) {
        self.funcs.function(self.types.len());
        self.types.ty().function(params.iter().copied(), ret);
    }
}

struct Context<'a> {
    memory: memory::Memory,
    m: &'a Module,
    sources: &'a SourceMap,
    calls: BTreeMap<FnId, Abi>,
    fmod: u32,
    uses_fmod: std::cell::Cell<bool>,
}

struct Abi {
    index: u32,
    params: Vec<Option<Loc>>,
    types: Vec<w::ValType>,
    ret: Option<w::ValType>,
    sret: Option<Loc>,
}

fn scalar(m: &Module, ty: CTy, at: Span) -> Result<Option<w::ValType>> {
    match m.tys.kind(ty) {
        TyKind::Unit => Ok(None),
        TyKind::Int(IntKind::I64 | IntKind::U64) => Ok(Some(I64)),
        TyKind::Int(_) | TyKind::Bool | TyKind::Char => Ok(Some(I32)),
        TyKind::Float(FloatKind::F32) => Ok(Some(F32)),
        TyKind::Float(FloatKind::F64) => Ok(Some(F64)),
        _ => Err((at, dump::type_name(m, ty))),
    }
}

// SPEC-GAP(S-1492): reject signatures and bodies beyond engine limits.
const MAX_PARAMS: usize = 1_000;

fn limit(at: Span, what: &str, n: usize, max: usize) {
    if n > max {
        onsa_diag::internal::bug(Some(at), format!("WASM {what} limit exceeded: {n} > {max}"));
    }
}

fn abi(m: &Module, f: &FnDef, index: u32) -> Result<Abi> {
    let mut types = Vec::new();
    let sret = m.tys.sret(f.ret).then(|| Loc::Mem(Reg::allocate(&mut types, I32), 0, f.ret));
    let ret = if sret.is_some() { None } else { scalar(m, f.ret, f.span)? };
    let mut params = Vec::new();
    for p in &f.params {
        params.push(if p.mode.by_address(&m.tys, p.ty) {
            Some(Loc::Mem(Reg::allocate(&mut types, I32), 0, p.ty))
        } else {
            scalar(m, p.ty, f.span)?.map(|t| Loc::Local(Reg::allocate(&mut types, t)))
        });
    }
    limit(f.span, "parameter", types.len(), MAX_PARAMS);
    Ok(Abi { index, params, types, ret, sret })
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
    Break,
    Continue,
    Head,
    Switch,
    Other,
}

struct Body<'a> {
    cx: &'a Context<'a>,
    fp: Reg,
    frame: &'a memory::Frame,
    locals: Vec<Option<Loc>>,
    ret: Option<Loc>,
    labels: Vec<Label>,
    bytes: Vec<u8>,
    // Arithmetic scratch is live only after both operands have been evaluated.
    small: [Reg; 3],
    wide: [Reg; 3],
    float: [Reg; 2],
    types: Vec<w::ValType>,
    limits: [Vec<Reg>; 2],
}

impl Context<'_> {
    fn function(&self, f: &FnDef, abi: &Abi, frame: &memory::Frame) -> Result<w::Function> {
        let body = f.body.as_ref().ok_or_else(|| (f.span, format!("target {}", f.name)))?;
        let mut locals = vec![None; f.locals.len()];
        for (p, &loc) in f.params.iter().zip(&abi.params) {
            locals[p.local.0 as usize] = loc;
        }
        if let Some(l) = f.result_local() {
            locals[l.0 as usize] = abi.sret;
        }
        let mut types = abi.types.clone();
        let fp = if frame.size == 0 { Reg(0) } else { Reg::allocate(&mut types, I32) };
        for ((l, loc), &offset) in f.locals.iter().zip(&mut locals).zip(&frame.locals) {
            if let Some(off) = offset {
                *loc = Some(Loc::Mem(fp, off, l.ty));
            } else if loc.is_none() {
                *loc = scalar(self.m, l.ty, f.span)?.map(|t| Loc::Local(Reg::allocate(&mut types, t)));
            }
        }
        let ret = abi.sret.or_else(|| abi.ret.map(|t| Loc::Local(Reg::allocate(&mut types, t))));
        let small = std::array::from_fn(|_| Reg::allocate(&mut types, I32));
        let wide = std::array::from_fn(|_| Reg::allocate(&mut types, I64));
        let mut code = Body {
            cx: self,
            frame,
            fp,
            locals,
            ret,
            labels: vec![],
            bytes: vec![],
            small,
            wide,
            float: [Reg::allocate(&mut types, F32), Reg::allocate(&mut types, F64)],
            types,
            limits: Default::default(),
        };
        code.enter(f.span);
        if matches!(f.ret_local, Some(ResultLocal { by: ResultBy::Fields, .. })) {
            code.address(ret.unwrap(), f.span);
            code.put([Ins::I32Const(0), Ins::I32Const(size_align(self.m, f.ret).0 as i32), Ins::MemoryFill(0)]);
        }
        code.open(Ins::Block(Empty), Label::Exit);
        code.block(body, ret)?;
        code.end();
        code.leave();
        if let Some(r @ Loc::Local(_)) = ret {
            code.load(r);
        }
        code.put([Ins::End]);
        limit(f.span, "local", code.types.len(), 50_000);
        let mut fun = w::Function::new_with_locals_types(code.types.into_iter().skip(abi.types.len()));
        fun.raw(code.bytes);
        Ok(fun)
    }
}

impl Body<'_> {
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
            match &s.kind {
                Let(l, e) => self.build(self.local(*l), e)?,
                Assign(p, e) => {
                    if !e.read_place().is_some_and(|q| p.same_path(&q)) {
                        let dest = self.place(p, s.span)?;
                        self.build(dest, e)?;
                    }
                }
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
                Alias(..) => return Err((s.span, "Alias".into())),
                Leave(_) => return Err((s.span, "Leave".into())),
                Drop { .. } => return Err((s.span, "Drop".into())),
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

    fn panic(&mut self, msg: i32, span: Span) {
        let line = self.cx.sources.file(span.file).line_col(span.start).line;
        self.put([Ins::I32Const(msg), Ins::I32Const(line as i32), Ins::Call(boundary::PANIC), Ins::Unreachable]);
    }

    fn call(&mut self, id: FnId, args: &[Arg], dst: Option<Loc>, e: &Expr) -> Result {
        let a = &self.cx.calls[&id];
        if a.sret.is_some() {
            self.address(dst.unwrap_or_else(|| self.temp(e)), e.span);
        }
        for (arg, param) in args.iter().zip(&a.params) {
            if matches!(param, Some(Loc::Mem(..))) {
                let l = self.location(&arg.expr)?;
                self.address(l, arg.expr.span);
            } else {
                self.expr(&arg.expr)?;
            }
        }
        self.put([Ins::Call(a.index)]);
        Ok(())
    }

    fn expr(&mut self, e: &Expr) -> Result {
        use ExprKind as E;
        use Ins::*;
        let m = self.cx.m;
        let ty = scalar(m, e.ty, e.span)?;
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
            E::Tag(x) => self.tag(x)?,
            E::Field { .. } | E::Index { .. } | E::Payload { .. } | E::EventRead(..) | E::Move(_) => {
                let l = self.location(e)?;
                self.load(l);
            }
            E::Const(c) => {
                let Some(values::ValueNode::Scalar(bits)) = m.const_value(*c).map(|v| m.values.node(v)) else {
                    return Err((e.span, "Const".into()));
                };
                match *m.tys.kind(e.ty) {
                    TyKind::Int(k) => self.put([int::constant(k, values::integer(k, *bits))]),
                    TyKind::Float(FloatKind::F32) => self.put([F32Const(w::Ieee32::new(*bits as u32))]),
                    TyKind::Float(FloatKind::F64) => self.put([F64Const(w::Ieee64::new(*bits))]),
                    TyKind::Unit => {}
                    _ => self.put([I32Const(*bits as i32)]),
                }
            }
            E::Panic { msg, .. } => self.panic(msg.0 as i32 + 1, e.span),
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
            E::Logic { .. } | E::IfExpr { .. } | E::Block(_) | E::Switch { .. } => {
                let dst = ty.map(|t| Reg::allocate(&mut self.types, t));
                self.build(dst.map(Loc::Local), e)?;
                if let Some(l) = dst {
                    self.put([l.load()]);
                }
            }
            E::Call { callee: Callee::Fn(id), args } => self.call(*id, args, None, e)?,
            _ => return Err(unsupported(e)),
        }
        Ok(())
    }
}

fn unsupported(e: &Expr) -> (Span, String) {
    use ExprKind as E;
    let name = match &e.kind {
        E::Call { .. } => "Call(Value)",
        E::ConstOnPath(_) => "ConstOnPath",
        E::SpanOf(_) => "SpanOf",
        E::FnRef(_) => "FnRef",
        E::Closure { .. } => "Closure",
        E::AsClosure(_) => "AsClosure",
        E::Event { .. } => "Event",
        E::Exits { .. } => "Exits",
        E::Build { .. } => "Build",
        E::Dup(_) => "Dup",
        E::RefOf(_) => "RefOf",
        E::Prim { prim, .. } => return (e.span, prim.name()),
        _ => unreachable!(),
    };
    (e.span, name.into())
}
