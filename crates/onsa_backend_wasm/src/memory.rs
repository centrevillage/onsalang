//! Shadow stack and read-only initializers, in the order of Core's layouts.
use super::*;
use Ins::*;
use onsa_core::prim::Prim;

use values::{ValueId, ValueNode};

pub(super) const SP: u32 = 3;
const PAGE: u64 = 65536;
const RESERVED: u32 = 16;

pub(super) struct Memory {
    pub top: u32,
    strings: std::cell::RefCell<HashMap<String, u32>>,
    pub data: std::cell::RefCell<Vec<u8>>,
    tuples: Vec<std::cell::OnceCell<Vec<u32>>>,
    pub constants: HashMap<ValueId, u32>,
}

fn address(n: u64, at: Span) -> u32 {
    n.try_into().unwrap_or_else(|_| onsa_diag::internal::bug(Some(at), format!("WASM address overflow: {n}")))
}

pub(super) fn variants(m: &Module, t: CTy) -> &[(String, Vec<CTy>)] {
    let TyKind::Enum(id) = *m.tys.kind(t) else { unreachable!() };
    let TypeDefKind::Enum { variants } = &m.ty(id).kind else { unreachable!() };
    variants
}

pub(super) fn tag_type(m: &Module, t: CTy) -> CTy {
    Types::int(layout::tag_kind(variants(m, t).len()))
}

pub(super) fn payload(m: &Module, t: CTy, tag: u32, i: u32) -> (u32, CTy) {
    let ts = &variants(m, t)[tag as usize].1;
    let offset = m.layouts().payload_offset(m, t) + m.layouts().record_offsets(ts)[i as usize];
    (offset, ts[i as usize])
}

impl Memory {
    pub fn new(
        m: &Module,
        frames: &BTreeMap<FnId, Frame>,
        reached: &Reach,
        functions: &function::Values,
        wrappers: &[Frame],
        plan: &ExportPlan,
    ) -> std::result::Result<Self, Vec<onsa_diag::Diagnostic>> {
        let stack: u64 = frames.values().chain(wrappers).map(|a| u64::from(a.size)).sum();
        let top = if stack == 0 {
            RESERVED
        } else {
            u32::try_from((stack + (1 << 20)).next_multiple_of(PAGE)).map_err(|_| {
                use onsa_diag::{Stage, unsupported::Feature};
                let (_, at) = frames
                    .iter()
                    .map(|(&id, a)| (a.size, m.fn_(id).span))
                    .chain(wrappers.iter().zip(&plan.flows).map(|(a, e)| (a.size, e.at)))
                    .max_by_key(|&(size, _)| size)
                    .unwrap();
                vec![Feature::WasmStack.diagnostic(Stage::Build, at, &[])]
            })?
        };
        let mut constants = HashMap::new();
        let mut values = vec![];
        let mut types = vec![];
        for &id in &reached.consts {
            let c = m.const_(id);
            if !c.skipped() && m.tys.is_aggregate(c.ty) {
                let v = translated(m.const_value(id).ok_or_else(|| (c.span, "Const".into())));
                if constants.insert(v, 0).is_none() {
                    values.push((v, c.span));
                    types.push(c.ty);
                }
            }
        }
        let size = target::record_extent(m, &types).0;
        let end = u64::from(top) + u64::from(size);
        if let Some(&(_, at)) = values.last() {
            address(end, at);
        }
        let tuples = vec![Default::default(); m.tys.kinds().len()];
        let mut memory = Self { top, strings: Default::default(), data: Default::default(), constants, tuples };
        let mut data = vec![0; size as usize];
        for ((v, _), offset) in values.into_iter().zip(m.layouts().record_offsets(&types)) {
            memory.constants.insert(v, top + offset);
            memory.write(m, &mut data[offset as usize..], v, functions);
        }
        memory.data = data.into();
        Ok(memory)
    }

    pub fn pages(&self) -> u64 {
        (u64::from(self.top) + self.data.borrow().len() as u64).div_ceil(PAGE)
    }

    pub fn string(&self, text: &str, at: Span) -> u32 {
        if text.is_empty() {
            return 0;
        }
        let mut strings = self.strings.borrow_mut();
        if let Some(&p) = strings.get(text) {
            return p;
        }
        let mut data = self.data.borrow_mut();
        let p = u64::from(self.top) + data.len() as u64;
        address(p + text.len() as u64 + 1, at);
        data.extend_from_slice(text.as_bytes());
        data.push(0);
        strings.insert(text.into(), p as u32);
        p as u32
    }

    pub fn stack(&self) -> bool {
        self.top != RESERVED
    }

    /// Grouped inputs have no Core params_default function. The public and
    /// internal layouts coincide, including the enum tag (§11.7, §14.4).
    pub fn defaults(&self, m: &Module, e: &export::FlowExport) -> (u32, u32) {
        use params::{KnobDefault::*, ParamInputMeta::*};
        let process = m.flows[e.flow].fns.c_process().unwrap();
        let (size, align) = size_align(m, m.fn_(process).params[1].ty);
        let mut data = self.data.borrow_mut();
        let start = data.len().next_multiple_of(align as usize);
        let ptr = u64::from(self.top) + start as u64;
        address(ptr + u64::from(size), e.at);
        data.resize(start + size as usize, 0);
        e.param_fields(m, |_, ty, offset, meta| {
            let value = match meta.expect("defaulted input") {
                Param(p) => p.default_value(m).unwrap(),
                Host(h) => Scalar(h.default()),
            };
            let bits = match value {
                Variant(id) => u64::from(id),
                Scalar(ParamNumber::Bool(b)) => u64::from(b),
                Scalar(ParamNumber::Int(x)) => x as u64,
                Scalar(ParamNumber::Float(x)) if ty == Types::float(FloatKind::F32) => (x as f32).to_bits().into(),
                Scalar(ParamNumber::Float(x)) => x.to_bits(),
            };
            let i = start + offset as usize;
            let n = size_align(m, ty).0 as usize;
            data[i..i + n].copy_from_slice(&bits.to_le_bytes()[..n]);
        });
        (ptr as u32, size)
    }

    fn write(&self, m: &Module, dst: &mut [u8], v: ValueId, functions: &function::Values) {
        use ValueNode::*;
        let ty = m.values.ty(v);
        let dst = &mut dst[..size_align(m, ty).0 as usize];
        match m.values.node(v) {
            Scalar(bits) => dst.copy_from_slice(&bits.to_le_bytes()[..dst.len()]),
            Scalars(_) => {
                let TyKind::Array(t, n) = *m.tys.kind(ty) else { unreachable!() };
                for (i, d) in dst.chunks_mut(size_align(m, t).0 as usize).take(n as usize).enumerate() {
                    d.copy_from_slice(&m.values.scalar(v, i).to_le_bytes()[..d.len()]);
                }
            }
            Parts(xs) => {
                for (i, &x) in xs.iter().enumerate() {
                    self.write(m, &mut dst[self.offset(m, ty, i as u32) as usize..], x, functions);
                }
            }
            Repeat(x, _) => {
                let size = size_align(m, m.values.ty(*x)).0 as usize;
                self.write(m, dst, *x, functions);
                let (first, rest) = dst.split_at_mut(size);
                for d in rest.chunks_mut(size) {
                    d.copy_from_slice(first);
                }
            }
            Variant(tag, xs) => {
                let n = size_align(m, tag_type(m, ty)).0 as usize;
                dst[..n].copy_from_slice(&tag.to_le_bytes()[..n]);
                for (i, &x) in xs.iter().enumerate() {
                    let (off, _) = payload(m, ty, *tag, i as u32);
                    self.write(m, &mut dst[off as usize..], x, functions);
                }
            }
            Fn(f) => dst.copy_from_slice(&functions.table[f].to_le_bytes()),
            Event { pos, input, value } => {
                dst[..4].copy_from_slice(&pos.to_le_bytes());
                dst[4..8].copy_from_slice(&input.to_le_bytes());
                if m.values.ty(*value) != Types::UNIT {
                    let offset = m.layouts().payload_offset(m, ty);
                    self.write(m, &mut dst[offset as usize..], *value, functions);
                }
            }
        }
    }

    pub(super) fn offset(&self, m: &Module, ty: CTy, i: u32) -> u32 {
        match m.tys.kind(ty) {
            TyKind::Tuple(ts) => self.tuples[ty.index()].get_or_init(|| m.layouts().record_offsets(ts))[i as usize],
            TyKind::Struct(id) | TyKind::Ref(id) => m.layouts().offsets[id.0 as usize][i as usize],
            TyKind::Array(t, _) => i * size_align(m, *t).0,
            _ => unreachable!(),
        }
    }
}

#[derive(Default)]
pub(super) struct Frame {
    pub size: u32,
    pub locals: Vec<Option<u32>>,
    pub parts: Vec<(LocalId, u32, CTy)>,
    pub split: Vec<(LocalId, u32, u32, CTy)>,
    /// The locals the body declares, its parameters and its result (R-666):
    /// no other has storage.
    pub declared: Vec<bool>,
    // Non-place operands of projections and calls. The two walks borrow the same Core tree.
    pub temps: HashMap<*const Expr, u32>,
}

pub(super) fn constant_index(m: &Module, i: &Expr) -> Option<u32> {
    match i.kind {
        ExprKind::Lit(Lit::Int(n)) => Some(n as u32),
        ExprKind::Const(c) => match m.const_u32(c) {
            Some(Ok(n)) => Some(n),
            _ => None,
        },
        _ => None,
    }
}

struct Addresses {
    marked: Vec<bool>,
    aliases: Vec<(LocalId, LocalId)>,
}

impl Addresses {
    fn place(&mut self, m: &Module, p: &Place) {
        match p {
            Place::Local(_) => {}
            Place::Field(b, _) | Place::Payload(b, ..) => self.place(m, b),
            Place::Index(b, i, ..) if constant_index(m, i).is_some() => self.place(m, b),
            Place::Index(..) | Place::Pick { .. } => self.marked[p.root().0 as usize] = true,
        }
    }

    fn take(&mut self, e: &Expr) {
        match &e.kind {
            ExprKind::Local(l) => self.marked[l.0 as usize] = true,
            ExprKind::Move(p) => self.marked[p.root().0 as usize] = true,
            ExprKind::Field { base, .. } | ExprKind::Index { base, .. } | ExprKind::Payload { base, .. } => {
                self.take(base)
            }
            _ => {}
        }
    }

    fn propagate(&mut self) {
        loop {
            let mut changed = false;
            for &(l, r) in self.aliases.iter().rev() {
                if self.marked[l.0 as usize] && !self.marked[r.0 as usize] {
                    self.marked[r.0 as usize] = true;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
    }
}

// A discarded sret call still needs a destination. Propagate the destination
// through blocks and literals, except into the element of a zero-length repeat.
fn operands(
    m: &Module,
    c: walk::Child,
    dest: bool,
    functions: &function::Values,
    operand: &mut dyn FnMut(&Expr, Passing),
    addr: &mut Addresses,
) {
    use walk::{Child, Eval, Role};
    match c {
        Child::Expr(_, Eval::Observed, _) => {}
        Child::Expr(e, _, _) => {
            match &e.kind {
                ExprKind::Closure { fn_, caps } => {
                    operand(e, Passing::Address);
                    for (c, ty) in caps.iter().zip(function::environment(m, m.fn_(*fn_))) {
                        if ty != c.ty {
                            addr.take(c);
                        }
                    }
                }
                ExprKind::SpanOf(x) => addr.take(x),
                ExprKind::Build { .. } if regs::leaves(m, e.ty).is_some() => operand(e, Passing::Address),
                ExprKind::Index { base, index, .. }
                    if m.tys.is_aggregate(base.ty) && constant_index(m, index).is_none() =>
                {
                    addr.take(base)
                }
                ExprKind::Call { callee, args } => {
                    let a = functions.callee(callee);
                    if a.sret.is_some() && (!dest || regs::leaves(m, e.ty).is_some()) {
                        operand(e, Passing::Address);
                    }
                    for (arg, how) in a.arguments(args) {
                        if matches!(how, Passing::Address) {
                            addr.take(arg);
                        }
                        operand(arg, how);
                    }
                }
                ExprKind::Prim { prim: Prim::Fill, args } if m.tys.is_aggregate(args[1].expr.ty) => {
                    operand(&args[1].expr, Passing::Address)
                }
                ExprKind::Switch { scrutinee, .. } => operand(scrutinee, Passing::Address),
                _ => {}
            }
            let dest = dest && !matches!(e.kind, ExprKind::Repeat { n: 0, .. });
            walk::expr_children(e, &mut |x| {
                if let Child::Expr(base, _, Role::Base) = x {
                    if matches!(m.tys.kind(base.ty), TyKind::Ref(_)) {
                        addr.take(base);
                    }
                    operand(base, Passing::Address);
                }
                let direct = !matches!(x, Child::Block(..) | Child::Expr(_, _, Role::Dest)) || dest;
                operands(m, x, direct, functions, operand, addr);
            });
        }
        Child::Place(p, role) => {
            if matches!(role, walk::PlaceRole::RefOf) {
                addr.marked[p.root().0 as usize] = true;
            }
            addr.place(m, p);
            walk::place_children(p, role, &mut |x| operands(m, x, true, functions, operand, addr));
        }
        Child::Block(b, ..) => {
            for s in &b.stmts {
                let direct = match s.kind {
                    StmtKind::Expr(_) => false,
                    StmtKind::If(..) | StmtKind::Leave(_) => dest,
                    _ => true,
                };
                if let StmtKind::Alias(l, p) = &s.kind {
                    addr.aliases.push((*l, p.root()));
                }
                walk::stmt_children(s, &mut |x| operands(m, x, direct, functions, operand, addr));
            }
            if let Some(v) = &b.value {
                operands(m, Child::Expr(v, Eval::Always, Role::Dest), dest, functions, operand, addr);
            }
        }
    }
}

impl Frame {
    pub fn new(m: &Module, f: &FnDef, abi: &Abi, functions: &function::Values) -> Self {
        let mut addr = Addresses { marked: vec![false; f.locals.len()], aliases: vec![] };
        let mut temps = vec![];
        let mut envs = vec![];
        let mut operand = |e: &Expr, how: Passing| {
            if matches!(how, Passing::Value) {
                return;
            }
            if matches!(how, Passing::Copy) {
                // The callee receives the address of its own copy.
                temps.push((std::ptr::from_ref(e), e.ty));
            } else if let ExprKind::Closure { fn_, .. } = e.kind {
                let fields = function::environment(m, m.fn_(fn_));
                envs.push((std::ptr::from_ref(e), target::record_extent(m, &fields).0));
            } else if !is_place(e) {
                temps.push((std::ptr::from_ref(e), e.ty));
            }
        };
        if let Some(body) = &f.body {
            operands(
                m,
                walk::Child::Block(body, walk::Scope::Opens, walk::Eval::Always),
                true,
                functions,
                &mut operand,
                &mut addr,
            );
        }
        for h in &f.homes {
            if homes::binds(m, f, h) {
                addr.place(m, &h.at);
            }
        }
        addr.propagate();
        let mut declared = vec![false; f.locals.len()];
        for l in f.params.iter().map(|p| p.local).chain(f.result_local()) {
            declared[l.0 as usize] = true;
        }
        if let Some(body) = &f.body {
            walk::built_decls(body, &mut |d| {
                if let walk::Met::Decl(_, l) = d {
                    declared[l.0 as usize] = true;
                }
            });
        }
        // A dynamic index into a Span uses its data pointer, not the address of the Span.
        let mut held: Vec<_> = f
            .locals
            .iter()
            .zip(&addr.marked)
            .zip(&declared)
            .map(|((l, &marked), &declared)| {
                let address = marked && !matches!(m.tys.kind(l.ty), TyKind::Span(_));
                declared && l.kind.holds_value() && (address || homes::uses_home(m, l.ty))
            })
            .collect();
        // Exclude only parameters that already have storage. Even a
        // by-value unit (no register) can need an address for inout.
        let (params, captures) = f.env_split().unwrap();
        for (p, loc) in params.iter().zip(&abi.params) {
            held[p.local.0 as usize] &= !matches!(loc, Some(Loc::Mem(..)));
        }
        for p in captures {
            held[p.local.0 as usize] = false;
        }
        if let Some(l) = f.result_local() {
            held[l.0 as usize] &= abi.sret.is_none();
        }
        // The operand walk can mark a home as address-taken. Only tuple
        // fields without a home still need their own slots.
        let mut fields = vec![];
        let mut parts = vec![];
        for group in f.homes.chunk_by(|a, b| a.local == b.local) {
            let id = group[0].local;
            if !group.iter().any(|h| homes::binds(m, f, h)) {
                continue;
            }
            held[id.0 as usize] = false;
            if group[0].part.is_some() {
                let TyKind::Tuple(ts) = m.tys.kind(f.locals[id.0 as usize].ty) else { unreachable!() };
                for (k, &ty) in ts.iter().enumerate() {
                    let k = k as u32;
                    if !group.binary_search_by_key(&Some(k), |h| h.part).is_ok_and(|i| homes::binds(m, f, &group[i])) {
                        if !addr.marked[id.0 as usize] && regs::leaves(m, ty).is_some() {
                            parts.push((id, k, ty));
                        } else {
                            fields.push((id, k, ty));
                        }
                    }
                }
            }
        }
        let mut ts: Vec<_> = f.locals.iter().zip(&held).filter_map(|(l, &h)| h.then_some(l.ty)).collect();
        ts.extend(fields.iter().map(|x| x.2));
        ts.extend(temps.iter().map(|x| x.1));
        let mut size = target::record_extent(m, &ts).0;
        let mut offsets = m.layouts().record_offsets(&ts).into_iter();
        let locals = held.into_iter().map(|h| h.then(|| offsets.next().unwrap())).collect();
        let split = fields.into_iter().map(|(id, k, ty)| (id, k, offsets.next().unwrap(), ty)).collect();
        let mut temps: HashMap<_, _> = temps.into_iter().map(|x| x.0).zip(offsets).collect();
        for (e, n) in envs {
            temps.insert(e, size);
            size = address(u64::from(size) + u64::from(n), f.span);
        }
        Self { size, locals, parts, split, declared, temps }
    }
}

impl Body<'_> {
    pub(super) fn enter(&mut self, at: Span) {
        let size = self.frame.size;
        if size != 0 {
            self.put([GlobalGet(SP), I32Const((size + RESERVED) as i32), I32LtU]);
            self.check(Check::Stack, at);
            self.put([GlobalGet(SP), I32Const(size as i32), I32Sub, LocalTee(self.fp.0), GlobalSet(SP)]);
        }
    }

    pub(super) fn leave(&mut self) {
        if self.frame.size != 0 {
            self.put([self.fp.load(), I32Const(self.frame.size as i32), I32Add, GlobalSet(SP)]);
        }
    }
}
