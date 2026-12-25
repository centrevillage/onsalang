//! Function values. Table slots and indirect signatures are numbered in
//! Core order. Only functions used as values need a slot.
use super::*;
use Ins::*;

// Constants have already been evaluated. Skip the interpreter-only
// operands of panic, just as the frame and instruction walks do.
pub(super) fn walk(m: &Module, reached: &Reach, visit: &mut dyn FnMut(&Expr)) {
    for &id in &reached.fns {
        if let Some(b) = &m.fn_(id).body {
            walk::built_block(b, visit);
        }
    }
}

#[derive(Default)]
pub(super) struct Values {
    pub calls: BTreeMap<FnId, Abi>,
    pub table: BTreeMap<FnId, i32>,
    indirect: HashMap<CTy, Abi>,
}

impl Values {
    pub fn collect(&mut self, m: &Module, reached: &Reach, out: &mut Sections) -> Result {
        let table = &mut self.table;
        let mut signatures = vec![];
        walk(m, reached, &mut |e| match &e.kind {
            ExprKind::FnRef(id) | ExprKind::Closure { fn_: id, .. } => {
                table.insert(*id, 0);
            }
            ExprKind::Call { callee: Callee::Value(x), .. } => signatures.push((x.ty, x.span)),
            _ => {}
        });
        let mut seen = Default::default();
        for &id in &reached.consts {
            if m.const_(id).skipped() {
                continue;
            }
            let value = m.const_value(id).ok_or_else(|| (m.const_(id).span, "Const".into()))?;
            for f in m.values.fns(value, &mut seen) {
                table.insert(f, 0);
            }
        }
        for (i, slot) in table.values_mut().enumerate() {
            *slot = i as i32 + 1;
        }
        let indirect = &mut self.indirect;
        for (ty, at) in signatures {
            if indirect.contains_key(&ty) {
                continue;
            }
            let (sig, closure) = match m.tys.kind(ty) {
                TyKind::FnPtr(s) => (s, false),
                TyKind::Closure(s) => (s, true),
                _ => unreachable!(),
            };
            let mut signature = |env| -> Result<Abi> {
                let params = sig.params.iter().map(|&(md, t)| (m.passes(md, t), t));
                let a = abi(m, params, sig.ret, at, out.types.len(), env, false)?;
                out.function_type(&a.types, &a.ret);
                Ok(a)
            };
            indirect.insert(ty, signature(false)?);
            if closure {
                signature(true)?;
            }
        }
        Ok(())
    }

    pub fn callee(&self, callee: &Callee) -> &Abi {
        match callee {
            Callee::Fn(id) => &self.calls[id],
            Callee::Value(x) => &self.indirect[&x.ty],
        }
    }

    pub fn sections(&self) -> (w::TableSection, w::ElementSection) {
        let mut tables = w::TableSection::new();
        let mut elements = w::ElementSection::new();
        if !self.table.is_empty() || !self.indirect.is_empty() {
            let entries: Vec<_> = self.table.keys().map(|id| self.calls[id].index).collect();
            tables.table(w::TableType {
                element_type: w::RefType::FUNCREF,
                table64: false,
                minimum: entries.len() as u64 + 1,
                maximum: None,
                shared: false,
            });
            elements.active(None, &w::ConstExpr::i32_const(1), w::Elements::Functions(entries.into()));
        }
        (tables, elements)
    }
}

// V-32: the trailing parameters of a capturing function are borrowed.
// Keep borrowed aggregates by address in the environment.
pub(super) fn environment(m: &Module, f: &FnDef) -> Vec<CTy> {
    f.env_split().unwrap().1.iter().map(|p| if p.mode.by_address(&m.tys, p.ty) { Types::U32 } else { p.ty }).collect()
}

impl Body<'_> {
    pub(super) fn closure(&mut self, id: FnId, caps: &[Expr], e: &Expr) -> Result {
        let m = self.cx.m;
        let fields = environment(m, m.fn_(id));
        let base = self.frame.temps[&std::ptr::from_ref(e)];
        for ((x, off), ty) in caps.iter().zip(m.layouts().record_offsets(&fields)).zip(fields) {
            let dst = Loc::Mem(self.fp, base + off, ty);
            if ty == x.ty {
                self.build(Some(dst), x)?;
            } else {
                let l = self.location(x)?;
                self.put([self.fp.load()]);
                self.address(l, x.span);
                self.put([place::store(m, ty, base + off)]);
            }
        }
        self.put([I32Const(self.cx.values.table[&id])]);
        self.address(Loc::Mem(self.fp, base, e.ty), e.span);
        Ok(())
    }

    pub(super) fn captures(&mut self, f: &FnDef, abi: &Abi) {
        if f.env == 0 {
            return;
        }
        let env = Reg(abi.types.len() as u32 - 1);
        let fields = environment(self.cx.m, f);
        for ((p, off), ty) in
            f.env_split().unwrap().1.iter().zip(self.cx.m.layouts().record_offsets(&fields)).zip(fields)
        {
            let field = Loc::Mem(env, off, ty);
            let loc = if ty == p.ty {
                field
            } else {
                let ptr = Reg::allocate(&mut self.types, I32);
                self.load(field);
                self.put([ptr.store()]);
                Loc::Mem(ptr, 0, p.ty)
            };
            self.locals[p.local.0 as usize] = Some(loc);
        }
    }

    pub(super) fn indirect(&mut self, l: Loc, plain: u32) {
        let call = |type_index| CallIndirect { type_index, table_index: 0 };
        match l {
            Loc::Local(slot) => self.put([slot.load(), call(plain)]),
            Loc::Pair(slot, env, _) => {
                // The typed if takes the arguments already on the stack.
                // The signature with the environment follows the plain one.
                self.put([env.load()]);
                self.open(If(w::BlockType::FunctionType(plain)), Label::Other);
                self.put([env.load(), slot.load(), call(plain + 1), Else, slot.load(), call(plain)]);
                self.end();
            }
            _ => unreachable!(),
        }
    }
}
