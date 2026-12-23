//! Host ABI and panic transport (S-1486, S-1487).
use super::*;
use Ins::*;
use onsa_core::export::{FnCArg, FnExport};

pub(super) const PANIC: u32 = 0;

pub(super) fn panic_function(out: &mut Sections) {
    out.signature(&[I32; 3], &[]);
    let mut f = w::Function::new([]);
    for i in 0..3 {
        f.instruction(&Reg(i).load()).instruction(&Ins::GlobalSet(i));
    }
    f.instructions().throw(0).end();
    out.code.function(&f);
}

pub(super) fn publish(
    out: &mut Sections,
    exports: &mut w::ExportSection,
    name: &str,
    params: &[w::ValType],
    ret: &[w::ValType],
    mut code: Body,
) {
    exports.export(name, w::ExportKind::Func, out.funcs.len());
    out.signature(params, ret);
    code.put([End]);
    let mut f = w::Function::new_with_locals_types(code.types.into_iter().skip(params.len()));
    f.raw(code.bytes);
    out.code.function(&f);
}

impl<'a> Body<'a> {
    pub(super) fn entry(cx: &'a Context<'a>, frame: &'a memory::Frame, params: &[w::ValType]) -> Self {
        let mut code = Self::new(cx, frame, params.to_vec());
        code.top();
        code
    }

    fn top(&mut self) {
        if self.cx.memory.stack() {
            self.put([I32Const(self.cx.memory.top as i32), GlobalSet(memory::SP)]);
        }
    }

    // Success returns directly. On a throw, discard all outstanding frames
    // and continue with the entry point's recovery code.
    pub(super) fn guarded(&mut self, at: Span, body: impl FnOnce(&mut Self)) {
        self.open(Block(Empty), Label::Other);
        self.open(TryTable(Empty, vec![w::Catch::One { tag: 0, label: 0 }].into()), Label::Other);
        self.enter(at);
        body(self);
        self.leave();
        self.put([I32Const(0), Return]);
        self.end();
        self.end();
        self.top();
    }

    fn function_args(&mut self, export: &FnExport, a: &Abi) {
        let args = export.c_args();
        if let Some(i) = args.iter().position(|arg| *arg == FnCArg::Out) {
            self.put([Reg(i as u32).load()]);
        }
        for (i, arg) in args.iter().enumerate() {
            if *arg != FnCArg::Out {
                self.put([Reg(i as u32).load()]);
            }
            if let FnCArg::Value(p) = *arg {
                self.normalize(export.params[p].ty);
            }
        }
        self.put([Call(a.index)]);
        if let Some(ty) = export.ret {
            self.put([place::store(self.cx.m, ty, 0)]);
        }
    }
}

pub(super) fn finish(
    mut out: Sections,
    cx: &Context<'_>,
    plan: &ExportPlan,
    frames: &[memory::Frame],
    test: bool,
) -> (Vec<u8>, String) {
    let mut exports = w::ExportSection::new();
    exports.export("memory", w::ExportKind::Memory, 0);
    let mut tags = w::TagSection::new();
    tags.tag(w::TagType { kind: w::TagKind::Exception, func_type_idx: out.types.len() });
    out.types.ty().function([], []);
    let mut globals = w::GlobalSection::new();
    for name in ["onsa_panic_msg", "onsa_panic_file", "onsa_panic_line"] {
        exports.export(name, w::ExportKind::Global, globals.len());
        globals.global(w::GlobalType { val_type: I32, mutable: true, shared: false }, &w::ConstExpr::i32_const(0));
    }
    if cx.memory.stack() {
        if test {
            exports.export("$sp", w::ExportKind::Global, memory::SP);
        }
        globals.global(
            w::GlobalType { val_type: I32, mutable: true, shared: false },
            &w::ConstExpr::i32_const(cx.memory.top as i32),
        );
    }
    for (flow, frame) in plan.flows.iter().zip(frames) {
        flow::publish(&mut out, &mut exports, cx, flow, frame);
    }
    for f in &plan.fns {
        let a = &cx.values.calls[&f.fn_];
        let mut types = a.types.clone();
        if !a.ret.is_empty() {
            types.push(I32);
        }
        let at = cx.m.fn_(f.fn_).span;
        limit(at, "parameter", types.len(), MAX_PARAMS);
        let frame = memory::Frame::default();
        let mut code = Body::entry(cx, &frame, &types);
        code.guarded(at, |b| b.function_args(f, a));
        code.put([I32Const(1)]);
        publish(&mut out, &mut exports, &f.symbol, &types, &[I32], code);
    }
    // Wrappers can also emit checks and append panic strings.
    let mut memory = w::MemorySection::new();
    memory.memory(w::MemoryType {
        minimum: cx.memory.pages(),
        maximum: None,
        memory64: false,
        shared: false,
        page_size_log2: None,
    });
    let mut wasm = w::Module::new();
    let (tables, elements) = cx.values.sections();
    wasm.section(&out.types).section(&out.funcs);
    if !tables.is_empty() {
        wasm.section(&tables);
    }
    wasm.section(&memory).section(&tags).section(&globals).section(&exports);
    if !elements.is_empty() {
        wasm.section(&elements);
    }
    wasm.section(&out.code);
    if !cx.memory.data.borrow().is_empty() {
        let mut data = w::DataSection::new();
        data.active(0, &w::ConstExpr::i32_const(cx.memory.top as i32), cx.memory.data.borrow().iter().copied());
        wasm.section(&data);
    }
    let table = section::json(cx.m, plan, cx.ported);
    wasm.section(&w::CustomSection { name: "onsa".into(), data: table.as_bytes().into() });
    (wasm.finish(), table)
}
