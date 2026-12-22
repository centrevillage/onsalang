//! Provisional host ABI and panic transport (S-1486, S-1487).
use super::*;
use onsa_core::export::{FnCArg, FnExport};

pub(super) const PANIC: u32 = 0;

pub(super) fn panic_function(out: &mut Sections) {
    out.signature(&[I32, I32], None);
    let mut f = w::Function::new([]);
    for i in 0..2 {
        f.instruction(&Reg(i).load()).instruction(&Ins::GlobalSet(i));
    }
    f.instructions().throw(0).end();
    out.code.function(&f);
}

fn wrapper(out: &mut Sections, cx: &Context, export: &FnExport, a: &Abi, at: Span) -> Result {
    let args = export.c_args();
    let mut types = a.types.clone();
    if a.ret.is_some() {
        types.push(I32);
    }
    limit(at, "parameter", types.len(), MAX_PARAMS);
    out.signature(&types, Some(I32));
    let status = Reg(types.len() as u32);
    let mut f = w::Function::new([(1, I32)]);
    let reset = |f: &mut w::Function| {
        f.instructions().i32_const(cx.memory.top as i32).global_set(memory::SP);
    };
    if cx.memory.stack() {
        reset(&mut f);
    }
    f.instructions().i32_const(1);
    f.instruction(&status.store());
    f.instructions().block(Empty).try_table(Empty, [w::Catch::One { tag: 0, label: 0 }]);
    if let Some(i) = args.iter().position(|arg| *arg == FnCArg::Out) {
        f.instruction(&Reg(i as u32).load());
    }
    for (i, arg) in args.iter().enumerate() {
        match *arg {
            FnCArg::Value(p) => {
                f.instruction(&Reg(i as u32).load());
                for op in int::norm(export.params[p].ty) {
                    f.instruction(op);
                }
            }
            FnCArg::InoutPtr(_) => {
                f.instruction(&Reg(i as u32).load());
            }
            FnCArg::Out => {}
            other => return Err((at, format!("export {other:?}"))),
        }
    }
    f.instructions().call(a.index);
    if let Some(ty) = export.ret {
        f.instruction(&place::store(cx.m, ty, 0));
    }
    f.instructions().i32_const(0);
    f.instruction(&status.store()).instruction(&Ins::End).instruction(&Ins::End);
    if cx.memory.stack() {
        f.instruction(&status.load()).instruction(&Ins::If(Empty));
        reset(&mut f);
        f.instruction(&Ins::End);
    }
    f.instruction(&status.load()).instruction(&Ins::End);
    out.code.function(&f);
    Ok(())
}

pub(super) fn finish(mut out: Sections, cx: &Context<'_>, plan: &ExportPlan) -> Result<Vec<u8>> {
    let mut exports = w::ExportSection::new();
    let mut memory = w::MemorySection::new();
    memory.memory(w::MemoryType {
        minimum: cx.memory.pages,
        maximum: None,
        memory64: false,
        shared: false,
        page_size_log2: None,
    });
    exports.export("memory", w::ExportKind::Memory, 0);
    let mut tags = w::TagSection::new();
    tags.tag(w::TagType { kind: w::TagKind::Exception, func_type_idx: out.types.len() });
    out.types.ty().function([], []);
    let mut globals = w::GlobalSection::new();
    for name in ["$msg", "$line"] {
        exports.export(name, w::ExportKind::Global, globals.len());
        globals.global(w::GlobalType { val_type: I32, mutable: true, shared: false }, &w::ConstExpr::i32_const(0));
    }
    if cx.memory.stack() {
        exports.export("$sp", w::ExportKind::Global, memory::SP);
        globals.global(
            w::GlobalType { val_type: I32, mutable: true, shared: false },
            &w::ConstExpr::i32_const(cx.memory.top as i32),
        );
    }
    for f in &plan.fns {
        if f.symbol == "memory" {
            return Err((cx.m.fn_(f.fn_).span, "export memory".into()));
        }
        exports.export(&f.symbol, w::ExportKind::Func, out.funcs.len());
        wrapper(&mut out, cx, f, &cx.calls[&f.fn_], cx.m.fn_(f.fn_).span)?;
    }
    let mut wasm = w::Module::new();
    wasm.section(&out.types)
        .section(&out.funcs)
        .section(&memory)
        .section(&tags)
        .section(&globals)
        .section(&exports)
        .section(&out.code);
    if !cx.memory.data.is_empty() {
        let mut data = w::DataSection::new();
        data.active(0, &w::ConstExpr::i32_const(cx.memory.top as i32), cx.memory.data.iter().copied());
        wasm.section(&data);
    }
    Ok(wasm.finish())
}
