// Shared by onsa test and the ABI and conformance tests. Read layouts from §14.4.
function leaves(field) {
    return field.leaves ?? (field.ty === "()" ? [] : [[0, field.ty]]);
}

function instantiate(bytes) {
    const module = new WebAssembly.Module(bytes instanceof Uint8Array ? bytes : Uint8Array.from(bytes));
    const api = new WebAssembly.Instance(module).exports;
    const sections = WebAssembly.Module.customSections(module, "onsa");
    if (sections.length !== 1) throw Error("expected one onsa section");
    const {flows} = JSON.parse(new TextDecoder("utf-8", {fatal:true}).decode(sections[0]));
    const sizes = {Bool:1, U8:1, I8:1, U16:2, I16:2, U32:4, I32:4, F32:4, Char:4,
        U64:8, I64:8, F64:8, "std.midi.Message":4, "std.transport.Event":4};
    function size(ty) {
        if (ty === "()") return 0;
        if (!sizes[ty]) throw Error("unknown scalar " + ty);
        return sizes[ty];
    }
    function flow(c, f, out, pattern, begin, finish) {
        const mem = Buffer.from(api.memory.buffer);
        const input = Buffer.isBuffer(c.data) ? c.data : Buffer.from(c.data);
        let pos = 0, next = out;
        function alloc(size) {
            const p = next;
            next += Math.ceil(Math.max(size, 1) / 8) * 8;
            if (next > mem.length) throw Error("short host memory");
            return p;
        }
        function read(p, n) {
            if (input.copy(mem, p, pos, pos + n) !== n) throw Error("short host input");
            pos += n;
        }
        function fields(layout) {
            if (!layout) return 0;
            const p = alloc(layout.size);
            for (const field of layout.fields)
                for (const [off, ty] of leaves(field)) read(p + field.offset + off, size(ty));
            return p;
        }
        const state = alloc(f.size), bulk = alloc(f.bulk_size), scratch = next;
        for (const s of c.steps) {
            next = scratch;
            mem.fill(pattern, scratch);
            begin();
            const args = {s:state}, result = [];
            const op = s.init ? "init" : s.reset ? "reset" : "process";
            const name = f.name + "_" + op;
            if (s.init) {
                args.bulk = s.null ? 0 : bulk;
                args.cfg = fields(f.config);
                args.sample_rate = input.readFloatLE(pos);
                pos += 4;
            } else if (!s.reset) {
                args.frames = s.frames;
                args.params = s.params ? fields(f.params) : 0;
                if (f.events) {
                    const e = f.events;
                    args.events_len = s.events.length;
                    args.events = alloc(e.size * args.events_len);
                    s.events.forEach(([frame, port], i) => {
                        const p = args.events + i * e.size;
                        const index = e.inputs.findIndex(x => x.name === port);
                        mem.writeUInt32LE(frame, p);
                        mem.writeUInt32LE(index, p + 4);
                        for (const [off, ty] of leaves(e.inputs[index])) read(p + e.value + off, size(ty));
                    });
                }
                const region = alloc(s.region);
                function buffers(sig, {place}) {
                    return Array.from({length:sig.channels ?? 1}, (_, k) =>
                        place ? region + place[k] : alloc(size(sig.ty) * s.frames));
                }
                const ins = s.input.map((x,i) => buffers(f.input.signals[i],x));
                const outs = s.output.map((x,i) => x.inplace === null ? buffers(f.output.signals[i],x) : ins[x.inplace]);
                function signal(groups, layout) {
                    if (!groups.length) return 0;
                    if (!layout.struct && !layout.signals[0].channels) return groups[0][0];
                    const list = groups.flat(), p = alloc(list.length * 4);
                    list.forEach((ptr, i) => mem.writeUInt32LE(ptr, p + i * 4));
                    return p;
                }
                args.input = signal(ins, f.input);
                if (f.events_out) {
                    const e = f.events_out;
                    if (s.cap < e.per_frame * s.frames + s.events.length) throw Error("short capacity");
                    args.output = alloc(12);
                    mem.writeUInt32LE(alloc(e.size * s.cap), args.output);
                    mem.writeUInt32LE(s.cap, args.output + 4);
                    // Leave len dirty, even for zero frames and poisoned calls.
                } else {
                    args.output = signal(outs, f.output);
                }
                // plan::input_bytes writes fills first, including for overlapping buffers.
                s.output.forEach((sig, i) => {
                    for (const p of outs[i]) {
                        const n = size(f.output.signals[i].ty) * s.frames;
                        if (sig.inplace === null && !c.capture) read(p, n);
                        result.push(mem.subarray(p, p + n));
                    }
                });
                ins.forEach((group, i) => group.forEach(p => read(p, size(f.input.signals[i].ty) * s.frames)));
            }
            const status = api[name](...(s.reset ? [state] : f[op].map(k => args[k])));
            if (s.reset && status !== undefined) throw Error(name + ": expected void");
            if (s.init && status === 1 && (mem.subarray(state,state+f.size).some(Boolean)
                || mem.subarray(bulk,bulk+f.bulk_size).some(Boolean))) throw Error(name + ": dirty failed init");
            if (op === "process" && f.events_out) {
                const e = f.events_out;
                const data = mem.readUInt32LE(args.output), len = mem.readUInt32LE(args.output + 8);
                if (len > s.cap || (status && len)) throw Error(name + ": invalid len " + len);
                result.push(mem.subarray(args.output + 8, args.output + 12));
                for (let i = 0; i < len; i++) {
                    const p = data + i * e.size;
                    result.push(mem.subarray(p, p + 4));
                    for (const [off, ty] of leaves(e)) {
                        const start = p + e.value + off;
                        result.push(mem.subarray(start, start + size(ty)));
                    }
                }
            }
            finish(name, s.reset ? 0 : status, c.capture ? result : [...Buffer.concat(result)], c.capture);
            if (c.capture && status) return;
        }
        if (pos !== input.length) throw Error("unused host input");
    }
    return {api, flows, size, flow};
}

// Rust sends wire::request, one completed render at a time.
if (require.main === module) {
    const fs = require("node:fs"), vm = require("node:vm");
    // An empty try_table: this node must know the exception instructions of every .wasm (§14.4).
    if (!WebAssembly.validate(Uint8Array.of(0,97,115,109,1,0,0,0, 1,4,1,96,0,0, 3,2,1,0, 10,8,1,6,0,31,64,0,11,11))) process.exit(78);
    let host;
    try { host = instantiate(fs.readFileSync(process.argv[2])); } catch { process.exit(79); }
    fs.writeSync(1, Buffer.of(1)); // ready
    const {api, flows, size, flow} = host;
    const byIndex = new Map(flows.map(f => [Number(f.name), f]));
    const out = api.memory.buffer.byteLength;
    const context = vm.createContext({});
    const script = new vm.Script("render(index)");
    const timeout = Number(process.argv[3]) * 1000;

    function read(n) {
        const b = Buffer.allocUnsafe(n);
        for (let i = 0; i < n;) {
            const got = fs.readSync(0, b, i, n - i);
            if (!got) throw Error("short request");
            i += got;
        }
        return b;
    }
    const word = () => read(4).readUInt32LE();
    function u32(n) {
        const b = Buffer.alloc(4);
        b.writeUInt32LE(n);
        return b;
    }
    function reply(parts) {
        const payload = Buffer.concat(parts);
        const b = Buffer.concat([u32(payload.length), u32(0), payload, Buffer.alloc(8)]);
        for (let i = 0; i < b.length;) i += fs.writeSync(1, b, i);
    }
    function render(index) {
        const f = byIndex.get(index);
        const cap = f.events_out ? word() : 0;
        // Enum tags travel as u32 on the render wire, regardless of their public width.
        const fields = layout => (layout?.fields ?? []).flatMap(field => leaves(field).map(([, ty]) =>
            field.param?.values ? read(4).subarray(0, size(ty)) : read(size(ty))));
        const cfg = fields(f.config), params = fields(f.params);
        const events = [], values = [];
        for (let n = f.events ? word() : 0; n; n--) {
            const pos = word(), port = f.events.inputs[word()];
            events.push([pos, port.name]);
            for (const [, ty] of leaves(port)) values.push(read(size(ty)));
        }
        const input = f.input?.signals ?? [], output = f.output?.signals ?? [];
        const channels = signals => signals.flatMap(s => Array(s.channels ?? 1).fill(size(s.ty)));
        const samples = channels(input).map(n => {
            const frames = word();
            return {frames, bytes:read(n * frames)};
        });
        const frames = samples.length ? samples[0].frames : word();
        const data = Buffer.concat([...cfg, read(4), ...params, ...values, ...samples.map(x => x.bytes)]);
        const step = {frames, params:true, events, cap, region:0,
            input:input.map(() => ({})), output:output.map(() => ({inplace:null}))};
        const need = f.size + f.bulk_size + (f.config?.size ?? 0) + (f.params?.size ?? 0)
            + data.length + (f.events?.size ?? 0) * events.length
            + (f.events_out?.size ?? 0) * cap + channels(output).reduce((a,b) => a + b * frames, 0)
            + (samples.length + channels(output).length) * 12 + 128;
        const extra = out + need - api.memory.buffer.byteLength;
        if (extra > 0) api.memory.grow(Math.ceil(extra / 65536));
        const mem = Buffer.from(api.memory.buffer);
        mem.fill(0xa5, out);
        function finish(name, status, result) {
            if (status === 1) {
                const text = g => {
                    const p = g.value >>> 0, b = mem.subarray(p, mem.indexOf(0, p));
                    return [u32(b.length), b];
                };
                reply([u32(1), ...text(api.onsa_panic_msg), ...text(api.onsa_panic_file), u32(api.onsa_panic_line.value)]);
                process.exit(75);
            }
            if (status !== 0) throw Error(name + ": unexpected status " + status);
            if (name.endsWith("_process"))
                reply([u32(0), ...(f.events_out ? result : result.flatMap(b => [u32(frames), b]))]);
        }
        flow({data, steps:[{init:true}, step], capture:true}, f, out, 0xa5, () => {}, finish);
    }
    context.render = render;
    for (;;) {
        context.index = word();
        try {
            script.runInContext(context, {timeout});
        } catch (error) {
            if (error.code === "ERR_SCRIPT_EXECUTION_TIMEOUT") process.exit(77);
            throw error;
        }
    }
}
