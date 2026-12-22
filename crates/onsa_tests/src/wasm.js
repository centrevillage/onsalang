// One Node process for the batch. WebAssembly.Module validates each binary.
// A trap, including a RuntimeError in a step expecting panic, fails the run.
const binary = typeof conformance === "function";
const batch = binary ? conformance() : JSON.parse(require('node:fs').readFileSync(0, 'utf8'));
function argument(a) {
    if (Array.isArray(a)) {
        const bits = Buffer.from(a);
        return a.length === 4 ? bits.readFloatLE() : bits.readDoubleLE();
    }
    return typeof a === "string" ? BigInt(a) : a;
}
const records = [];
for (let {bytes, calls, pattern, expand} of batch) {
    const module = new WebAssembly.Module(Uint8Array.from(bytes));
    const api = new WebAssembly.Instance(module).exports;
    const sections = WebAssembly.Module.customSections(module, "onsa");
    if (sections.length !== 1) throw Error("expected one onsa section");
    const {flows} = JSON.parse(new TextDecoder("utf-8", {fatal:true}).decode(sections[0]));
    const metadata = c => flows.find(f => f.flow === c.flow);
    const sizes = {Bool:1, U8:1, I8:1, U16:2, I16:2, U32:4, I32:4, F32:4, Char:4,
        U64:8, I64:8, F64:8, "std.midi.Message":4, "std.transport.Event":4};
    function size(ty) {
        if (!sizes[ty]) throw Error("unknown scalar " + ty);
        return sizes[ty];
    }
    if (expand) calls = calls.flatMap(c => expand(c, metadata(c), size));
    const need = Math.max(0, ...calls.filter(c => c.steps).map(c => {
        const f = metadata(c);
        return f.size + f.bulk_size + c.data.length + (c.outputBytes || 0) + Math.max(...c.steps.map(s =>
            (s.region || 0) + (s.events?.length || 0) * (f.events?.size || 0) + (s.cap || 0) * (f.events_out?.size || 0)));
    }));
    const out = api.memory.grow(1 + Math.ceil(need / 65536)) * 65536;
    const page = new Uint8Array(api.memory.buffer, out);
    const top = api.$sp ? api.$sp.value >>> 0 : 16;
    const stack = new Uint8Array(api.memory.buffer, 16, top - 16);
    const data = Buffer.from(api.memory.buffer, top, out - top);
    const original = Buffer.from(data);
    function begin() {
        stack.fill(pattern);
        api.onsa_panic_msg.value = api.onsa_panic_file.value = api.onsa_panic_line.value = 0;
    }
    function finish(name, status, result, capture) {
        if (api.$sp && (api.$sp.value >>> 0) !== top) throw Error(name + ": stack not restored");
        if (!data.equals(original)) throw Error(name + ": changed constant data");
        const msg = Buffer.from(api.memory.buffer, api.onsa_panic_msg.value >>> 0);
        const end = msg.indexOf(0);
        if (end < 0) throw Error(name + ": missing NUL");
        const message = msg.toString("utf8", 0, end);
        if (capture) capture(status, result, message);
        else records.push([status, result, message, api.onsa_panic_line.value]);
    }
    function flow(c) {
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
        const f = metadata(c);
        function fields(layout) {
            if (!layout) return 0;
            const p = alloc(layout.size);
            for (const {offset, ty} of layout.fields) read(p + offset, size(ty));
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
                        const {ty} = e.inputs[index];
                        if (ty !== "()") read(p + e.value, size(ty));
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
                    if (e.ty !== "()") result.push(mem.subarray(p + e.value, p + e.value + size(e.ty)));
                }
            }
            finish(name, s.reset ? 0 : status, c.capture ? result : [...Buffer.concat(result)], c.capture);
            if (c.capture && status) return;
        }
        if (pos !== input.length) throw Error("unused host input");
    }
    for (const call of calls) {
        page.fill(pattern);
        if (call.steps) {
            flow(call);
            continue;
        }
        const {name,args,size} = call;
        begin();
        if (size) args.push(out);
        let offset = 16;
        const values = args.flatMap(a => {
            if (!a.bytes) return [argument(a)];
            const addr = out + offset;
            page.set(a.bytes, offset);
            offset += Math.ceil(a.bytes.length / 8) * 8;
            return [addr, a.len];
        });
        const status = api[name](...values);
        if (page[size] !== pattern) throw Error(name + ": wrote beyond result");
        finish(name, status, [...page.subarray(0, size)]);
    }
}
if (!binary) process.stdout.write(JSON.stringify(records));
