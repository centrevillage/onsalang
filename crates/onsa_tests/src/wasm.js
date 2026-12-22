// One Node process for the batch. WebAssembly.Module validates each binary.
// A trap, including a RuntimeError in a step expecting panic, fails the run.
const batch = JSON.parse(require('node:fs').readFileSync(0, 'utf8'));
function argument(a) {
    if (Array.isArray(a)) {
        const bits = Buffer.from(a);
        return a.length === 4 ? bits.readFloatLE() : bits.readDoubleLE();
    }
    return typeof a === "string" ? BigInt(a) : a;
}
const records = [];
for (const {bytes, calls, pattern} of batch) {
    const module = new WebAssembly.Module(Uint8Array.from(bytes));
    const api = new WebAssembly.Instance(module).exports;
    const need = Math.max(0, ...calls.filter(c => c.steps).map(c =>
        c.state + c.bulk + c.data.length + Math.max(...c.steps.map(s => s.region || 0))));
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
    function finish(name, status, result) {
        if (api.$sp && (api.$sp.value >>> 0) !== top) throw Error(name + ": stack not restored");
        if (!data.equals(original)) throw Error(name + ": changed constant data");
        const msg = Buffer.from(api.memory.buffer, api.onsa_panic_msg.value >>> 0);
        const end = msg.indexOf(0);
        if (end < 0) throw Error(name + ": missing NUL");
        records.push([status, result, msg.toString("utf8", 0, end), api.onsa_panic_line.value]);
    }
    function flow(c) {
        const mem = Buffer.from(api.memory.buffer);
        const input = Buffer.from(c.data);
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
            const p = alloc(Math.max(...layout.map(([off, n]) => off + n)));
            for (const [off, size] of layout) read(p + off, size);
            return p;
        }
        const state = alloc(c.state), bulk = alloc(c.bulk), scratch = next;
        for (const s of c.steps) {
            next = scratch;
            mem.fill(pattern, scratch);
            begin();
            const args = [state], result = [];
            if (s.init) {
                args.push(s.null ? 0 : bulk);
                if (s.cfg) args.push(fields(s.cfg));
                args.push(input.readFloatLE(pos));
                pos += 4;
            } else if (!s.reset) {
                if (c.hasParams) args.push(fields(s.params));
                const region = alloc(s.region);
                const buffers = sig => Array.from({length:sig.n}, (_, k) =>
                    sig.place ? region + sig.place[k] : alloc(sig.size * s.frames));
                const ins = s.input.map(buffers);
                const outs = s.output.map(sig => sig.inplace === null ? buffers(sig) : ins[sig.inplace]);
                function signal(groups, indirect) {
                    if (!groups.length) return 0;
                    if (!indirect) return groups[0][0];
                    const list = groups.flat(), p = alloc(list.length * 4);
                    list.forEach((ptr, i) => mem.writeUInt32LE(ptr, p + i * 4));
                    return p;
                }
                if (c.ins !== null) args.push(signal(ins, c.ins));
                args.push(signal(outs, c.outs), s.frames);
                // plan::input_bytes writes fills first, including for overlapping buffers.
                s.output.forEach((sig, i) => {
                    for (const p of outs[i]) {
                        const n = sig.size * s.frames;
                        if (sig.inplace === null) read(p, n);
                        result.push(mem.subarray(p, p + n));
                    }
                });
                s.input.forEach((sig, i) => ins[i].forEach(p => read(p, sig.size * s.frames)));
            }
            const status = api[s.name](...args);
            if (s.reset && status !== undefined) throw Error(s.name + ": expected void");
            if (s.init && status === 1 && (mem.subarray(state,state+c.state).some(Boolean)
                || mem.subarray(bulk,bulk+c.bulk).some(Boolean))) throw Error(s.name + ": dirty failed init");
            finish(s.name, s.reset ? 0 : status, [...Buffer.concat(result)]);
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
process.stdout.write(JSON.stringify(records));
