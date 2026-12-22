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
    const {api, flows, size, flow} = instantiate(bytes);
    const metadata = c => flows.find(f => f.flow === c.flow);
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
    for (const call of calls) {
        page.fill(pattern);
        if (call.steps) {
            flow(call, metadata(call), out, pattern, begin, finish);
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
