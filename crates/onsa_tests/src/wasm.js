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
    const out = api.memory.grow(1) * 65536;
    const page = new Uint8Array(api.memory.buffer, out);
    const top = api.$sp ? api.$sp.value >>> 0 : 16;
    const stack = new Uint8Array(api.memory.buffer, 16, top - 16);
    const data = Buffer.from(api.memory.buffer, top, out - top);
    const original = Buffer.from(data);
    for (const {name, args, size} of calls) {
        stack.fill(pattern);
        page.fill(pattern);
        api.$msg.value = api.$line.value = 0;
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
        if (api.$sp && (api.$sp.value >>> 0) !== top) throw Error(name + ": stack not restored");
        if (!data.equals(original)) throw Error(name + ": changed constant data");
        if (page[size] !== pattern) throw Error(name + ": wrote beyond result");
        records.push([status, [...page.subarray(0, size)], api.$msg.value, api.$line.value]);
    }
}
process.stdout.write(JSON.stringify(records));
