// One batch in registry order. Each output record is the status, message index and the
// exact bytes written by the public function. A WASM trap fails the test.
const [bytes, widened, calls] = JSON.parse(require('node:fs').readFileSync(0, 'utf8'));
function load(bytes) {
    const api = new WebAssembly.Instance(new WebAssembly.Module(Uint8Array.from(bytes))).exports;
    const out = api.memory.grow(1) * 65536;
    return {api, out, page: Buffer.from(api.memory.buffer, out)};
}
const {api, out, page} = load(bytes);
const full = load(widened);
const records = Buffer.alloc(calls.reduce((n, [, , size, rows]) => n + (5 + size) * rows.length, 0));
const bits = Buffer.alloc(8);
function argument([wide, float], a) {
    const value = wide ? BigInt(a) : Number(a);
    if (!float) return value;
    if (wide) {
        bits.writeBigUInt64LE(value);
        return bits.readDoubleLE();
    }
    bits.writeUInt32LE(value);
    return bits.readFloatLE();
}
const messages = new Map();
function message(api) {
    const p = api.onsa_panic_msg.value >>> 0;
    const buf = Buffer.from(api.memory.buffer, p);
    const end = buf.indexOf(0);
    if (end < 0) throw Error("missing NUL");
    const msg = buf.toString("utf8", 0, end);
    if (!messages.has(msg)) messages.set(msg, messages.size);
    return messages.get(msg);
}
let pos = 0;
for (const [name, types, size, rows, signed, some] of calls) {
    const fn = api[name];
    const check = full.api[name];
    for (const row of rows) {
        const args = row.map((a, i) => argument(types[i], a));
        // Record 2 for None, 3 for Some(value). Only call _val on Some.
        if (some !== null) {
            page.fill(0xa5, 0, 2);
            const status = api[some](...args, out);
            if (status !== 0 || page[1] !== 0xa5 || page[0] > 1) throw Error(some + ": invalid result");
            if (!page[0]) {
                records[pos] = 2;
                pos += 5 + size;
                continue;
            }
        }
        page.fill(0xa5, 0, size + 1);
        api.onsa_panic_msg.value = 0;
        const status = fn(...args, out);
        if (page[size] !== 0xa5 || (status !== 0 && status !== 1)) throw Error(name + ": invalid boundary");
        records[pos++] = some !== null && status === 0 ? 3 : status;
        const index = status ? message(api) : 0;
        pos = records.writeInt32LE(index, pos);
        page.copy(records, pos, 0, size);
        pos += size;
        if (signed !== null) {
            full.api.onsa_panic_msg.value = 0;
            const s = check(...args, full.out);
            if (s !== status || (s && message(full.api) !== index)) throw Error(name + ": inconsistent panic");
            if (s === 0) {
                const value = full.page.readInt32LE();
                const narrow = signed ? page.readIntLE(0, size) : page.readUIntLE(0, size);
                if (value !== narrow) throw Error(name + "(" + row + "): out of range: " + value);
            }
        }
    }
}
process.stdout.write(JSON.stringify([...messages.keys()]) + "\n");
process.stdout.write(records);
