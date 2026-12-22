const assert = require("node:assert/strict");
for (const {bytes, names, messages, size, bulk, expected} of JSON.parse(require("node:fs").readFileSync(0, "utf8"))) {
    const mod = new WebAssembly.Module(Uint8Array.from(bytes));
    assert.deepEqual(WebAssembly.Module.imports(mod), []);
    const w = new WebAssembly.Instance(mod).exports;
    const sections = WebAssembly.Module.customSections(mod, "onsa");
    assert.equal(sections.length, 1);
    const text = new TextDecoder("utf-8", {fatal:true}).decode(sections[0]);
    const info = JSON.parse(text);
    if (expected) {
        assert.equal(JSON.stringify(info), JSON.stringify(JSON.parse(expected)));
        // Also check compactness and the spelling of numbers in these fixtures.
        assert.equal(text, expected.replace(/"(?:\\.|[^"\\])*"|\s+/g, s => s.startsWith('"') ? s : ""));
        for (const f of info.flows) {
            const index = w[f.name + "_param_index"];
            const params = (f.params?.fields ?? []).filter(p => p.param);
            params.forEach(({param}, i) => assert.equal(index(param.number), i));
            assert.equal(index(0xffffffff), -1);
        }
        continue;
    }
    assert.deepEqual(Object.keys(w).sort(),
        [...names, "memory", "onsa_panic_file", "onsa_panic_msg", "onsa_panic_line"].sort());
    if (!size) {
        if (w.w_id_param_index) assert.equal(w.w_id_param_index(0), -1);
        continue;
    }
    const three = info.flows.find(f => f.name === "w_three");
    assert.deepEqual(three.params.fields.map(f => w.w_three_param_index(f.param.number)), [0, 1, 2]);
    assert.equal(w.w_three_param_index(0xffffffff), -1);
    const a = w.memory.grow(1) * 65536, b = a + 256;
    const mem = Buffer.from(w.memory.buffer);
    mem.fill(0xa5, a);
    const cfg = a + 512, param = cfg + 8, x = param + 8, y = x + 32;
    const init = (s, rate = 11) => w.w_probe_init(s, s + 128, cfg, rate);
    const process = (s, p = 0) => w.w_probe_process(s, p, x, y, 3);
    const read = g => mem.toString("utf8", g.value, mem.indexOf(0, g.value));
    assert.equal(w.onsa_panic_line.value, 0);
    assert.equal(w.w_fault(y), 1);
    assert.equal(read(w.onsa_panic_msg), messages ? "エラー" : "");
    assert.equal(read(w.onsa_panic_file), messages ? "m.onsa" : "");
    assert.ok(w.onsa_panic_line.value > 0);
    mem.writeUInt32LE(0, cfg);
    assert.equal(init(a), 1);
    assert.deepEqual(mem.subarray(a, a + size), Buffer.alloc(size));
    assert.deepEqual(mem.subarray(a + 128, a + 128 + bulk), Buffer.alloc(bulk));
    assert.equal(mem[a + size], 0xa5);
    assert.equal(mem[a + 128 + bulk], 0xa5);
    w.w_probe_reset(a);
    assert.equal(process(a), 1);
    assert.deepEqual(mem.subarray(y, y + 12), Buffer.alloc(12));
    assert.equal(mem[y + 12], 0xa5);
    mem.writeUInt32LE(10, cfg);
    assert.equal(init(a, 2 ** 36), 0);
    assert.equal(w.w_probe_latency(a) >>> 0, 0xffffffff);
    assert.equal(init(a), 0);
    assert.equal(init(b), 0);
    assert.equal(w.w_probe_latency(a), 9);
    assert.equal(w.w_probe_param_index(0x6e0c38ea), 0);
    assert.equal(w.w_probe_param_index(0xffffffff), -1);
    w.w_probe_params_default(param);
    assert.equal(mem.readUInt32LE(param), 3);
    mem.writeUInt32LE(9, param);
    function samples(last) {
        [2, 3, last].forEach((v, i) => mem.writeUInt32LE(v, x + i * 4));
    }
    const output = () => [0, 1, 2].map(i => mem.readUInt32LE(y + i * 4));
    samples(4);
    assert.equal(process(b, param), 0);
    assert.deepEqual(output(), [30, 28, 24]);
    samples(0);
    for (let i = 0; i < 1000; ++i) {
        mem.fill(0xa5, y, y + 12);
        assert.equal(process(a, param), 1);
        assert.deepEqual(output(), [0, 0, 0]);
        assert.equal(mem[y + 12], 0xa5);
        w.w_probe_reset(a);
    }
    const line = w.onsa_panic_line.value;
    assert.ok(line > 0);
    samples(4);
    assert.equal(process(b), 0);
    assert.deepEqual(output(), [28, 27, 24]);
    assert.equal(process(a), 0);
    assert.deepEqual(output(), [24, 22, 18]);
    assert.equal(w.onsa_panic_line.value, line);
    assert.equal(read(w.onsa_panic_msg), messages ? "division by zero" : "");
    assert.equal(read(w.onsa_panic_file), messages ? "m.onsa" : "");
}
