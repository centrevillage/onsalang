// Same trace as driver.c. Copy the snapshots before the next process call.
const assert = require('node:assert/strict');
const cases = JSON.parse(require('fs').readFileSync(0, 'utf8'));
const out = [];

function apply(a, b, map) {
  if (!map || map.from !== a.id || map.to !== b.id) return;
  for (const c of map.copies) {
    const bytes = a.state.subarray(c.old, c.old + c.size);
    if (c.below !== null && bytes.reduceRight((v, x) => v * 256 + x, 0) >= c.below) continue;
    b.state.set(bytes, c.new);
  }
}

function guards() {
  const a = {id: 'A', state: Uint8Array.of(7, 8)}, b = {id: 'B', state: Uint8Array.of(1, 2)};
  const map = {from: 'stale', to: 'B', copies: [0, 1].map(i => ({old: i, new: i, size: 1, below: 8}))};
  apply(a, b, map);
  assert.deepEqual([...b.state], [1, 2]);
  map.from = 'A';
  apply(a, b, map);
  assert.deepEqual([...b.state], [7, 2]);
}

function open({id, wasm}) {
  const mod = new WebAssembly.Module(Uint8Array.from(wasm));
  const [section] = WebAssembly.Module.customSections(mod, 'onsa');
  const [flow] = JSON.parse(new TextDecoder().decode(section)).flows;
  const w = new WebAssembly.Instance(mod).exports;
  const base = w.memory.grow(Math.ceil((flow.size + 100) / 65536)) * 65536;
  const state = new Uint8Array(w.memory.buffer, base, flow.size);
  const x = new Float32Array(w.memory.buffer, base + Math.ceil(flow.size / 4) * 4, 12);
  const y = x.byteOffset + x.byteLength;
  function run(t, n) {
    for (let i = 0; i < n; i++) x[i] = [-1, 1, 3, 3, -1][(t + i) % 5];
    assert.equal(w.play_f_process(base, x.byteOffset, y, n), 0);
    out.push(Buffer.from(state));
    if (n === 1) out.push(Buffer.from(new Uint8Array(w.memory.buffer, y, 4)));
  }
  const init = () => assert.equal(w.play_f_init(base, 0, 48000), 0);
  return {id, state, run, init};
}

guards();
for (const c of cases) {
  const a = open(c.old), b = open(c.new);
  a.init();
  for (let t = 0; t < 12; t++) a.run(t, 1);
  for (const n of [11, 12]) {
    a.init();
    a.run(0, n);
    b.init();
    apply(a, b, c.map);
    out.push(Buffer.from(b.state));
    for (let t = n; t < n + 40; t++) {
      a.run(t, 1);
      b.run(t, 1);
    }
  }
}
process.stdout.write(Buffer.concat(out));
