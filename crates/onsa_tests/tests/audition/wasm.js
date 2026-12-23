// The WASM caller of tests/audition.rs (M7-01 U4), one Node process. The input on stdin:
// [{id, name, wasm: [bytes]}]. It calls each module as §14.4 says (memory of the caller, the C ABI)
// and prints the lines of the C caller, then `<case> exports <names>`.
const cases = JSON.parse(require('fs').readFileSync(0, 'utf8'));
const out = [];
const hex = (w) => w.toString(16).padStart(8, '0');

function open(c) {
  const module = new WebAssembly.Module(new Uint8Array(c.wasm));
  const [section] = WebAssembly.Module.customSections(module, 'onsa');
  const flow = JSON.parse(new TextDecoder().decode(section)).flows.find((f) => f.name === c.name);
  const w = new WebAssembly.Instance(module).exports;
  if (!(flow.size < 32768)) throw new Error(c.id + ': size ' + flow.size);
  const base = w.memory.grow(2) * 65536;
  const at = {
    state: base, params: base + 32768, cfg: base + 33024, events: base + 34000,
    list: base + 36000, data: base + 36016, input: base + 40000,
    a: base + 50000, b: base + 60000, outs: base + 70000,
  };
  const u32 = () => new Uint32Array(w.memory.buffer);
  const view = () => new DataView(w.memory.buffer);
  const fn = (s) => w[c.name + '_' + s];
  const put = (p, values) => values.forEach((v, i) => view().setUint32(p + 4 * i, v, true));
  const floats = (p, values) => values.forEach((v, i) => view().setFloat32(p + 4 * i, v, true));
  const words = (p, n) => Array.from({ length: n }, (_, i) => view().getUint32(p + 4 * i, true));
  const line = (status, values) => out.push([c.id, status, ...values].join(' '));
  return { w, at, u32, view, fn, put, floats, words, line };
}

const bits = (x) => new Uint32Array(new Float32Array([x]).buffer)[0];

// The events of an output, `len` of them from the list of §14.2.
function emitted(m, status) {
  const len = m.view().getUint32(m.at.list + 8, true);
  const found = [];
  for (let i = 0; i < len && i < 8; i++) {
    found.push(m.view().getUint32(m.at.data + 8 * i, true) + ':' + hex(m.view().getUint32(m.at.data + 8 * i + 4, true)));
  }
  m.line(status, found);
}
const list = (m) => m.put(m.at.list, [m.at.data, 8, 99]);

const run = {
  knob(m) {
    const { at } = m;
    m.line(m.fn('init')(at.state, 0, 48000), []);
    const call = (params, x) => {
      m.floats(at.input, x);
      m.floats(at.a, x.map(() => -1));
      const status = m.fn('process')(at.state, params, at.input, at.a, x.length);
      m.line(status, m.words(at.a, x.length).map(hex));
    };
    m.put(at.params, [bits(0.5), 0, 3]);
    call(at.params, [1, 2]);
    call(0, [4, -2]);
    m.put(at.params, [bits(2), 1, 1]);
    call(at.params, [1, 0.25]);
    call(0, [8]);
  },
  det(m) {
    const { at } = m;
    m.line(m.fn('init')(at.state, 0, 48000), []);
    m.put(at.params, [bits(2)]);
    list(m);
    m.floats(at.input, [0, 1, 0, 3]);
    emitted(m, m.fn('process')(at.state, at.params, at.input, at.list, 4));
    m.floats(at.input, [5, 0]);
    emitted(m, m.fn('process')(at.state, 0, at.input, at.list, 2));
  },
  tick(m) {
    const { at } = m;
    m.line(m.fn('init')(at.state, 0, 48000), []);
    m.put(at.params, [7]);
    list(m);
    emitted(m, m.fn('process')(at.state, at.params, at.list, 8));
    emitted(m, m.fn('process')(at.state, 0, at.list, 3));
    m.put(at.params, [9]);
    emitted(m, m.fn('process')(at.state, at.params, at.list, 3));
  },
  acc(m) {
    const { at } = m;
    m.floats(at.cfg, [10]);
    m.line(m.fn('init')(at.state, 0, at.cfg, 48000), []);
    // {pos, input, v}: `add` is input 0 and `bump` (no value) input 1.
    const call = (events, x) => {
      events.forEach(([pos, input, v], i) => m.put(at.events + 12 * i, [pos, input, v === null ? 0 : bits(v)]));
      m.floats(at.input, x);
      m.put(at.outs, [at.a, at.b]);
      const status = m.fn('process')(at.state, events.length ? at.events : 0, events.length, at.input, at.outs, x.length);
      m.line(status, [...m.words(at.a, x.length), ...m.words(at.b, x.length)].map(hex));
    };
    call([[1, 0, 0.5], [1, 1, null], [3, 0, 0.25]], [1, 2, 3, 4]);
    call([], [5, 6]);
    m.fn('reset')(at.state);
    call([[0, 1, null]], [1, 1]);
  },
  lp_: (m) => floatFlow(m, [1, 1, 1]),
  x: (m) => floatFlow(m, [2, -1, 4]),
  solo: (m) => floatFlow(m, [1, 2]),
  tiny: (m) => floatFlow(m, [2 ** -126, 0, 0]),
  boom(m) {
    const { at, w } = m;
    m.line(m.fn('init')(at.state, 0, 48000), []);
    const call = (x) => {
      m.put(at.input, x);
      m.put(at.a, x.map(() => 77));
      const status = m.fn('process')(at.state, at.input, at.a, x.length);
      m.line(status, m.words(at.a, x.length).map(hex));
    };
    call([1, 2]);
    call([4, 0, 5]);
    const msg = w.onsa_panic_msg.value;
    const said = msg !== 0 && new Uint8Array(w.memory.buffer)[msg] !== 0;
    out.push(['boom', 'panic', w.onsa_panic_line.value, said ? 1 : 0].join(' '));
    call([1]);
    m.fn('reset')(at.state);
    call([1, 1]);
  },
};

function floatFlow(m, x) {
  const { at } = m;
  m.line(m.fn('init')(at.state, 0, 48000), []);
  m.floats(at.input, x);
  const status = m.fn('process')(at.state, at.input, at.a, x.length);
  m.line(status, m.words(at.a, x.length).map(hex));
}

for (const c of cases) {
  const m = open(c);
  run[c.id](m);
  out.push([c.id, 'exports', ...Object.keys(m.w).sort()].join(' '));
}
process.stdout.write(out.join('\n') + '\n');
