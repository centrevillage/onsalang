// Same call records as driver.c. Inputs in declaration order, one frame per call.
const cases = JSON.parse(require('fs').readFileSync(0, 'utf8'));
const trace = [];
for (const c of cases) {
  const module = new WebAssembly.Module(new Uint8Array(c.wasm));
  const w = new WebAssembly.Instance(module).exports;
  const base = w.memory.grow(1) * 65536;
  if (c.size > 32000) throw Error(c.id);
  const buf = () => new DataView(w.memory.buffer);
  const word = (p, x) => buf().setUint32(p, x, true);
  const put = (p, x) => typeof x === 'boolean' ? buf().setUint8(p, +x) : buf().setFloat32(p, x, true);
  const write = (p, n) => trace.push(Buffer.from(new Uint8Array(w.memory.buffer, p, n)));
  const call = (name, ...args) => {
    const rc = w['play_f_' + name](base, ...args);
    if (rc !== 0) throw Error(c.id + ' ' + name + ' ' + rc);
    trace.push(Buffer.from([rc]));
  };
  const cfg = base + 32000, params = cfg + 32, events = params + 32, inputs = events + 256;
  const out = inputs + 256, data = out + 16;
  c.cfg.forEach((v, i) => put(cfg + 4*i, v));
  c.params.forEach((v, i) => put(params + 4*i, v));
  call('init', 0, ...(c.cfg.length ? [cfg] : []), 48000);
  for (let i = 0; i < c.frames; ++i) {
    const args = c.params.length ? [params] : [];
    if (c.hasEvents) {
      const es = c.events.filter(e => e.frame === i);
      es.forEach(({value}, k) => {
        // The only port is number zero, and position is always zero.
        if (value !== null) put(events + 12*k + 8, value);
      });
      args.push(events, es.length);
    }
    c.inputs.forEach((xs, k) => {
      const p = inputs + 64 + 4*k;
      word(inputs + 4*k, p);
      put(p, xs[i]);
    });
    if (c.inputs.length) args.push(c.inputs.length === 1 ? inputs + 64 : inputs);
    if (c.emit) {
      word(out, data);
      word(out + 4, 1);
    }
    call('process', ...args, out, 1);
    if (c.emit) {
      const n = buf().getUint32(out + 8, true);
      if (n > 1) throw Error(c.id);
      write(out + 8, 4);
      write(data, 8*n);
    } else write(out, 4);
    write(base, c.size);
    if (c.reset_after === i) w.play_f_reset(base);
  }
}
process.stdout.write(Buffer.concat(trace));
