// A small player: runs a flow, takes a new module with the map of the state, goes on. Records what it plays.
registerProcessor('player', class extends AudioWorkletProcessor {
  constructor() { super(); this.rec = []; this.port.onmessage = ({ data: d }) => { if (d.module) { const t = Date.now(); this.swap(d); this.port.postMessage({ swapped: this.rec.length, ms: Date.now() - t }); } else if (d.stop) { this.port.postMessage({ rec: this.rec }); this.done = true; } }; }
  swap({ module, meta, map }) {
    const api = new WebAssembly.Instance(module).exports, mem = api.memory, s = mem.buffer.byteLength; mem.grow(2);
    const p = (s + meta.size + 63) & ~63, o = p + 1024; api[meta.name + '_init'](s, 0, sampleRate);
    const v = new DataView(mem.buffer); for (const f of meta.params.fields) v.setFloat32(p + f.offset, f.param.default, true);
    if (map && this.f) { const a = new Uint8Array(this.f.api.memory.buffer), b = new Uint8Array(mem.buffer), w = new DataView(a.buffer);
      for (const c of map.copies) { if (c.below !== null && w.getUint32(this.f.s + c.from, true) >= c.below) continue; b.set(a.subarray(this.f.s + c.from, this.f.s + c.from + c.size), s + c.to); } }
    this.f = { api, s, p, o, go: api[meta.name + '_process'], out: new Float32Array(mem.buffer, o, 128) };
  }
  process(_, [out]) { if (this.done) return false; const f = this.f; if (f) { f.go(f.s, f.p, f.o, 128); out[0].set(f.out); this.rec.push(f.out.slice()); } return true; }
});
