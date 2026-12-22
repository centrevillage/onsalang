// .wasm を cases.bin の入力で回す。Node・ブラウザ・jsc・gjs で同じものを使う。
//   runCases({json, bin, wasm(file), bl, reps, only, now, print, dump, ms})
(function (g) {
g.runCases = function ({json, bin, wasm, bl, reps, only, now, print, dump, ms = 6, warm = 50, mapName}) {
  const {NS, NP, cases} = json;
  const inst = new Map(), rows = [];
  for (const c of cases) {
    if (only && !only.includes(c.name)) continue;
    // 例ごとに新しいモジュールにすると、前の例の型の情報に影響されない
    const w = new WebAssembly.Instance(wasm(c.file)).exports;
    let top = w.memory.buffer.byteLength;
    const need = c.size + 256 + NS * 4 * 4 + NP * c.psize + 64 + (c.evidx ? 12 * 8 * NP + 4 * (NP + 1) : 0) + 4096;
    w.memory.grow(Math.ceil(need / 65536));
    const mem = new Uint8Array(w.memory.buffer), u32 = new Uint32Array(w.memory.buffer), f32 = new Float32Array(w.memory.buffer);
    const at = n => { top = (top + 63) & ~63; const r = top; top += n; return r; };
    const s = at(c.size), xs = [0, 0], ys = [at(NS * 4), at(NS * 4)];
    for (let k = 0; k < c.ich; k++) { xs[k] = at(NS * 4); mem.set(bin.subarray(c.in[k], c.in[k] + NS * 4), xs[k]); }
    const p = at(NP * c.psize); mem.set(bin.subarray(c.poff, c.poff + NP * c.psize), p);
    let idx = null, ev = 0;
    if (c.evidx) { idx = new Uint32Array(bin.slice(c.evidx, c.evidx + 4 * (NP + 1)).buffer); ev = at(12 * idx[NP]); mem.set(bin.subarray(c.evoff, c.evoff + 12 * idx[NP]), ev); }
    const xt = at(8), yt = at(8);
    const init = w[c.name + "_init"], proc = w[c.name + "_process"], len = Math.floor(NS / bl) * bl, ps = c.psize;
    const stereoIn = c.ich > 1, stereoOut = c.och > 1;
    const call = {
      "s,params,input,output,frames": (b, i) => proc(s, p + b * ps, stereoIn ? xt : xs[0] + i * 4, stereoOut ? yt : ys[0] + i * 4, bl),
      "s,params,output,frames": (b, i) => proc(s, p + b * ps, ys[0] + i * 4, bl),
      "s,input,output,frames": (b, i) => proc(s, xs[0] + i * 4, ys[0] + i * 4, bl),
      "s,params,events,events_len,output,frames": (b, i) => proc(s, p + b * ps, ev + 12 * idx[b], idx[b + 1] - idx[b], ys[0] + i * 4, bl),
      "s,events,events_len,input,output,frames": (b, i) => proc(s, ev + 12 * idx[b], idx[b + 1] - idx[b], xs[0] + i * 4, ys[0] + i * 4, bl),
    }[c.proc.join()];
    const run = passes => {
      mem.fill(0, s, s + c.size);
      if (init(...c.init.map(a => ({s, bulk: 0, sample_rate: 48000})[a]))) throw new Error(c.name + " init");
      let b = 0;
      for (let k = 0; k < passes; k++) for (let i = 0; i + bl <= NS; i += bl) {
        if (stereoIn) { u32[xt >> 2] = xs[0] + i * 4; u32[(xt >> 2) + 1] = xs[1] + i * 4; }
        if (stereoOut) { u32[yt >> 2] = ys[0] + i * 4; u32[(yt >> 2) + 1] = ys[1] + i * 4; }
        if (call(b, i)) throw new Error(c.name + " panic");
        if (++b === NP) b = 0;
      }
    };
    run(1);
    let h = 2166136261;
    for (let ch = 0; ch < c.och; ch++) for (let j = 0, q = ys[ch] >> 2; j < len; j++) h = Math.imul(h ^ u32[q + j], 16777619);
    h = (h >>> 0).toString(16).padStart(8, "0");
    if (dump) dump(c.name, ys.slice(0, c.och).map(y => new Uint8Array(mem.slice(y, y + len * 4))));
    let ts = [0];
    if (reps) {
      let t0 = now(), n = 0, d; do { run(1); n++; } while (now() - t0 < warm);   // 段の上がりを待つ
      t0 = now(); run(1); d = Math.max(now() - t0, .02);
      const passes = Math.min(400, Math.floor(ms / d) + 1); ts = [];
      for (let r = 0; r < reps; r++) { t0 = now(); run(passes); ts.push((now() - t0) * 1e6 / (len * passes)); }
      ts.sort((a, b) => a - b);
    }
    print(`${c.name} ${h} ${ts[0].toFixed(4)} ${ts[ts.length >> 1].toFixed(4)}`);
  }
};
})(globalThis);
