import fs from 'node:fs'; import { execFileSync } from 'node:child_process';
import { ONSA, OUT, REPO, bin } from '../env.mjs';
const R = REPO + '/tasks/wasm_perf_repro/pk'; let ok = 0, skip = 0, bad = [], sig = 0, fail = [];
for (const d of fs.readdirSync(R).filter(x => fs.existsSync(`${R}/${x}/onsa.toml`))) {
  const dir = OUT + '/pk_' + d; fs.cpSync(`${R}/${d}`, dir, { recursive: true });
  const toml = fs.readFileSync(dir + '/onsa.toml', 'utf8'); const t = /\[targets\.(\w+)\]\s*\nkind = "wasm-worklet"/.exec(toml)?.[1];
  const target = t ?? 'tapweb'; if (!t) fs.writeFileSync(dir + '/onsa.toml', toml + '\n[targets.tapweb]\nkind = "wasm-worklet"\n');
  try {
    execFileSync(ONSA, ['build', '--target', target, '--out', dir + '/plain', dir], { stdio: 'pipe' });
    const w = fs.readdirSync(dir + '/plain').find(f => f.endsWith('.wasm'));
    const mp = new WebAssembly.Module(fs.readFileSync(`${dir}/plain/${w}`)); const flows = JSON.parse(new TextDecoder().decode(WebAssembly.Module.customSections(mp, 'onsa')[0])).flows;
    const js = execFileSync(bin('tapbuild'), [dir, target, flows[0].flow, dir + '/taps'], { stdio: 'pipe' }); sig += JSON.parse(js).length;
    const mt = new WebAssembly.Module(fs.readFileSync(`${dir}/taps/${w}`));
    for (const f of flows) {
      if (f.events || f.config || f.events_out || f.output?.struct || f.input?.struct || (f.input?.signals ?? []).some(s => s.ty !== 'F32') || [f.input, f.output].some(z => (z?.signals ?? []).some(s => s.channels)) || f.output?.channels || f.output?.signals[0].ty !== 'F32') { skip++; continue; }
      const outs = [mp, mt].map((m) => {
        const meta = JSON.parse(new TextDecoder().decode(WebAssembly.Module.customSections(m, 'onsa')[0])).flows.find(x => x.name === f.name);
        const api = new WebAssembly.Instance(m).exports, mem = api.memory, s = mem.buffer.byteLength; mem.grow(200);
        const p = (s + meta.size + 63) & ~63, i = p + 1024, o = i + 1024; api[f.name + '_init'](s, 0, 48000); const v = new DataView(mem.buffer), h = new Float32Array(mem.buffer);
        for (const x of meta.params?.fields ?? []) { const q = p + x.offset, d = x.param?.default ?? 0; if (x.ty === 'F32') v.setFloat32(q, d, true); else if (x.ty === 'F64') v.setFloat64(q, d, true); else if (x.ty === 'Bool') v.setUint8(q, +d); else v.setInt32(q, d, true); }
        const out = []; let seed = 1; for (let k = 0; k < 200; k++) { for (let j = 0; j < 64; j++) { seed = (seed * 1103515245 + 12345) & 0x7fffffff; h[i / 4 + j] = seed / 2 ** 30 - 1; } const a = { s, params: p, input: i, output: o, frames: 64 }; if (api[f.name + '_process'](...meta.process.map(x => a[x]))) throw Error('panic ' + f.name); out.push(...h.subarray(o / 4, o / 4 + 64)); }
        return out;
      });
      if (outs[0].every((x, i) => Object.is(x, outs[1][i]))) ok++; else bad.push(f.name);
    }
  } catch (e) { fail.push([d, String(e.stderr ?? e).slice(0, 300)]); }
}
console.log({ ok, skip, bad, fail, sig });
