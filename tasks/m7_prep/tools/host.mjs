// Loads the prototype compiler and answers requests. Usage: import { load } from './host.mjs'
import fs from 'node:fs';
export async function load(path, imports = {}) {
  const t0 = performance.now();
  const bytes = fs.readFileSync(path);
  const t1 = performance.now();
  const module = await WebAssembly.compile(bytes);
  const t2 = performance.now();
  const inst = await WebAssembly.instantiate(module, imports);
  const t3 = performance.now();
  const e = inst.exports, enc = new TextEncoder(), dec = new TextDecoder();
  const request = (v) => {
    const b = enc.encode(JSON.stringify(v));
    const p = e.onsa_alloc(b.length) >>> 0;
    new Uint8Array(e.memory.buffer, p, b.length).set(b);
    const r = e.onsa_request(p, b.length) >>> 0;
    const [at, len] = new Uint32Array(e.memory.buffer, r, 2);
    return JSON.parse(dec.decode(new Uint8Array(e.memory.buffer, at, len)));
  };
  const blob = (n) => new Uint8Array(e.memory.buffer, e.onsa_blob(n) >>> 0, e.onsa_blob_len(n)).slice();
  return { request, blob, e, times: { read: t1 - t0, compile: t2 - t1, instantiate: t3 - t2 }, imports: WebAssembly.Module.imports(module) };
}
