// The compiler in a worker: { id, ...request } in, { id, ms, ...answer } out.
let c; const enc = new TextEncoder(), dec = new TextDecoder();
onmessage = async ({ data: v }) => {
  if (v.load) { const t0 = performance.now(); const r = await fetch(v.load); const m = await WebAssembly.compileStreaming(r); const t1 = performance.now(); c = (await WebAssembly.instantiate(m, {})).exports; return postMessage({ id: v.id, ms: performance.now() - t0, compile: t1 - t0 }); }
  const { id, ...q } = v; const t = performance.now(); let a, files;
  try { const b = enc.encode(JSON.stringify(q)), p = c.onsa_alloc(b.length); new Uint8Array(c.memory.buffer, p, b.length).set(b); const [at, len] = new Uint32Array(c.memory.buffer, c.onsa_request(p, b.length), 2); a = JSON.parse(dec.decode(new Uint8Array(c.memory.buffer, at, len)));
    if (a.files) files = Object.fromEntries(a.files.map(([n, i]) => [n, new Uint8Array(c.memory.buffer, c.onsa_blob(i), c.onsa_blob_len(i)).slice()])); }
  catch (e) { a = { trap: String(e) }; }
  postMessage({ id, ms: performance.now() - t, a, files });
};
