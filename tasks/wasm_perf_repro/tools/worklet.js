// 本物の AudioWorklet の包み（onsa build が出す .js）を OfflineAudioContext で回し、音 1 秒にかかる時間を見る。
//   node worklet.js <chrome> <web の出力の場所> <秒数> <回数> <flow:入力の数>...
const http = require("http"), fs = require("fs"), path = require("path");
const puppeteer = require(process.env.PPT || "puppeteer-core");
const [exe, dir, sec, reps, ...flows] = process.argv.slice(2);
const srv = http.createServer((q, r) => { const f = path.join(dir, path.basename(new URL(q.url, "http://x").pathname));
  if (!/\.(js|wasm)$/.test(f)) { r.setHeader("Content-Type", "text/html"); return r.end("<!doctype html>"); }
  r.setHeader("Content-Type", f.endsWith("js") ? "text/javascript" : "application/wasm"); fs.createReadStream(f).pipe(r); });
srv.listen(0, async () => {
  const b = await puppeteer.launch({ executablePath: exe, headless: true, protocolTimeout: 6e5, args: ["--no-sandbox"] });
  const page = await b.newPage(); page.on("console", m => console.error("console", m.text())); await page.goto(`http://localhost:${srv.address().port}/`);
  const out = await page.evaluate(async (sec, reps, flows) => {
    const rows = [], sr = 48000, n = sec * sr;
    for (const f of ["-", ...flows]) {
      const ts = []; let peak = 0;
      for (let k = 0; k < reps; k++) {
        const c = new OfflineAudioContext(2, n, sr), src = c.createBufferSource(), buf = c.createBuffer(2, sr, sr);
        for (let ch = 0; ch < 2; ch++) { const d = buf.getChannelData(ch); for (let i = 0; i < sr; i++) d[i] = .5 * Math.sin(2 * Math.PI * (220 + 110 * ch) * i / sr) + .3 * (Math.random() - .5); }
        src.buffer = buf; src.loop = true; src.start();
        let node;
        if (f === "-") node = c.createGain();
        else { const [stem, name] = f.split("/"); node = await (await import(`/${stem}.js`)).createNode(c, name);
          if (name === "hb_synth") for (let t = 0; t < sec; t++) for (const p of [48, 55, 60, 64]) { node.send("m", [0x90, p, 100], t); node.send("m", [0x80, p, 0], t + .8); } }
        if (node.numberOfInputs) src.connect(node);
        node.connect(c.destination);
        await new Promise(r => setTimeout(r, 50));
        const t0 = performance.now(), r = await c.startRendering(); ts.push((performance.now() - t0) * 1e6 / n);
        const d = r.getChannelData(0); peak = 0; for (let i = 0; i < n; i += 7) peak = Math.max(peak, Math.abs(d[i]));
      }
      ts.sort((a, b) => a - b); rows.push(`${f} ${ts[0].toFixed(2)} ${ts[ts.length >> 1].toFixed(2)} peak ${peak.toFixed(3)}`);
    }
    return rows;
  }, +sec, +reps, flows);
  console.log(await b.version()); console.log(out.join("\n")); await b.close(); process.exit(0);
});
