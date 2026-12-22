// 本物の Chrome（ヘッドレス）で core.js を回す。
//   node chrome.js <chrome> <cases の場所> <ブロック長> <回数> <出力の頭> <周回> <版=場所>...
//   CHROME_FLAGS（カンマ区切り）で V8 の旗などを足す。SKIP に書いた例は飛ばす。
const http = require("http"), fs = require("fs"), path = require("path");
const puppeteer = require(process.env.PPT || "puppeteer-core");
const [exe, dir, bl, reps, head, rounds, ...vs] = process.argv.slice(2);
const dirs = Object.fromEntries(vs.map(v => v.split("=")));
const srv = http.createServer((q, r) => {
  const u = new URL(q.url, "http://x"), [, a, ...rest] = u.pathname.split("/");
  const f = a === "cases" ? path.join(dir, rest.join("/")) : a === "w" ? path.join(dirs[rest[0]], rest.slice(1).join("/")) : a === "core.js" ? path.join(__dirname, "core.js") : null;
  r.setHeader("Cross-Origin-Opener-Policy", "same-origin"); r.setHeader("Cross-Origin-Embedder-Policy", "require-corp");
  if (!f) { r.setHeader("Content-Type", "text/html"); return r.end("<!doctype html><script src=/core.js></script>"); }
  if (!fs.existsSync(f)) { r.statusCode = 404; return r.end(); }
  r.setHeader("Content-Type", f.endsWith(".wasm") ? "application/wasm" : f.endsWith(".js") ? "text/javascript" : "application/octet-stream"); fs.createReadStream(f).pipe(r);
});
srv.listen(0, async () => {
  const url = `http://localhost:${srv.address().port}/`;
  for (let k = 0; k < +rounds; k++) for (const v of vs.map(x => x.split("=")[0])) {
    // 版ごとにブラウザを立て直す（前の版のコンパイルや学習を引き継がない）
    const b = await puppeteer.launch({ executablePath: exe, headless: true, protocolTimeout: 6e5, args: ["--no-sandbox", ...(process.env.CHROME_FLAGS ? process.env.CHROME_FLAGS.split(",") : [])] });
    const page = await b.newPage(); await page.goto(url);
    const out = await page.evaluate(async (v, bl, reps, only) => {
      const get = async u => new Uint8Array(await (await fetch(u)).arrayBuffer());
      const json = await (await fetch("/cases/cases.json")).json(), bin = await get("/cases/cases.bin"), mods = {};
      for (const f of new Set(json.cases.map(c => c.file))) { const r = await fetch(`/w/${v}/${f}`); if (r.ok) mods[f] = await WebAssembly.compile(await r.arrayBuffer()); }
      const rows = [];
      runCases({ json, bin, wasm: f => mods[f], bl, reps, only: only && only.split(","), now: () => performance.now(), print: s => rows.push(s) });
      return rows;
    }, v, +bl, +reps, process.env.ONLY || "");
    fs.writeFileSync(`${head}.${v}.${k}.txt`, out.join("\n") + "\n");
    if (!k) console.log(v, await b.version(), out.length);
    await b.close();
  }
  srv.close(); process.exit(0);
});
