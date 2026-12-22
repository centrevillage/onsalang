// Safari や Firefox で手で開いて測るページを出す。
//   node serve.js <cases の場所> <.wasm の場所>...      開く: http://localhost:8123/
// 「測る」を押すと、版ごとに全ての例を回し、最後に全ての結果を文字で出す（そのままファイルに写せば table.py で読める）。
const http = require("http"), fs = require("fs"), path = require("path");
const [dir, ...ws] = process.argv.slice(2);
const page = `<!doctype html><meta charset=utf-8><title>wasm-perf</title><script src=/core.js></script>
<p>ブロック <input id=bl value=128 size=5> 回数 <input id=reps value=5 size=3> 周 <input id=rounds value=3 size=3> 例 <input id=only size=30 placeholder="空なら全部"> <button id=go>測る</button> <span id=st></span>
<pre id=out></pre><script>
const V=${JSON.stringify(ws.map(w => w.replace(/[\/.]+/g, " ").trim().replace(/ /g, ".")))}, $=i=>document.getElementById(i);
const get=async u=>new Uint8Array(await(await fetch(u)).arrayBuffer());
$("go").onclick=async()=>{ $("go").disabled=true; $("out").textContent=navigator.userAgent+"\\n"; const json=await(await fetch("/cases/cases.json")).json(),bin=await get("/cases/cases.bin");
 const best={}; for(let k=0;k<+$("rounds").value;k++)for(let v=0;v<V.length;v++){ const mods={}; for(const f of new Set(json.cases.map(c=>c.file))){const r=await fetch("/w/"+v+"/"+f);if(r.ok)mods[f]=await WebAssembly.compile(await r.arrayBuffer());}
  for(const c of json.cases){ if(!mods[c.file])continue; if($("only").value&&!$("only").value.split(",").includes(c.name))continue; $("st").textContent=(k+1)+" 周 "+V[v]+" "+c.name; await new Promise(r=>setTimeout(r));
   runCases({json,bin,wasm:f=>mods[f],bl:+$("bl").value,reps:+$("reps").value,only:[c.name],now:()=>performance.now(),print:s=>{const [n,h,t]=s.split(" ");const q=(best[V[v]+" "+n]??=[h,Infinity]);q[1]=Math.min(q[1],+t);}}); } }
 $("out").textContent+=Object.entries(best).map(([k,[h,t]])=>k+" "+h+" "+t.toFixed(4)).join("\\n")+"\\n"; $("st").textContent="終わり"; $("go").disabled=false; };
</script>`;
http.createServer((q, r) => {
  const [, a, b, c] = new URL(q.url, "http://x").pathname.split("/");
  r.setHeader("Cross-Origin-Opener-Policy", "same-origin"); r.setHeader("Cross-Origin-Embedder-Policy", "require-corp"); // 時計の刻みを細かくする
  if (!a) { r.setHeader("Content-Type", "text/html; charset=utf-8"); return r.end(page); }
  const f = a === "core.js" ? path.join(__dirname, "core.js") : a === "cases" ? path.join(dir, path.basename(b)) : a === "w" && ws[+b] ? path.join(ws[+b], path.basename(c)) : "";
  if (!f || !fs.existsSync(f)) { r.statusCode = 404; return r.end(); }
  r.setHeader("Content-Type", f.endsWith("js") ? "text/javascript" : f.endsWith("wasm") ? "application/wasm" : "application/octet-stream"); fs.createReadStream(f).pipe(r);
}).listen(+(process.env.PORT || 8123), "127.0.0.1", () => console.log("http://localhost:" + (process.env.PORT || 8123) + "/"));
