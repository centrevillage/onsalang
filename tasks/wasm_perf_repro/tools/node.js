// node [V8 の旗] node.js <cases の場所> <.wasm の場所> <ブロック長> <回数> [ダンプ先]
const fs = require("fs"); require("./core.js");
const [dir, wdir, bl, reps, dumpTo] = process.argv.slice(2);
const mods = {};
runCases({ json: JSON.parse(fs.readFileSync(dir + "/cases.json")), bin: new Uint8Array(fs.readFileSync(dir + "/cases.bin")),
  wasm: f => mods[f] ??= new WebAssembly.Module(fs.readFileSync(wdir + "/" + f)), bl: +bl, reps: +reps, only: process.env.ONLY?.split(","), ...(process.env.WARM ? { warm: +process.env.WARM } : {}),
  now: () => performance.now(), print: s => console.log(s), dump: dumpTo && ((n, a) => fs.writeFileSync(`${dumpTo}/${n}.f32`, Buffer.concat(a))) });
