// WebKit の jsc: jsc [旗] core.js jsc.js -- <cases の場所> <.wasm の場所> <ブロック長> <回数> [例,例]
{ const [dir, wdir, bl, reps, only] = arguments, mods = {};
  runCases({ json: JSON.parse(read(dir + "/cases.json")), bin: readFile(dir + "/cases.bin", "binary"),
    wasm: f => mods[f] ??= new WebAssembly.Module(readFile(wdir + "/" + f, "binary")), bl: +bl, reps: +reps, only: only && only.split(","),
    now: () => preciseTime() * 1000, print }); }
