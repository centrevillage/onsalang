// SpiderMonkey 115（gjs）: gjs gjs.js <core.js> <cases の場所> <.wasm の場所> <ブロック長> <回数> [例,例]
const { GLib } = imports.gi; const System = imports.system;
const bytes = p => { const [ok, b] = GLib.file_get_contents(p); return new Uint8Array(b); };
const [core, dir, wdir, bl, reps, only] = ARGV, mods = {};
(0, eval)(new TextDecoder().decode(bytes(core)));
runCases({ json: JSON.parse(new TextDecoder().decode(bytes(dir + "/cases.json"))), bin: bytes(dir + "/cases.bin"),
  wasm: f => mods[f] ??= new WebAssembly.Module(bytes(wdir + "/" + f)), bl: +bl, reps: +reps, only: only && only.split(","),
  now: () => GLib.get_monotonic_time() / 1000, print });
