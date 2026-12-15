// S-579 probe (2026-12-15): Math.fround(Math.exp(x)) (a likely F32 form for a JS target, M8 not written)
// against glibc expf (= the interpreter's soft exp on these points, see out.json). node 22.
const fs = require('fs');
const pts = JSON.parse(fs.readFileSync(process.argv[2]));
const buf = new DataView(new ArrayBuffer(4));
let differ = 0, by = {};
for (const [sr, k, arg, want] of pts) {
  const a = Math.fround(Math.exp(arg));
  buf.setFloat32(0, a); const got = buf.getUint32(0);
  if (got !== want) { differ++; by[sr] = (by[sr] || 0) + 1; }
}
console.log(`${pts.length} points, ${differ} differ`, by, process.version);
