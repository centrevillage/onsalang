// Annex F special values with node's Math (double only; float via Math.fround of the result).
const inf = Infinity, nan = NaN, z = 0;
const same = (g, w) => Number.isNaN(w) ? Number.isNaN(g) : Object.is(g, w);
let bad = 0, n = 0;
const ck = (name, g, w) => { n++; if (!same(g, w)) { bad++; console.log(`${name.padEnd(22)} got ${Object.is(g,-0)?'-0':g} want ${Object.is(w,-0)?'-0':w}`); } };
const U = (f, x, w) => ck(`${f}(${Object.is(x,-0)?'-0':x})`, Math[f === 'log2' ? 'log2' : f](x), w);
for (const [f, cases] of Object.entries({
  exp: [[z,1],[-z,1],[-inf,0],[inf,inf],[nan,nan]],
  log: [[z,-inf],[-z,-inf],[1,0],[-1,nan],[inf,inf],[-inf,nan],[nan,nan]],
  log2: [[z,-inf],[-z,-inf],[1,0],[-1,nan],[inf,inf],[-inf,nan],[nan,nan]],
  sin: [[z,0],[-z,-0],[inf,nan],[-inf,nan],[nan,nan]],
  cos: [[z,1],[-z,1],[inf,nan],[-inf,nan],[nan,nan]],
  tan: [[z,0],[-z,-0],[inf,nan],[-inf,nan],[nan,nan]],
  tanh: [[z,0],[-z,-0],[inf,1],[-inf,-1],[nan,nan]],
})) for (const [x, w] of cases) U(f, x, w);
// exp2 is not in Math: 2 ** x
for (const [x, w] of [[z,1],[-z,1],[-inf,0],[inf,inf],[nan,nan]]) ck(`exp2 as 2**${x}`, 2 ** x, w);
const P = [[z,-3,inf],[-z,-3,-inf],[z,-2,inf],[-z,-2,inf],[z,-0.5,inf],[-z,-0.5,inf],[z,-inf,inf],[-z,-inf,inf],
 [z,3,0],[-z,3,-0],[z,2,0],[-z,2,0],[-z,0.5,0],[-1,inf,1],[-1,-inf,1],[1,nan,1],[1,inf,1],[1,-inf,1],
 [nan,z,1],[nan,-z,1],[inf,z,1],[-8,z,1],[-8,0.5,nan],[0.5,-inf,inf],[-0.5,-inf,inf],[2,-inf,0],[-2,-inf,0],
 [0.5,inf,0],[-0.5,inf,0],[2,inf,inf],[-2,inf,inf],[-inf,-3,-0],[-inf,-2,0],[-inf,-0.5,0],[-inf,3,-inf],[-inf,2,inf],[-inf,0.5,inf],
 [inf,-1,0],[inf,0.5,inf],[nan,1,nan],[2,nan,nan]];
for (const [x, y, w] of P) ck(`pow(${Object.is(x,-0)?'-0':x},${y})`, Math.pow(x, y), w);
console.log(`${bad} of ${n} differ from Annex F (node ${process.version})`);
