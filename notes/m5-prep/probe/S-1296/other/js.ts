// S-1296: zero-filled typed arrays and `new Array(n)` in JavaScript / TypeScript.
const f = new Float32Array(2);
const i = new Int32Array(2);
const u = new Uint8Array(2);
console.log("Float32Array", f[1], Object.is(f[1], -0) ? "-0" : "+0", "Int32Array", i[1], "Uint8Array", u[1]);
const a: number[] = new Array<number>(2);
console.log("new Array<number>(2)[1] =", a[1], "typeof", typeof a[1], "1 in a:", 1 in a);
const fs: Array<(x: number) => number> = new Array<(x: number) => number>(2);
try {
  fs[1](1);
} catch (e) {
  console.log("call through the hole:", (e as Error).constructor.name);
}
const filled = new Array<number>(2).fill(0);
console.log("new Array(2).fill(0) =", filled);
