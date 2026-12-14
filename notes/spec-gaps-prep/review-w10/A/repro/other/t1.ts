function env(gate: number, { attack, release }: { attack: number; release: number }): number {
  return gate * attack + release;
}
console.log(env(1, { release: 0.2, attack: 0.05 }));
// @ts-expect-error: 足りないプロパティ
env(1, { attack: 0.05 });
// @ts-expect-error: 余分なプロパティ（綴りの誤り）
env(1, { attack: 0.05, relese: 0.2, release: 0.2 });
const f: (g: number, o: { attack: number; release: number }) => number = env;
console.log(f(1, { attack: 0.05, release: 0.2 }));
function env2(gate: number, attack: number, release: number) { return gate * attack + release; }
console.log(env2(1, 0.2, 0.05)); // 取り違えても通る
