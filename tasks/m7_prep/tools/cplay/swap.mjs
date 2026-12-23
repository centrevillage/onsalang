// The edits of ../hot/run.mjs with shared libraries made from the C. Node and a C compiler `cc`.
import fs from 'node:fs'; import { execFileSync } from 'node:child_process';
import { ONSA, OUT, HERE, bin } from '../env.mjs'; import { cases } from '../hot/run.mjs';
const MAP = bin('statemap'), HOST = HERE + '/tools/cplay/host.c'; process.chdir(OUT);
const TOML = '[package]\nname = "hot"\nedition = "2026"\n\n[export]\nprefix = "h_"\n\n[targets.src]\nkind = "source"\nlang = "c"\nplatform = "host"\n';
const FL = ['-std=c11', '-O1', '-ffp-contract=off', '-fPIC'];
const make = (dir, src) => { fs.mkdirSync(dir, { recursive: true }); fs.writeFileSync(dir + '/onsa.toml', TOML); fs.writeFileSync(dir + '/m.onsa', src); execFileSync(ONSA, ['build', '--target', 'src', dir]); const o = dir + '/target/src'; execFileSync('cc', [...FL, '-shared', '-I' + o, o + '/h_hot.c', '-o', dir + '/lib.so', '-lm']);
  fs.writeFileSync('sz.c', '#include <stdio.h>\n#include "h_hot.h"\nint main(void){printf("%d",(int)H_F_SIZE);}'); execFileSync('cc', ['-std=c11', '-I' + o, 'sz.c', '-o', './sz']); return execFileSync('./sz').toString(); };
for (const [k, [o, n]] of Object.entries(cases)) {
  const so = make('s/old', o), sn = make('s/new', n);
  const map = JSON.parse(execFileSync(MAP, ['s/old', 's/new', 'src', 'm.f'], { stdio: ['ignore', 'pipe', 'ignore'] }));
  fs.writeFileSync('s/map.txt', map.copies.map(c => `${c.from} ${c.to} ${c.size} ${c.below ?? -1}`).join('\n').replaceAll('-1', '18446744073709551615'));
  execFileSync('cc', ['-std=c11', '-O1', '-Is/old/target/src', HOST, '-o', 's/host', '-lm', '-ldl']);
  console.log(k, '|', execFileSync('s/host', ['./s/old/lib.so', './s/new/lib.so', so, sn, 's/map.txt']).toString().trim(), '| fresh', map.fresh.join(' ') || '-', '| SIZE', sn);
}
