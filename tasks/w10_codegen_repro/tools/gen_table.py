"""table.onsa（Onsa 側）と bench/ref_table.h（手書きの C 側）を同じ数で作る。
行 r（0 から 7）の点 i（0 から 127）は、x = 2πi/128 として、h = 1 から r+1 までの sin(hx)/h の和（小数 6 桁）。
  python3 gen_table.py <table.onsa の書き出し先> <ref_table.h の書き出し先>
"""
import math
import sys

ROWS, N = 8, 128
vals = []
for r in range(ROWS):
    for i in range(N):
        x = 2 * math.pi * i / N
        vals.append(sum(math.sin(h * x) / h for h in range(1, r + 2)))
txt = ['%.6f' % v for v in vals]
txt = ['0.000000' if t == '-0.000000' else t for t in txt]
rows = [', '.join(txt[j:j + 8]) for j in range(0, len(txt), 8)]

with open(sys.argv[1], 'w') as f:
    f.write('// 2 次元の表（8 行 × 128 点、行 r は r+1 次までの倍音の和）。tools なしで作り直すときは gen_table.py\n\n')
    f.write('pub const ROWS: U32 = %d\npub const N: U32 = %d\npub const TABLE: [F32; %d] = [\n' % (ROWS, N, ROWS * N))
    for row in rows:
        f.write('  %s,\n' % row)
    f.write(']\n')
with open(sys.argv[2], 'w') as f:
    f.write('/* gen_table.py が table.onsa と同じ数で作る。手で直さない */\n')
    f.write('#define REF_ROWS %du\n#define REF_N %du\nstatic const float REF_TABLE[%d] = {\n' % (ROWS, N, ROWS * N))
    for row in rows:
        f.write('  %s,\n' % ', '.join(t + 'f' for t in row.split(', ')))
    f.write('};\n')
