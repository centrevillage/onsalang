"""repro の生成 C にある、既存の集成体を読む初期化・代入の静的な文数。

`reuse` の呼び先の頭の、番地が違うときだけの写し（`if (out != b) { (*out) = (*b); }`）は、別に数えて「条件付き」と出す。
"""
import argparse
import os
from pathlib import Path
import re
import sys

BASE = {'repro__cycle_osc____tick': 0, 'tract__pipe____tick': 1, 'tract__tract_step': 1,
        'tract__pipe1____tick': 1, 'tract__pipe2____tick': 0, 'tract__tract_step2': 0, 'tract__small____tick': 1,
        'tract__pipe3____tick': 0, 'tract__tract_step3': 0, 'tract__pipe2n____tick': 0, 'tract__tract_step2n': 0}
PLACE = r'(?:\w+|\(\*\w+\))(?:(?:->|\.)\w+(?:\[[^]]+\])?)*'
ASSIGN = re.compile(r'(?<![<>=!])=(?!=)')
SCALARS = {'float', 'bool', 'uint32_t'}


def copies(ty, value, fields):
    if ty in SCALARS and not ASSIGN.search(value):
        return False
    if ty not in fields:
        raise ValueError
    if re.fullmatch(PLACE, value):
        return True
    # 直下の欄だけを持つ複合リテラル。全部の欄を調べ、写しが複数でも 1 文。
    literal = re.fullmatch(r'\(\((\w+)\)\{ (.+) \}\)', value)
    if not literal or literal[1] != ty:
        raise ValueError
    found = False
    for item in literal[2].split(', '):
        part = re.fullmatch(r'\.(\w+) = (.+)', item)
        if not part:
            raise ValueError
        found |= copies(fields[ty][part[1]], part[2], fields)
    return found


def count(src, name, fields):
    pattern = r'^ONSA__INLINE \w+ ' + re.escape(name) + r'\(([^\n]*)\) \{\n(.*?)^\}'
    matches = list(re.finditer(pattern, src, re.M | re.S))
    if len(matches) != 1:
        sys.exit(f'{name}: expected one definition, got {len(matches)}')
    fn = matches[0]
    types = {var: ty for ty, var in re.findall(r'(\w+)\*? (\w+)(?:,|$)', fn[1])}
    total = guarded = 0
    for no, raw in enumerate(fn[2].splitlines(), src.count('\n', 0, fn.start(2)) + 1):
        line = raw.strip()
        if decl := re.fullmatch(r'(\w+) (\w+);', line):
            types[decl[2]] = decl[1]
        if not ASSIGN.search(line):
            continue
        if re.fullmatch(r'if \((\w+) != (\w+)\) \{ \(\*\1\) = \(\*\2\); \}', line):
            guarded += 1
            continue
        if re.fullmatch(r'for \(uint32_t \w+ = UINT32_C\(\d+\); [^;=]+; \w+\+\+\) \{', line):
            continue
        if re.fullmatch(r'for \(onsa__i = 0; onsa__i < \d+; onsa__i\+\+\) ' + PLACE + r' = 0x0p\+0f;', line):
            continue
        if ptr := re.fullmatch(r'(?:const )?(\w+)\* (\w+) = &' + PLACE + ';', line):
            types[ptr[2]] = ptr[1]
            continue
        try:
            stmt = re.fullmatch(r'(?:(\w+) )?(' + PLACE + r') = ([^;]+);', line)
            if not stmt:
                raise ValueError
            ty, lhs, value = stmt.groups()
            if ty:
                types[lhs] = ty
            # 左辺の型を局所・引数から欄、配列要素へたどる。
            root, *path = re.split(r'->|\.', re.sub(r'\[[^]]+\]', '', lhs))
            ty = types[root.strip('(*)')]
            for key in path:
                ty = fields[ty][key]
            total += copies(ty, value, fields)
        except (KeyError, ValueError):
            sys.exit(f'{name}:{no}: 未知の代入: {line}')
    return total, guarded


parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--self-check', action='store_true')
gen = Path(os.getenv('GEN', Path(__file__).resolve().parents[1] / 'target/host'))
parser.add_argument('source', type=Path, nargs='?', default=gen / 'repro_repro.c')
parser.add_argument('functions', nargs='*')
args = parser.parse_args()
if not args.self_check and not args.functions:
    parser.error('生成 C と関数名を指定する')
src = args.source.read_text()
fields = {}
for ty, body in re.findall(r'struct (\w+) \{ ([^{}\n]+) \}', src):
    fields[ty] = {key: t for t, key in re.findall(r'(\w+) (\w+)(?:\[\d+\])?;', body)}
for original, alias in re.findall(r'^typedef struct (\w+) (\w+);', src, re.M):
    if original in fields:
        fields[alias] = fields[original]
names = list(BASE) if args.self_check else []
for name in dict.fromkeys(names + args.functions):
    n, guarded = count(src, name, fields)
    print(name, n, *([f'条件付き {guarded}'] if guarded else []))
    if args.self_check and name in BASE and n != BASE[name]:
        sys.exit(f'{name}: expected {BASE[name]}, got {n}')
