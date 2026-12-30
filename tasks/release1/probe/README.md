# 確かめに使ったプログラム

2026-12-30、クラウドの x86-64（gcc 13・clang 18）で走らせた。コンパイラの検査には入れない。

| 置き場 | 見る物 | 走らせ方 |
|---|---|---|
| `map/last_step.c` | 上の端を `max` にした時と、最後の段にした時の、ずれる段の数（S-1606） | `gcc -O2 -ffp-contract=off map/last_step.c -lm` |
| `map/formula.c`・`formula2.c` | 0〜1 の写しの往復（`log` の `F32` の全ての値も。約 20 秒）、0.0 の戻らない範囲、libm が 1 ulp 違う時 | 同じ |
| `map/knobs.c`・`ends.c`（`knobs.h`） | 今の `onsa__snap` を通した往復、書き戻しの規則（約 80 秒と 10 秒） | `gcc -O2 -ffp-contract=off -I../../../runtime/c map/knobs.c -lm`（このフォルダで） |
| `ids.py` | S-1604 の番号の事例と、S-1605 のクラスの ID の試験の値 | `python3 ids.py` |
| `table/` | 公開の表（S-1607）の手書きの見本。flow を二つ持つ `vc_syn` と、flow の名前を知らない C++ のホスト。二つ目の flow には、マクロと五つの関数を書いていない | 下 |

```
cd table && gcc -std=c11 -Wall -Wextra -pedantic -c vc_syn.c && g++ -std=c++17 -Wall -Wextra -pedantic host.cpp vc_syn.o -lm && ./a.out
```
