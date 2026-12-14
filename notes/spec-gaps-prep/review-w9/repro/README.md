# 段 1 の再現（review-w9）

- `e939/run*.py`: S-939 と S-1338 の確かめ（answer1.md の E3〜E12）。`python3 -B run.py` などで走る。出力先は `/tmp/advw9/e939/`、`onsa` は `/home/user/bin/onsa`。
- `e612/run.py`・`run2.py`: S-612 の確かめ（E15〜E19）。`e612/big/` は 1024 要素の表の入力（E19・E20）。C は `onsa build --target c` の後、`gcc -std=c11 -O2 -S -ffreestanding -I. onsa_t.c` で訳す。
- `cchk/conflict.c`・`conflict2.c`: 同じ節の `const` と非 `const`（E21）。`gcc -O2 -c`、`clang -O2 -c`。
- ビルドの出力 `target/` は写していない。
