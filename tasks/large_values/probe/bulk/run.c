/* 同じ入力を全ての flow に入れ、出力の全ビットを書く。fast・bulk の領域は 0xA5 で埋めてから init する */
#include "bk_bulk.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static unsigned seed; static float rnd(void) { seed = seed * 1664525u + 1013904223u; return (float)(seed >> 8) / 16777216.0f; }
static _Alignas(16) unsigned char S[1 << 16], B[1 << 16];
#define N 4096
static float x[N], y[N]; static unsigned char on[N];
#define IN for (int i = 0; i < N; i++) { x[i] = rnd() * 200.0f; on[i] = rnd() > 0.3f; } memset(S, 0xA5, sizeof S); memset(B, 0xA5, sizeof B)
#define OUT(n) { unsigned h = 2166136261u; for (int i = 0; i < N; i++) { unsigned u; memcpy(&u, y + i, 4); h = (h ^ u) * 16777619u; } printf("%s %08x %.9g %.9g\n", n, h, y[5], y[N - 1]); }
#define ONE(U, f) { seed = 7; IN; bk_##f* s = (bk_##f*)S; int r = bk_##f##_init(s, B, 48000.0f); if (r) return 1; \
  for (int i = 0; i < N; i += 64) { if (i == 2048) bk_##f##_reset(s); if (bk_##f##_process(s, x + i, y + i, 64)) return 2; } OUT(#f) }
int main(void) {
  ONE(ONE_LINE, one_line) ONE(FEEDBACK, feedback) ONE(PLAIN, plain) ONE(TABLE, table) ONE(PARENT, parent) ONE(PAIR, pair)
  { seed = 7; IN; bk_by_knob* s = (bk_by_knob*)S; if (bk_by_knob_init(s, B, 48000.0f)) return 1;
    for (int i = 0; i < N; i += 64) { bk_by_knob_params p = { .k = (float)i / N }; bk_by_knob_process(s, &p, x + i, y + i, 64); } OUT("by_knob") }
  { seed = 7; IN; bk_bank* s = (bk_bank*)S; if (bk_bank_init(s, B, 48000.0f)) return 1;
    for (int i = 0; i < N; i += 64) { bk_bank_in in = { x + i, (void*)(on + i) }; if (i == 2048) bk_bank_reset(s); bk_bank_process(s, &in, y + i, 64); } OUT("bank") }
  return 0;
}
