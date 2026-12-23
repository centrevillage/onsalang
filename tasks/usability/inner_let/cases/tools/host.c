// 中の let の形と、手で flow に分けた形の出力をビットで比べる（ブロックの大きさと param を変えながら）
#include "nl_nested.h"
#include <stdio.h>
#include <string.h>
#include <stdlib.h>
#include <time.h>
static unsigned rng = 1;
static float rnd(void) { rng = rng * 1664525u + 1013904223u; return (int)rng / 2147483648.0f; }
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * 1e9 + t.tv_nsec; }
static int bad;
#define RUN(A, B, NEWA, NEWB, SETP, HASP) do { \
  nl_##A *a = NEWA; nl_##B *b = NEWB; float x[256], o[256], q[256]; double ta = 0, tb = 0; long n = 0, diff = 0, nz = 0; \
  for (int k = 0; k < 20000; k++) { unsigned f = 1 + (rng >> 9) % 256; for (unsigned i = 0; i < f; i++) x[i] = rnd(); \
    SETP; double t0 = now(); if (nl_##A##_process(a, HASP(pa) x, o, f)) abort(); double t1 = now(); \
    if (nl_##B##_process(b, HASP(pb) x, q, f)) abort(); double t2 = now(); ta += t1 - t0; tb += t2 - t1; n += f; \
    for (unsigned i = 0; i < f; i++) { diff += memcmp(&o[i], &q[i], 4) != 0; nz += o[i] != 0; } } \
  printf("%-8s %-8s %ld samples, %ld nonzero, %ld different; %.1f / %.1f ns/sample\n", #A, #B, n, nz, diff, ta / n, tb / n); bad |= diff != 0; } while (0)
#define P(p) &p,
#define N(p)
int main(void) {
  nl_nested_params z; (void)z;
  { nl_nested_params pa; nl_split_params pb; RUN(nested, split, nl_nested_new(48000), nl_split_new(48000), (pa.c = pb.c = rnd(), pa.on = pb.on = rnd() > 0), P); }
  RUN(loops_n, loops_s, nl_loops_n_new(48000), nl_loops_s_new(48000), (void)0, N);
  { nl_taps_n_params pa; nl_taps_s_params pb; RUN(taps_n, taps_s, nl_taps_n_new(48000), nl_taps_s_new(48000), (pa.time = pb.time = 0.002f + 0.0015f * rnd(), pa.wob = pb.wob = rnd()), P); }
  { nl_stages_n_config ca = { 0.8f }; nl_stages_s_config cb = { 0.8f }; nl_stages_n_params pa; nl_stages_s_params pb; RUN(stages_n, stages_s, nl_stages_n_new(&ca, 48000), nl_stages_s_new(&cb, 48000), (pa.c = pb.c = rnd()), P); }
  { nl_arms_n_params pa; nl_arms_s_params pb; RUN(arms_n, arms_s, nl_arms_n_new(48000), nl_arms_s_new(48000), (pa.c = pb.c = rnd()), P); }
  { nl_gate_n_params pa; nl_gate_s_params pb; RUN(gate_n, gate_s, nl_gate_n_new(48000), nl_gate_s_new(48000), (pa.on = pb.on = rnd() > -0.5f), P); }
  return bad;
}
