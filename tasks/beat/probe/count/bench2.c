#define _POSIX_C_SOURCE 199309L
#include "b2_beat2.h"
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * 1e9 + t.tv_nsec; }
static double out[1024]; static volatile double sink;
#define B(f) { double best = 1e9; for (int r = 0; r < 15; r++) { b2_##f *s = malloc(1024); b2_##f##_init(s, NULL, 48000); b2_##f##_event e = { 0, 0, { 1 } }; double t0 = now(); long done = 0; \
  for (long c = 0; c < 4000000 / n; c++) { b2_##f##_params p = { c * n * 120.0 / 60 / 48000, 120 }; b2_##f##_process(s, &p, c ? NULL : &e, !c, out, n); sink = out[n - 1]; done += n; } double t = (now() - t0) / done; if (t < best) best = t; free(s); } printf("\t%.2f", best); }
int main(void) { printf("call\tJ since\tK anchor\tD count F64\tS sum tempo\tP playhead\tQ no back\n"); for (int q = 0; q < 2; q++) { long n = q ? 512 : 64; printf("%ld", n); B(fj) B(fk) B(fd) B(fs) B(fp) B(fq) puts(""); } return 0; }
