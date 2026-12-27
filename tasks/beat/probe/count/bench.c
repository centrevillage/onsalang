/* ns a sample of each form, calls of 64 and 512 samples. usage: bench */
#define _POSIX_C_SOURCE 199309L
#include "bt_beat.h"
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * 1e9 + t.tv_nsec; }
static double out[1024], in[1024]; static volatile double sink;
#define B(f, name) { double best = 1e9; for (int r = 0; r < 15; r++) { bt_##f *s = malloc(1024); bt_##f##_init(s, NULL, 48000); bt_##f##_event e = { 0, 0, { 1 } }; double t0 = now(); long done = 0; \
  for (long c = 0; c < 4000000 / n; c++) { bt_##f##_params p = { c * n * 120.0 / 60 / 48000, 120 }; bt_##f##_process(s, &p, c ? NULL : &e, !c, out, n); sink = out[n - 1]; done += n; } double t = (now() - t0) / done; if (t < best) best = t; free(s); } printf("\t%.2f", best); }
static void __attribute__((noinline)) fill(double *x, double beat, double tempo, double rate, long n) { double one = tempo / (60 * rate); for (long i = 0; i < n; i++) x[i] = beat + ((double)i + 0.001) * one; }
int main(void) { printf("call\tA add\tB add+ahead\tC mul\tD mul+ahead\tE own\tF own+ahead\tI ticks\tcopy of a signal\tG wrapper fills + copy\n");
  for (int q = 0; q < 2; q++) { long n = q ? 512 : 64; printf("%ld", n); B(fa, 0) B(fb, 0) B(fc, 0) B(fd, 0) B(fe, 0) B(ff, 0) B(fi, 0)
    for (int g = 0; g < 2; g++) { double best = 1e9; for (int r = 0; r < 15; r++) { bt_fs *s = malloc(1024); bt_fs_init(s, NULL, 48000); double t0 = now(); long done = 0; for (long c = 0; c < 4000000 / n; c++) { if (g) fill(in, c * n * 120.0 / 60 / 48000, 120, 48000, n); bt_fs_process(s, in, out, n); sink = out[n - 1]; done += n; } double t = (now() - t0) / done; if (t < best) best = t; free(s); } printf("\t%.2f", best); }
    puts(""); }
  return 0; }
