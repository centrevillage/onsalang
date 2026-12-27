/* bench1 <len> <rounds>: one call of each form on the same input; the smallest and the median of the rounds, ns per call, and the bits of the result */
#define _GNU_SOURCE
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "s_sums.h"
typedef int (*F)(const float*, uint32_t, const float*, uint32_t, float*);
#ifndef FORMS
#define FORMS X(left) X(relaxed_loop) X(relaxed_call) X(lanes4) X(lanes8) X(lanes16) X(lanes32) X(l8_slice) X(l8_flat) X(l4_flat) X(l4_vars) X(l8_vars) X(l16_vars)
#endif
static struct { const char* n; F f; } T[] = {
#define X(n) { #n, s_##n },
FORMS
};
#define N (sizeof T / sizeof *T)
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * 1e9 + t.tv_nsec; }
static int cmp(const void* a, const void* b) { double x = *(double*)a, y = *(double*)b; return (x > y) - (x < y); }
int main(int c, char** v) {
  uint32_t len = c > 1 ? atoi(v[1]) : 512; int R = c > 2 ? atoi(v[2]) : 31;
  float *a = aligned_alloc(64, len * 4 + 64), *b = aligned_alloc(64, len * 4 + 64); uint32_t r = 1;
  for (uint32_t i = 0; i < len; i++) { r = r * 1664525u + 1013904223u; a[i] = (float)(r >> 8) / 16777216.0f - 0.5f; r = r * 1664525u + 1013904223u; b[i] = (float)(r >> 8) / 16777216.0f - 0.5f + 0.3f * a[i]; }
  { volatile float x = 1, y = 3; x = x / y; }
  static double t[N][999]; int it = (int)(4e5 / (len + 50)) + 1;
  for (int q = 0; q < R; q++) for (size_t k = 0; k < N; k++) { float o = 0; double t0 = now(); for (int i = 0; i < it; i++) { T[k].f(a, len, b, len, &o); __asm__ volatile("" ::: "memory"); } t[k][q] = (now() - t0) / it; }
  for (size_t k = 0; k < N; k++) { float o; T[k].f(a, len, b, len, &o); uint32_t u; memcpy(&u, &o, 4); qsort(t[k], R, 8, cmp); printf("%-14s %8.1f %8.1f %8.1f  %08x\n", T[k].n, t[k][0], t[k][R / 2], t[k][R * 9 / 10], u); }
}
