#define _POSIX_C_SOURCE 200809L
#include "mv_mv.h"
#include <stdio.h>
#include <string.h>
#include <time.h>
static _Alignas(MV_TAKEN_ALIGN) unsigned char a[MV_TAKEN_SIZE];
static _Alignas(MV_LENT_ALIGN) unsigned char b[MV_LENT_SIZE];
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec + 1e-9 * t.tv_nsec; }
int main(void) {
  static float x[48000], y[48000], z[48000];
  for (int i = 0; i < 48000; i++) x[i] = (float)((i * 7919) % 1000) / 1000.f;
  mv_taken_init((mv_taken*)a, 0, 48000.f); mv_lent_init((mv_lent*)b, 0, 48000.f);
  double t = now(); mv_taken_process((mv_taken*)a, x, y, 48000); double g = now() - t;
  t = now(); mv_lent_process((mv_lent*)b, x, z, 48000); double d = now() - t;
  printf("taken %.1f ns/sample, lent %.1f ns/sample, same output: %s\n", g / 48000 * 1e9, d / 48000 * 1e9, memcmp(y, z, sizeof y) ? "no" : "yes");
  return 0;
}