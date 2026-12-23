/* Runs old.so for N samples, changes to new.so with the bytes of map.txt ("from to size below"), goes on.
   Prints the largest difference from old.so never stopped, and the time of each part of the change. */
#define _GNU_SOURCE
#include <dlfcn.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <math.h>
#include <time.h>
#include "h_hot.h"
typedef int (*init_f)(void*, void*, float); typedef int (*proc_f)(void*, const h_f_params*, const float*, float*, uint32_t); typedef void (*def_f)(h_f_params*);
typedef struct { proc_f go; void* s; h_f_params p; int first; } Flow;
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * 1e6 + t.tv_nsec / 1e3; }
static Flow open_(const char* path, size_t size) {
  void* h = dlopen(path, RTLD_NOW | RTLD_LOCAL); if (!h) { puts(dlerror()); exit(1); }
  Flow f; f.go = (proc_f)dlsym(h, "h_f_process"); f.s = aligned_alloc(64, (size + 63) & ~(size_t)63); f.first = 1;
  ((def_f)dlsym(h, "h_f_params_default"))(&f.p); if (((init_f)dlsym(h, "h_f_init"))(f.s, 0, 48000.0f)) exit(2); return f;
}
static float in(int t) { double x = t * 110.0 / 48000; return (float)(0.3 * ((x - floor(x)) * 2 - 1)); }
static void run(Flow* f, int from, int n, float* out) { float b[64]; for (int k = 0; k < n; k += 64) { for (int j = 0; j < 64; j++) b[j] = in(from + k + j); if (f->go(f->s, f->first ? &f->p : 0, b, out + k, 64)) exit(3); f->first = 0; } }
int main(int c, char** v) {
  enum { N = 6016 }; size_t so = atoi(v[3]), sn = atoi(v[4]); static float a[N], b[N], w[2 * N];
  Flow whole = open_(v[1], so); run(&whole, 0, 2 * N, w);
  Flow old = open_(v[1], so); run(&old, 0, N, a);
  double t0 = now(); Flow neu = open_(v[2], sn); double t1 = now();
  FILE* m = fopen(v[5], "r"); long f, t, s; unsigned long long below; int refused = 0; long rows[4096][4]; int n = 0;
  while (fscanf(m, "%ld %ld %ld %llu", &f, &t, &s, &below) == 4) { rows[n][0] = f; rows[n][1] = t; rows[n][2] = s; rows[n++][3] = (long)below; }
  double t2 = now();
  for (int i = 0; i < n; i++) { uint32_t x = 0; if (rows[i][3] >= 0) { memcpy(&x, (char*)old.s + rows[i][0], 4); if ((long)x >= rows[i][3]) { refused++; continue; } } memcpy((char*)neu.s + rows[i][1], (char*)old.s + rows[i][0], rows[i][2]); }
  double t3 = now(); run(&neu, N, N, b); float d = 0; for (int i = 0; i < N; i++) d = fmaxf(d, fabsf(b[i] - w[N + i]));
  printf("diff %.2e jump %.4f refused %d | dlopen+init %.0f us, copy %.1f us\n", d, fabsf(b[0] - a[N - 1]), refused, t1 - t0, t3 - t2); return 0;
}
