/* A host whose place is coarse or shakes: strikes of the 16ths against the right number, for P and Q, at a constant tempo for 10 minutes. usage: coarse */
#include "pkg2/target/lib/b2_beat2.h"
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
static double place(int kind, long n, double bpm, unsigned *r) { double x = n * bpm / 60 / 48000; *r = *r * 1103515245u + 12345u; double u = ((*r >> 16) & 32767) / 32767.0 * 2 - 1;
  switch (kind) { case 0: return floor(x * 960) / 960; case 1: return floor(x * 480) / 480; case 2: return x + u * 2 * bpm / 60 / 48000; default: return (double)(float)x; } }
#define RUN(f) { b2_##f *s = calloc(1, 1024); b2_##f##_init(s, NULL, 48000); unsigned r = 1; long strikes = 0, back = 0; double prev = -1; for (long n = 0; n < total; n += cut) { long m = n + cut > total ? total - n : cut; b2_##f##_event e = { 0, 0, { 1 } }; b2_##f##_params p = { place(k, n, bpm, &r), bpm }; \
  b2_##f##_process(s, &p, n ? NULL : &e, !n, out, m); for (long i = 0; i < m; i++) { double st = floor(out[i] * 4); if (n + i) { strikes += st != prev; back += st < prev; } prev = st; } } printf("\t%+ld (%ld back)", strikes - want, back); free(s); }
int main(void) { long total = 48000 * 600; double out[1024]; const char *K[] = { "whole 1/960 of a beat", "whole 1/480 of a beat", "shakes by up to 2 samples", "a float of 32 bits" };
  printf("the place\tBPM\tcall\tsteps\tP too many\tQ too many\n");
  for (int k = 0; k < 4; k++) for (int b = 0; b < 2; b++) for (int c = 0; c < 2; c++) { double bpm = b ? 97.3 : 120; long cut = c ? 512 : 128, want = (long)floor((total - 1) * bpm / 60 / 48000 * 4); printf("%s\t%g\t%ld\t%ld", K[k], bpm, cut, want); RUN(fp) RUN(fq) puts(""); }
  return 0; }
