/* A transport that is told to start and never tells the place again (a render, a host with no beats): one tempo for 10 minutes in one call or in calls of 512,
 * then a tempo that changes on the way. usage: free */
#include "pkg/target/lib/bt_beat.h"
#include "pkg2/target/lib/b2_beat2.h"
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
static double *out; static long total = 48000L * 600;
static long offs(double bpm, int g, long *early, long *n) { long late = 0; for (long m = 1;; m++) { __int128 num = (__int128)m * 60000 * 48000, den = (__int128)llround(bpm * 1000) * g; long want = (long)((num + den - 1) / den); if (want >= total) break; ++*n; late += floor(out[want] * g) < m; *early += floor(out[want - 1] * g) >= m; } return late; }
#define T(pre, f, name) { double bpms[] = { 120, 125, 128, 97.3, 133.33 }; printf("%-12s", name); for (int b = 0; b < 5; b++) { pre##_##f *s = calloc(1, 1024); pre##_##f##_init(s, NULL, 48000); pre##_##f##_event e = { 0, 0, { 1 } }; pre##_##f##_params p = { 0, bpms[b] }; \
    pre##_##f##_process(s, &p, &e, 1, out, total); long early = 0, n = 0, late = offs(bpms[b], 4, &early, &n); late += offs(bpms[b], 3, &early, &n); printf("  %g: %ld/%ld of %ld", bpms[b], late, early, n); free(s); } \
  pre##_##f *s = calloc(1, 1024); pre##_##f##_init(s, NULL, 48000); pre##_##f##_event e = { 0, 0, { 1 } }; pre##_##f##_params p = { 0, 120 }; double jump = 0; long n = 0; for (int c = 0; c < 5000; c++) { p.tempo = 120 + (c / 1000); pre##_##f##_process(s, &p, c ? NULL : &e, !c, out + n, 512); if (n) { double d = fabs(out[n] - out[n - 1]); if (d > jump) jump = d; } n += 512; } printf("  | tempo 120 to 124 on the way: largest leap %.3g beats\n", jump); free(s); }
int main(void) { out = malloc(8 * total); puts("late/early of the 16ths and the triplets, one call of 10 minutes"); T(bt, fa, "A add") T(bt, fb, "B add+ahead") T(bt, fd, "D mul+ahead") T(b2, fj, "J since") T(b2, fk, "K anchor") T(b2, fs, "S sum tempo") T(b2, fp, "P playhead") T(b2, fq, "Q no back") return 0; }
