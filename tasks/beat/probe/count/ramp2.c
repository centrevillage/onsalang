/* A tempo that changes all the time: the host gives the exact place and the tempo of the head of each call; within the call the flow goes on at that tempo.
 * Counted for the grid of 64ths: strikes (changes of the step) against the exact ones, and how far the beat is from the exact place (in samples of 48 kHz).
 * usage: ramp */
#include "pkg/target/lib/bt_beat.h"
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#define RUN(f, name) { bt_##f *s = malloc(1024); bt_##f##_init(s, NULL, 48000); long strikes = 0, back = 0; double far = 0, prev = -1; \
  for (long n = 0; n < total; n += cut) { long m = n + cut > total ? total - n : cut; bt_##f##_event e = { 0, 0, { 1 } }; bt_##f##_params p = { round(place[n] * 0x1p31) / 0x1p31, bpm[n] }; \
    bt_##f##_process(s, &p, n ? NULL : &e, !n, out, m); for (long i = 0; i < m; i++) { double st = floor(out[i] * 16); if (n + i) { strikes += st != prev; back += st < prev; } prev = st; double d = fabs(out[i] - place[n + i]) / (bpm[n + i] / 60 / 48000); if (d > far) far = d; } } \
  printf("\t%ld / %ld", strikes, back); if (name) printf("\tfar %.2f", far); free(s); }
int main(void) { long total = 48000 * 600; double *place = malloc(8 * total), *bpm = malloc(8 * total), out[1024];
  printf("tempo\tcall\texact strikes\tA all / back\tD all / back\tF all / back\n");
  for (int kind = 0; kind < 3; kind++) { long double b = 0; for (long n = 0; n < total; n++) { double t = n / 48000.0; bpm[n] = kind == 0 ? 160 - 100 * fmod(t, 4.17) / 4.17 : kind == 1 ? 100 + 40 * sin(2 * M_PI * t / 7.31) : (long)(t / 0.2317) % 2 ? 90 : 150; place[n] = (double)b; b += (long double)bpm[n] / 60 / 48000; }
    long exact = 0; for (long n = 1; n < total; n++) exact += floor(place[n] * 16) != floor(place[n - 1] * 16);
    for (int c = 0; c < 4; c++) { long cut = (long[]){ 64, 128, 512, 1024 }[c]; printf("%s\t%ld\t%ld", (const char*[]){ "160 to 60 in 4.17 s, again and again", "100 +- 40 every 7.31 s", "150 and 90 by turns every 0.23 s" }[kind], cut, exact); RUN(fa, 0) RUN(fd, 1) RUN(ff, 0) puts(""); } }
  return 0; }
