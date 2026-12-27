/* Stop, go on, jump, loop and tempo, for every form, against a transport that is exact (whole numbers).
 * The host here cuts its calls where the song jumps, as CLAP hosts that give sample accurate transport do, and gives the place in CLAP's fixed point.
 * For every sample the right step is floor(place * grid) of the exact place. Counted: samples whose step is not the right one, and strikes
 * (a change of the step while playing, or a jump) that come more than once or not at all. usage: moves */
#include "pkg2/target/lib/b2_beat2.h"
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef __int128 I;
#define FORMS 5
static const char *FORM[FORMS] = { "J since", "P playhead", "G wrapper, not ahead", "G wrapper, ahead", "Q no going back" };
static double rate; static void *st[FORMS];
#define EACH(X) X(fj, 0) X(fp, 1) X(fq, 4)
static void init(void) {
#define X(f, i) st[i] = calloc(1, 1024); b2_##f##_init(st[i], NULL, (float)rate);
  EACH(X)
#undef X
}
static void call(int form, double beat, double bpm, int ev, double *out, long n) {
  if (n <= 0) return;
  if (form == 2 || form == 3) { static int on; if (ev >= 0) on = ev != 0; double one = bpm / (60 * rate); for (long i = 0; i < n; i++) out[i] = beat + (on ? (double)i + (form == 3 ? .001 : 0) : 0) * one; return; }
#define X(f, i) if (form == i) { b2_##f##_event e = { 0, 0, { (unsigned)(ev < 0 ? 0 : ev) } }; b2_##f##_params p = { beat, bpm }; if (b2_##f##_process(st[i], &p, ev < 0 ? NULL : &e, ev >= 0, out, n)) abort(); }
  EACH(X)
#undef X
}
static long long step_of(int form, double b, int g) { return form == 6 ? (long long)floor((double)((I)(long long)b * g) / 20643840.0) : (long long)floor(b * g); }
static double clapped(I num, I den, int up) { /* the place num/den in CLAP's fixed point: nearest, or down */ double x = (double)((long double)num / (long double)den) * 2147483648.0; return (up ? round(x) : floor(x)) / 2147483648.0; }
/* A song of segments. Place at sample n of the song: exact fraction with denominator D = 60000 * rate * Q. */
typedef struct { const char *name; long block; int grid; long bpm; double loop_len; int stops, jumps; } Case;
int main(void) {
  Case cases[] = {
    { "constant", 128, 4, 120000, 0, 0, 0 }, { "constant", 1000, 4, 120000, 0, 0, 0 }, { "constant", 1000, 3, 120000, 0, 0, 0 },
    { "stop and go on", 128, 4, 120000, 0, 1, 0 }, { "stop and go on", 1000, 4, 120000, 0, 1, 0 }, { "stop and go on", 1000, 3, 97300, 0, 1, 0 },
    { "jumps", 128, 4, 120000, 0, 0, 1 }, { "jumps", 1000, 3, 120000, 0, 0, 1 },
    { "loop of 3 beats", 128, 4, 120000, 3, 0, 0 }, { "loop of 3 beats", 1000, 4, 133330, 3, 0, 0 }, { "loop of 3 beats", 1000, 3, 120000, 3, 0, 0 },
    { "loop of 1/4 beat", 1000, 16, 120000, .25, 0, 0 }, { "loop of 1/4 beat, call 6000 = the loop", 6000, 16, 120000, .25, 0, 0 }, { "loop of 1/4 beat, call 8192", 8192, 16, 120000, .25, 0, 0 },
  };
  rate = 48000; long total = 48000 * 60; double *out = malloc(8 * total); long long *want = malloc(8 * total); char *on = malloc(total);
  printf("case\tcall\tgrid\tBPM"); for (int f = 0; f < FORMS; f++) printf("\t%s", FORM[f]); puts("\t(samples with a wrong step while playing / strikes missing or too many)");
  for (int c = 0; c < (int)(sizeof cases / sizeof *cases); c++) { Case k = cases[c]; printf("%s\t%ld\t%d\t%g", k.name, k.block, k.grid, k.bpm / 1000.0);
    for (int f = 0; f < FORMS; f++) { init(); I D = (I)60000 * 48000 * 8; /* one sample is bpm * 8 */ I one = (I)k.bpm * 8, pos = 0, len = (I)(k.loop_len * 8) * (D / 8); int playing = 0, told = 0; unsigned r = 7;
      for (long n = 0; n < total;) { long left = k.block < total - n ? k.block : total - n;
        /* at the head of a call of the host: stops, starts and jumps */
        long call_no = n / k.block; if (!n) playing = 1; else if (k.stops && call_no % 97 == 0) playing = !playing;
        if (k.jumps && call_no % 53 == 0) { r = r * 1103515245u + 12345u; pos = (I)((r >> 16) % 64) * (D / 4); }
        while (left > 0) { long m = left; if (playing && len) { I to = (len - pos + one - 1) / one; if (to < m) m = (long)to; }
          int ev = playing != told ? (playing ? (pos ? 2 : 1) : 0) : -1; told = playing;
          call(f, clapped(pos, D, 1), k.bpm / 1000.0, ev, out + n, m);
          for (long i = 0; i < m; i++) { want[n + i] = (long long)((pos + (playing ? one * i : 0)) * k.grid / D); on[n + i] = playing; }
          n += m; left -= m; if (playing) { pos += one * m; if (len && pos >= len) pos -= len; } } }
      long wrong = 0, sg = 0, sw = 0; for (long n = 0; n < total; n++) { long long s = step_of(f, out[n], k.grid); if (on[n]) { wrong += s != want[n]; if (n) { sg += s != step_of(f, out[n - 1], k.grid); sw += want[n] != want[n - 1]; } } }
      printf("\t%ld / %+ld", wrong, sg - sw); }
    puts(""); }
  return 0; }
