/* Counts the steps that begin late or early, and those whose first sample depends on how the host cuts the calls.
 * Runs the C that Onsa made of the forms (pkg/heads.onsa). usage: count <seconds>
 *
 * The exact place of step m is p = m * 60000 * rate / (bpm * grid) samples (a fraction of whole numbers); the right first sample is ceil(p).
 *   on      : p is a whole number (the step begins exactly on a sample)
 *   late    : the first sample where the form has reached step m comes after ceil(p)
 *   early   : it comes before ceil(p)
 *   differs : the first sample is not the same for all the ways to cut the calls (CUTS)
 *   again   : a sample where the step goes back (a sequencer that looks for a change of the step strikes again) */
#include "pkg/target/lib/bt_beat.h"
#include <math.h>
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static const long RATES[] = { 44100, 48000, 96000 };
/* thousandths of a BPM */
static const long BPMS[] = { 40000, 60000, 72000, 80000, 85000, 90000, 97000, 100000, 104000, 110000, 113000, 120000, 123000, 125000, 128000, 133000,
  140000, 144000, 150000, 160000, 174000, 180000, 200000, 240000, 92500, 97300, 113700, 120050, 133330, 174600 };
static const long CUTS[] = { 64, 128, 441, 512, 1000, 1024, 0 }; /* 0: any size from 1 to 1024 */
static const int GRIDS[] = { 4, 16, 3, 6, 5, 7, 11 };
#define N(a) (int)(sizeof(a) / sizeof *(a))
enum { FORMS = 7, HOSTS = 3 };
static const char *FORM[FORMS] = { "A add", "B add+ahead (Kobo)", "C mul", "D mul+ahead", "E own count", "F own+ahead", "I ticks" };
static const char *HOST[HOSTS] = { "double", "clap round", "clap floor" };
typedef struct { long long steps, on, late, lateon, early, differs, differon, again; } Tally;
static Tally tally[FORMS][HOSTS][N(GRIDS)];
static Tally at120[FORMS][HOSTS][N(GRIDS)][N(CUTS)];
static pthread_mutex_t lock = PTHREAD_MUTEX_INITIALIZER;
static int next_job; static double seconds;

static double place(int host, long long n, long bpm, long rate) {
  double x = (double)n * (bpm / 1000.0) / 60 / rate;
  return host == 0 ? x : (host == 1 ? round(x * 2147483648.0) : floor(x * 2147483648.0)) / 2147483648.0;
}
#define RUN(f) { bt_##f *s = malloc(1024); if (bt_##f##_init(s, NULL, (float)rate)) abort(); \
  bt_##f##_event ev = { 0, 0, { .t = 1 } }; unsigned r = 12345; \
  for (long long n = 0; n < total;) { long k = cut ? cut : 1 + (long)((r = r * 1103515245u + 12345u) >> 16) % 1024; if (k > total - n) k = total - n; \
    bt_##f##_params p = { place(host, n, bpm, rate), bpm / 1000.0 }; if (bt_##f##_process(s, &p, n ? NULL : &ev, n ? 0 : 1, out + n, k)) abort(); n += k; } free(s); }
#include <stddef.h>
static void run(int form, int host, long rate, long bpm, long cut, long long total, double *out) {
  switch (form) { case 0: RUN(fa) break; case 1: RUN(fb) break; case 2: RUN(fc) break; case 3: RUN(fd) break; case 4: RUN(fe) break; case 5: RUN(ff) break; default: RUN(fi) }
}
static inline long long step_of(int form, double b, int g) {
  if (form == 6) { __int128 v = (__int128)(long long)b * g; return (long long)(v >= 0 ? v / 20643840 : -((-v + 20643839) / 20643840)); }
  return (long long)floor(b * g);
}
static void *work(void *u) {
  (void)u;
  double *out = NULL; int *first[N(CUTS)] = { 0 };
  for (;;) {
    int j = __atomic_fetch_add(&next_job, 1, __ATOMIC_RELAXED);
    if (j >= N(RATES) * N(BPMS) * HOSTS * FORMS) break;
    long rate = RATES[j % N(RATES)]; int q = j / N(RATES); int bi = q % N(BPMS); q /= N(BPMS); int host = q % HOSTS, form = q / HOSTS;
    long bpm = BPMS[bi]; long long total = (long long)(seconds * rate);
    out = realloc(out, total * 8); Tally t[N(GRIDS)] = { 0 };
    long most = (long)(seconds * bpm / 60000 * 16) + 8;
    for (int c = 0; c < N(CUTS); c++) {
      first[c] = realloc(first[c], sizeof(int) * most * N(GRIDS)); Tally one[N(GRIDS)] = { 0 };
      run(form, host, rate, bpm, CUTS[c], total, out);
      for (int g = 0; g < N(GRIDS); g++) {
        for (long m = 1;; m++) {
          __int128 num = (__int128)m * 60000 * rate, den = (__int128)bpm * GRIDS[g]; long long want = (long long)((num + den - 1) / den);
          if (want >= total - 2) { first[c][g * most + m] = -1; break; }
          int on = num % den == 0; long long at = want;
          if (step_of(form, out[at], GRIDS[g]) < m) while (step_of(form, out[at], GRIDS[g]) < m) at++; else while (at > 0 && step_of(form, out[at - 1], GRIDS[g]) >= m) at--;
          one[g].steps++; one[g].on += on; one[g].late += at > want; one[g].lateon += at > want && on; one[g].early += at < want; first[c][g * most + m] = (int)at;
        }
      }
      for (long long n = 1; n < total; n++) if (out[n] < out[n - 1]) for (int g = 0; g < N(GRIDS); g++) one[g].again += step_of(form, out[n], GRIDS[g]) < step_of(form, out[n - 1], GRIDS[g]);
      if (rate == 48000 && bpm == 120000) { pthread_mutex_lock(&lock); for (int g = 0; g < N(GRIDS); g++) at120[form][host][g][c] = one[g]; pthread_mutex_unlock(&lock); }
      for (int g = 0; g < N(GRIDS); g++) { t[g].steps += one[g].steps; t[g].on += one[g].on; t[g].late += one[g].late; t[g].lateon += one[g].lateon; t[g].early += one[g].early; t[g].again += one[g].again; }
    }
    for (int g = 0; g < N(GRIDS); g++) for (long m = 1; first[0][g * most + m] >= 0; m++) {
      int d = 0; for (int c = 1; c < N(CUTS); c++) d |= first[c][g * most + m] != first[0][g * most + m];
      t[g].differs += d; __int128 num = (__int128)m * 60000 * rate, den = (__int128)bpm * GRIDS[g]; t[g].differon += d && num % den == 0;
    }
    pthread_mutex_lock(&lock);
    for (int g = 0; g < N(GRIDS); g++) { Tally *a = &tally[form][host][g]; a->steps += t[g].steps; a->on += t[g].on; a->late += t[g].late; a->lateon += t[g].lateon; a->early += t[g].early; a->differs += t[g].differs; a->differon += t[g].differon; a->again += t[g].again; }
    pthread_mutex_unlock(&lock);
  }
  return NULL;
}
int main(int argc, char **argv) {
  seconds = argc > 1 ? atof(argv[1]) : 60; pthread_t th[4];
  for (int i = 0; i < 4; i++) pthread_create(&th[i], NULL, work, NULL);
  for (int i = 0; i < 4; i++) pthread_join(th[i], NULL);
  printf("# %d rates, %d tempos, %d cuts, %g s each; steps counted over all the cuts, differs over the songs (steps / %d)\n", N(RATES), N(BPMS), N(CUTS), seconds, N(CUTS));
  printf("form\thost\tgrid\tsteps\ton\tlate\tlate_on\tearly\tdiffers\tdiffers_on\tagain\n");
  for (int f = 0; f < FORMS; f++) for (int h = 0; h < HOSTS; h++) for (int g = 0; g < N(GRIDS); g++) { Tally *a = &tally[f][h][g];
    printf("%s\t%s\t%d\t%lld\t%lld\t%lld\t%lld\t%lld\t%lld\t%lld\t%lld\n", FORM[f], HOST[h], GRIDS[g], a->steps, a->on, a->late, a->lateon, a->early, a->differs, a->differon, a->again); }
  printf("\n# 48000 Hz, 120 BPM, late of steps, by cut\nform\thost\tgrid\tsteps"); for (int c = 0; c < N(CUTS); c++) printf("\t%ld", CUTS[c]); puts("");
  for (int f = 0; f < FORMS; f++) for (int h = 0; h < HOSTS; h++) for (int g = 0; g < N(GRIDS); g++) { printf("%s\t%s\t%d\t%lld", FORM[f], HOST[h], GRIDS[g], at120[f][h][g][0].steps); for (int c = 0; c < N(CUTS); c++) printf("\t%lld", at120[f][h][g][c].late); puts(""); }
  return 0;
}
