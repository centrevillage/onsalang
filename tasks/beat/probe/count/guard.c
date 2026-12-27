/* How far to look ahead. The formula of the form D (heads.onsa), in C, at the samples around each step only.
 * Tempos 20.0 to 300.0 by 0.1, 6 rates, cuts 128, 441, 1000, a minute each, grids 4 16 3 6 5; the place of a call as CLAP gives it (round, floor) and as a double.
 * usage: guard */
#include <math.h>
#include <pthread.h>
#include <stdio.h>
static const long RATES[] = { 44100, 48000, 88200, 96000, 176400, 192000 };
static const long CUTS[] = { 128, 441, 1000 };
static const int GRIDS[] = { 4, 16, 3, 6, 5 };
/* in samples; the last two are in steps, added in the comparison: floor(beat * grid + g) */
static const double AHEAD[] = { 0, 1e-6, 1e-5, 1e-4, 1e-3, 1e-2, 0.25, 0.5, 1e-6, 1e-9, 0x1p-30 };
#define N(a) (int)(sizeof(a) / sizeof *(a))
#define STEPS 8 /* AHEAD from here on: in steps */
#define BEATS 10 /* this one: in beats, added to the beat */
typedef struct { long long steps, on, late, early, differs; } T;
static T sum[3][N(AHEAD)]; static int next_b = 200; static pthread_mutex_t lock = PTHREAD_MUTEX_INITIALIZER;
static inline double beat_at(int host, long long n, long cut, double bpm, long rate, double ahead) {
  long long h = n / cut * cut; double x = (double)h * bpm / 60 / rate;
  if (host) x = (host == 1 ? round(x * 2147483648.0) : floor(x * 2147483648.0)) / 2147483648.0;
  return x + ((double)(n - h) + ahead) * (bpm / (60.0 * rate));
}
static void *work(void *u) { (void)u;
  T t[3][N(AHEAD)] = { 0 };
  for (int b; (b = __atomic_fetch_add(&next_b, 1, __ATOMIC_RELAXED)) <= 3000;) for (int r = 0; r < N(RATES); r++) { long rate = RATES[r]; double bpm = b / 10.0;
    for (int g = 0; g < N(GRIDS); g++) { int grid = GRIDS[g]; long last = (long)(b / 600.0 * 60 * grid);
      for (long m = 1; m <= last; m++) { long long num = (long long)m * 600 * rate, den = (long long)b * grid, want = (num + den - 1) / den; int on = num % den == 0;
        for (int h = 0; h < 3; h++) for (int a = 0; a < N(AHEAD); a++) { double s = a < STEPS ? AHEAD[a] : 0, e = a < STEPS ? 0 : a == BEATS ? AHEAD[a] * grid : AHEAD[a]; int d0 = 0, diff = 0;
          for (int c = 0; c < N(CUTS); c++) {
            int d = floor(beat_at(h, want, CUTS[c], bpm, rate, s) * grid + e) < m ? 1 : want > 0 && floor(beat_at(h, want - 1, CUTS[c], bpm, rate, s) * grid + e) >= m ? -1 : 0;
            t[h][a].late += d > 0; t[h][a].early += d < 0; if (!c) d0 = d; else diff |= d != d0;
          }
          t[h][a].differs += diff;
          t[h][a].steps++; t[h][a].on += on; } } } }
  pthread_mutex_lock(&lock); for (int h = 0; h < 3; h++) for (int a = 0; a < N(AHEAD); a++) { T *x = &sum[h][a], *y = &t[h][a]; x->steps += y->steps; x->on += y->on; x->late += y->late; x->early += y->early; x->differs += y->differs; } pthread_mutex_unlock(&lock); return NULL; }
int main(void) { pthread_t th[4]; for (int i = 0; i < 4; i++) pthread_create(&th[i], NULL, work, NULL); for (int i = 0; i < 4; i++) pthread_join(th[i], NULL);
  const char *H[] = { "double", "clap round", "clap floor" };
  printf("host\tahead\tsteps\ton\tlate\tearly\tdiffers\n");
  for (int h = 0; h < 3; h++) for (int a = 0; a < N(AHEAD); a++) printf("%s\t%g %s\t%lld\t%lld\t%lld\t%lld\t%lld\n", H[h], AHEAD[a], a < STEPS ? "samples" : a == BEATS ? "beats" : "steps", sum[h][a].steps, sum[h][a].on, sum[h][a].late, sum[h][a].early, sum[h][a].differs); }
