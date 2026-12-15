/* S-1296: calloc against malloc and a fill loop (the shape of `T.default()` that is not all bits zero, or `Buf.filled`). */
#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef struct Note { float f; float g; uint8_t on; } Note;

static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec + t.tv_nsec * 1e-9; }

int main(int argc, char **argv) {
  size_t n = (size_t)(argc > 1 ? atol(argv[1]) : 48000);
  int reps = 2000;
  volatile float sink = 0;
  double t0 = now();
  for (int r = 0; r < reps; r++) { float *b = calloc(n, sizeof *b); b[r % n] += 1; sink += b[(r * 7) % n]; free(b); }
  double t1 = now();
  for (int r = 0; r < reps; r++) { float *b = malloc(n * sizeof *b); for (size_t i = 0; i < n; i++) b[i] = 1.0f; sink += b[(r * 7) % n]; free(b); }
  double t2 = now();
  Note v = { 440.0f, 0.5f, 1 };
  for (int r = 0; r < reps; r++) { Note *b = malloc(n * sizeof *b); for (size_t i = 0; i < n; i++) b[i] = v; sink += b[(r * 7) % n].f; free(b); }
  double t3 = now();
  for (int r = 0; r < reps; r++) { Note *b = calloc(n, sizeof *b); sink += b[(r * 7) % n].f; free(b); }
  double t4 = now();
  printf("n=%zu: calloc F32 %.1f us, malloc+fill F32 %.1f us, malloc+fill Note %.1f us, calloc Note %.1f us\n", n,
         (t1 - t0) / reps * 1e6, (t2 - t1) / reps * 1e6, (t3 - t2) / reps * 1e6, (t4 - t3) / reps * 1e6);
  return (int)sink & 0;
}
