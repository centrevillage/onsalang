// tools §2. The driver writes state bytes and output bits in the order read by hot_swap.rs.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "headers.h"

typedef unsigned char Byte;
typedef struct {
  const char *id;
  Byte *state;
  size_t size;
  int (*call)(void *, const float *, float *, unsigned);
} Flow;

#define FLOW(name, T, P, id)                                                    \
  _Static_assert(P##_BULK_SIZE == 0, "bulk");                                   \
  static _Alignas(P##_ALIGN) Byte name##_mem[P##_SIZE + 1];                     \
  static int name##_call(void *s, const float *x, float *y, unsigned n) {        \
    return n ? T##_process(s, x, y, n) : T##_init(s, NULL, 48000.0f);           \
  }                                                                             \
  static Flow name = {id, name##_mem, P##_SIZE, name##_call}

typedef struct { unsigned old, dest, size; long long below; const unsigned *ready; } Copy;
typedef struct { const char *from, *to; const Copy *copies; unsigned len; } Map;

// c_map writes the count followed by offsets into the old fast region.
static int ready(Flow a, const unsigned *flags) {
  for (unsigned i = 1; i <= flags[0]; i++) if (!a.state[flags[i]]) return 0;
  return 1;
}

static void apply(Flow a, Flow b, Map m) {
  if (!m.from || strcmp(a.id, m.from) || strcmp(b.id, m.to)) return;
  for (unsigned i = 0; i < m.len; i++) {
    Copy c = m.copies[i];
    if (!ready(a, c.ready)) continue;
    const Byte *s = a.state + c.old;
    if (c.below >= 0) {
      uint64_t v = 0;
      for (unsigned j = c.size; j; j--) v = (v << 8) | s[j - 1];
      if (v >= (uint64_t)c.below) continue;
    }
    memcpy(b.state + c.dest, s, c.size);
  }
}

static void guards(void) {
  Byte x[] = {7, 8}, y[] = {1, 2};
  Flow a = {.id = "A", .state = x}, b = {.id = "B", .state = y};
  unsigned none[] = {0};
  Copy rows[] = {{0, 0, 1, 8, none}, {1, 1, 1, 8, none}};
  Map m = {"stale", "B", rows, 2};
  apply(a, b, m);
  if (y[0] != 1 || y[1] != 2) exit(2);
  m.from = "A";
  apply(a, b, m);
  if (y[0] != 7 || y[1] != 2) exit(3);
}

static void run(Flow f, unsigned t, unsigned n) {
  const float input[] = {-1, 1, 3, 3, -1};
  float x[12], y[12];
  if (!n) memset(f.state, 0xa5, f.size);
  for (unsigned i = 0; i < n; i++) x[i] = input[(t+i) % 5];
  if (f.call(f.state, x, y, n)) exit(4);
  if (n) fwrite(f.state, 1, f.size, stdout);
  if (n == 1) fwrite(y, sizeof(float), 1, stdout);
}

static void trial(Flow a, Flow b, Map m, int fresh) {
  run(a, 0, 0);
  for (unsigned t = 0; t < 12; t++) run(a, t, 1);
  for (unsigned n = 11; n <= 12; n++) {
    run(a, 0, 0);
    run(a, 0, n);
    run(b, 0, 0);
    apply(a, b, m);
    fwrite(b.state, 1, b.size, stdout);
    for (unsigned t = n; t < n + 40; t++) {
      run(a, t, 1);
      run(b, t, 1);
    }
    if (fresh) {
      run(b, 0, 0);
      for (unsigned t = n; t < n + 40; t++) run(b, t, 1);
    }
  }
}
