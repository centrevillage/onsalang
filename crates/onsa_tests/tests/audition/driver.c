// The C caller of tests/audition.rs (M7-01 U4). One translation unit that uses the public headers of
// the packages built by `audition` (`headers.h`, written by the test). It prints one line per call:
// `<case> <status> <words>`, the bits of each value; an event as `<pos>:<bits>`.
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#include "headers.h"

// The state is memory of the caller (§14.2). No bulk region: the target of `audition` has none.
#define STATE(T, P)                                                  \
  _Static_assert(P##_BULK_SIZE == 0, "bulk");                        \
  static _Alignas(P##_ALIGN) unsigned char mem[P##_SIZE + 1];        \
  T* s = (T*)(void*)mem

// A function that the header must not declare: these would clash with its declaration.
// No `_new` (no `Alloc`); no `_params_default` where an input has no `@param`.
static const int play_knob_new = 0, play_acc_new = 0;
static const int play_knob_params_default = 0, play_det_params_default = 0, play_tick_params_default = 0;

static void words(const char* id, int status, const void* values, size_t n) {
  printf("%s %d", id, status);
  for (size_t i = 0; i < n; i++) {
    uint32_t w;
    memcpy(&w, (const unsigned char*)values + 4 * i, 4);
    printf(" %08x", (unsigned)w);
  }
  printf("\n");
}

static void events(const char* id, int status, const void* data, uint32_t len) {
  printf("%s %d", id, status);
  for (uint32_t i = 0; i < len && i < 8; i++) {
    uint32_t w[2];
    memcpy(w, (const unsigned char*)data + 8 * i, 8);
    printf(" %u:%08x", (unsigned)w[0], (unsigned)w[1]);
  }
  printf("\n");
}

static void knob(void) {
  STATE(play_knob, PLAY_KNOB);
  _Static_assert(sizeof(play_knob_params) == 12 && offsetof(play_knob_params, gain) == 0 &&
                     offsetof(play_knob_params, inv) == 4 && offsetof(play_knob_params, add) == 8,
                 "params");
  words("knob", play_knob_init(s, NULL, 48000.0f), NULL, 0);
  play_knob_params p;
  memset(&p, 0, sizeof p);
  p.gain = 0.5f, p.inv = false, p.add = 3;
  const float a[2] = {1.0f, 2.0f}, b[2] = {4.0f, -2.0f}, c[2] = {1.0f, 0.25f}, d[1] = {8.0f};
  float y[2] = {-1.0f, -1.0f};
  int status = play_knob_process(s, &p, a, y, 2);
  words("knob", status, y, 2);
  status = play_knob_process(s, NULL, b, y, 2);
  words("knob", status, y, 2);
  p.gain = 2.0f, p.inv = true, p.add = 1;
  status = play_knob_process(s, &p, c, y, 2);
  words("knob", status, y, 2);
  status = play_knob_process(s, NULL, d, y, 1);
  words("knob", status, y, 1);
}

static void det(void) {
  STATE(play_det, PLAY_DET);
  words("det", play_det_init(s, NULL, 48000.0f), NULL, 0);
  play_det_params p = {2.0f};
  play_det_out_event data[8];
  play_det_events_out out = {data, 8, 99};
  const float a[4] = {0.0f, 1.0f, 0.0f, 3.0f}, b[2] = {5.0f, 0.0f};
  int status = play_det_process(s, &p, a, &out, 4);
  events("det", status, data, out.len);
  status = play_det_process(s, NULL, b, &out, 2);
  events("det", status, data, out.len);
}

static void tick(void) {
  STATE(play_tick, PLAY_TICK);
  words("tick", play_tick_init(s, NULL, 48000.0f), NULL, 0);
  play_tick_params p = {7};
  play_tick_out_event data[8];
  play_tick_events_out out = {data, 8, 99};
  int status = play_tick_process(s, &p, &out, 8);
  events("tick", status, data, out.len);
  status = play_tick_process(s, NULL, &out, 3);
  events("tick", status, data, out.len);
  p.v = 9;
  status = play_tick_process(s, &p, &out, 3);
  events("tick", status, data, out.len);
}

static void acc(void) {
  STATE(play_acc, PLAY_ACC);
  const play_acc_config cfg = {10.0f};
  words("acc", play_acc_init(s, NULL, &cfg, 48000.0f), NULL, 0);
  play_acc_event ev[3];
  memset(ev, 0, sizeof ev);
  ev[0].pos = 1, ev[0].input = PLAY_ACC_EV_ADD, ev[0].v.add = 0.5f;
  ev[1].pos = 1, ev[1].input = PLAY_ACC_EV_BUMP;
  ev[2].pos = 3, ev[2].input = PLAY_ACC_EV_ADD, ev[2].v.add = 0.25f;
  const float a[4] = {1.0f, 2.0f, 3.0f, 4.0f}, b[2] = {5.0f, 6.0f}, c[2] = {1.0f, 1.0f};
  float sum[4], last[4], both[8];
  const play_acc_out out = {sum, last};
#define ACC(N, STATUS)                        \
  memcpy(both, sum, (N) * sizeof(float));     \
  memcpy(both + (N), last, (N) * sizeof(float)); \
  words("acc", STATUS, both, 2 * (N))
  int status = play_acc_process(s, ev, 3, a, &out, 4);
  ACC(4, status);
  status = play_acc_process(s, NULL, 0, b, &out, 2);
  ACC(2, status);
  play_acc_reset(s);
  ev[0].pos = 0, ev[0].input = PLAY_ACC_EV_BUMP;
  status = play_acc_process(s, ev, 1, c, &out, 2);
  ACC(2, status);
}

static void lp(void) {
  STATE(play_lp_, PLAY_LP_);
  words("lp_", play_lp__init(s, NULL, 48000.0f), NULL, 0);
  const float a[3] = {1.0f, 1.0f, 1.0f};
  float y[3];
  int status = play_lp__process(s, a, y, 3);
  words("lp_", status, y, 3);
}

static void x(void) {
  STATE(play_x, PLAY_X);
  words("x", play_x_init(s, NULL, 48000.0f), NULL, 0);
  const float a[3] = {2.0f, -1.0f, 4.0f};
  float y[3];
  int status = play_x_process(s, a, y, 3);
  words("x", status, y, 3);
}

static void solo(void) {
  STATE(play_solo, PLAY_SOLO);
  words("solo", play_solo_init(s, NULL, 48000.0f), NULL, 0);
  const float a[2] = {1.0f, 2.0f};
  float y[2];
  int status = play_solo_process(s, a, y, 2);
  words("solo", status, y, 2);
}

static void boom(void) {
  STATE(play_boom, PLAY_BOOM);
  words("boom", play_boom_init(s, NULL, 48000.0f), NULL, 0);
  const uint32_t a[2] = {1, 2}, b[3] = {4, 0, 5}, c[1] = {1}, d[2] = {1, 1};
  uint32_t y[3] = {77, 77, 77};
  int status = play_boom_process(s, a, y, 2);
  words("boom", status, y, 2);
  status = play_boom_process(s, b, y, 3);
  words("boom", status, y, 3);
  y[0] = 77;
  status = play_boom_process(s, c, y, 1);
  words("boom", status, y, 1);
  play_boom_reset(s);
  status = play_boom_process(s, d, y, 2);
  words("boom", status, y, 2);
}

// The manifest has a target with `strict-ftz`, `bulk` and the prefix `vc_`: none of the three is used.
static void tiny(void) {
  STATE(play_tiny, PLAY_TINY);
  words("tiny", play_tiny_init(s, NULL, 48000.0f), NULL, 0);
  const float a[3] = {0x1p-126f, 0.0f, 0.0f};
  float y[3];
  int status = play_tiny_process(s, a, y, 3);
  words("tiny", status, y, 3);
}

int main(void) {
  (void)play_knob_new, (void)play_acc_new;
  (void)play_knob_params_default, (void)play_det_params_default, (void)play_tick_params_default;
  knob();
  det();
  tick();
  acc();
  lp();
  x();
  solo();
  boom();
  tiny();
  return 0;
}
