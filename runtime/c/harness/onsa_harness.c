/* Copyright (c) 2026 centrevillage
 * SPDX-License-Identifier: MIT-0 */
/* onsa_harness.c: the loop of onsa_harness.h, the same for every package.
 *
 * A message is COBS(type u8, seq u8, payload, crc32 u32) and a zero byte, all
 * little-endian. The computer sends one request at a time and asks again with
 * the same seq when the reply is damaged or lost. The last reply is kept, so
 * a request never runs twice.
 */
#include "onsa_harness.h"

#include <string.h>

#if defined(__BYTE_ORDER__) && __BYTE_ORDER__ != __ORDER_LITTLE_ENDIAN__
#error "onsa_harness.c needs a little-endian machine"
#endif

/* One call of `process`. The sample pointers are one per channel, inputs and outputs in declaration order. */
typedef struct onsa__h_call {
  const void* params;
  const void* events;
  uint32_t len;
  void* const* in;
  void* const* out;
  uint32_t frames;
} onsa__h_call;

typedef struct onsa__h_impl {
  const char* name;
  uint32_t size, align, bulk_size, bulk_align;
  int (*init)(void* s, void* bulk, float rate);
  void (*reset)(void* s);
  uint32_t (*latency)(const void* s);
  int (*process)(void* s, const onsa__h_call* c);
} onsa__h_impl;

typedef struct onsa__h_flow {
  const char* path;
  const onsa__h_impl* impls; /* the generated one first */
  uint32_t impl_count;
  /* From the packed form of a message to the types of the header. NULL without params or events. */
  const uint8_t* (*params)(void* to, const uint8_t* p);
  const uint8_t* (*event)(void* events, uint32_t i, const uint8_t* p);
  /* The bytes of a sample of each channel. */
  const uint8_t* in;
  const uint8_t* out;
  uint32_t in_count, out_count;
} onsa__h_flow;

#define ONSA__H_GUARD 32 /* unwritten bytes on each side of a memory block */

#include "onsa__harness_flows.h"

enum { HELLO = 1, FLOW, INIT, PROCESS, RESET, REPLY = 0x80, ERROR = 0xff };
enum { NULL_PARAMS = 1, IN_PLACE = 2, SHIFTED = 4, HOST_FTZ = 8, ROUND_UP = 16, CROSS = 32, SHARED_INPUTS = 64 };
enum { WROTE_STATE = 1, WROTE_BULK = 2, WROTE_OUTPUT = 4, WROTE_INPUT = 8, FP_CHANGED = 16 };
enum { UNKNOWN = 1, RANGE = 2, SIZE = 3 };
enum { INSTANCES = 3, FILL = 0xA5 };
#define FRAMES ONSA_HARNESS_MAX_FRAMES
#define EVENTS ONSA_HARNESS_MAX_EVENTS

/* ---- the floating-point environment of a host ---------------------------- */
/* Start some calls rounding up with the invalid flag already set. */
#if defined(__x86_64__) || defined(__i386__) || defined(_M_X64) || defined(_M_IX86)
#include <xmmintrin.h>
#define FTZ_BITS 0x8040u
#define UP_INVALID ((1u << 14) | 1u)
#define FP_BASE 0x1f80u /* mask all exceptions */
static uint32_t fp_get(void) { return _mm_getcsr(); }
static void fp_set(uint32_t x) { _mm_setcsr(x); }
#elif defined(__aarch64__)
#define FTZ_BITS (1u << 24)
#define UP_INVALID ((1u << 22) | (UINT64_C(1) << 32))
#define FP_BASE 0u
static uint64_t fp_get(void) {
  uint64_t control, status;
  __asm__ volatile("mrs %0, fpcr" : "=r"(control) :: "memory");
  __asm__ volatile("mrs %0, fpsr" : "=r"(status) :: "memory");
  return control | (status << 32);
}
static void fp_set(uint64_t x) {
  __asm__ volatile("msr fpcr, %0" :: "r"(x & UINT32_MAX) : "memory");
  __asm__ volatile("msr fpsr, %0" :: "r"(x >> 32) : "memory");
}
#elif defined(__arm__) && defined(__ARM_FP)
#define FTZ_BITS (1u << 24)
#define UP_INVALID ((1u << 22) | 1u)
#define FP_BASE 0u
static uint32_t fp_get(void) {
  uint32_t x;
  __asm__ volatile("vmrs %0, fpscr" : "=r"(x) :: "memory");
  return x;
}
static void fp_set(uint32_t x) { __asm__ volatile("vmsr fpscr, %0" :: "r"(x) : "memory"); }
#else
#define FTZ_BITS 0u
#define UP_INVALID 0u
#define FP_BASE 0u
static uint32_t fp_get(void) { return 0; }
static void fp_set(uint32_t x) { (void)x; }
#endif

static uint64_t host_fp(uint32_t flags) {
  fp_set(FP_BASE | (flags & HOST_FTZ ? FTZ_BITS : 0) | (flags & ROUND_UP ? UP_INVALID : 0));
  return fp_get();
}

/* ---- messages ------------------------------------------------------------ */
static uint8_t rx[64 + ONSA__H_PARAMS + EVENTS * ONSA__H_EVENT + FRAMES * ONSA__H_IN];
static uint8_t tx[1024 + FRAMES * ONSA__H_OUT];
static size_t tx_len;
static int tx_full;
static int last_seq = -1;

static uint32_t crc32(const uint8_t* p, size_t n) {
  uint32_t c = ~0u;
  while (n-- != 0) {
    c ^= *p++;
    for (int i = 0; i < 8; i++) c = (c >> 1) ^ (0xEDB88320u & (0u - (c & 1u)));
  }
  return ~c;
}

/* 1: a message, 0: a damaged one, -1: the line is closed */
static int receive(size_t* len) {
  size_t n = 0;
  int code = 0xff, left = 0, bad = 0, any = 0;
  for (;;) {
    int c = onsa_harness_recv();
    if (c < 0) return -1;
    if (c == 0) break;
    any = 1;
    if (left != 0) {
      left--;
    } else {
      int zero = code != 0xff;
      code = c;
      left = c - 1;
      if (!zero) continue;
      c = 0;
    }
    if (n < sizeof rx) rx[n++] = (uint8_t)c;
    else bad = 1;
  }
  if (!any || left != 0 || bad || n < 6) return 0;
  uint32_t want;
  memcpy(&want, rx + n - 4, 4);
  *len = n - 4;
  return crc32(rx, n - 4) == want;
}

static void transmit(void) {
  uint8_t block[255];
  size_t i = 0;
  do {
    size_t k = 0;
    while (i + k < tx_len && k < 254 && tx[i + k] != 0) k++;
    block[0] = (uint8_t)(k + 1);
    memcpy(block + 1, tx + i, k);
    onsa_harness_send(block, k + 1);
    i += k;
    if (k == 254 && i == tx_len) break;
    if (k < 254) i++; /* the zero, or the end */
  } while (i <= tx_len);
  block[0] = 0;
  onsa_harness_send(block, 1);
}

static const uint8_t *rp, *rend;

static uint32_t get(size_t n) {
  uint32_t v = 0;
  if ((size_t)(rend - rp) < n) n = 0;
  memcpy(&v, rp, n);
  rp += n;
  return v;
}

static void put(const void* p, size_t n) {
  if (n > sizeof tx - 4 - tx_len) { /* reserve the CRC */
    tx_full = 1;
    return;
  }
  memcpy(tx + tx_len, p, n);
  tx_len += n;
}

static void put32(uint32_t v) { put(&v, 4); }

static void put_text(const char* s) {
  size_t n = strlen(s);
  if (n > 200) n = 200;
  put32((uint32_t)n);
  put(s, n);
}

/* ---- the instances and their guards -------------------------------------- */
static struct {
  const onsa__h_flow* flow;
  const onsa__h_impl* f;
  uint8_t *s, *bulk;
  uint32_t host;
} inst[INSTANCES];
static onsa__h_state state_mem[INSTANCES];
static onsa__h_bulk bulk_mem[INSTANCES];
static onsa__h_params params_mem;
static onsa__h_events events_mem;
static union {
  double align;
  uint8_t b[2 * ONSA__H_GUARD + 8 * FRAMES + 8];
} in_mem[ONSA__H_CHANNELS_IN], out_mem[ONSA__H_CHANNELS_OUT];

/* Aligned to `align` and no better: the contract promises no more. */
static uint8_t* place(uint8_t* p, uint32_t align) {
  uintptr_t a = (uintptr_t)p + ONSA__H_GUARD, twice = 2 * (uintptr_t)align;
  return (uint8_t*)((a + twice - 1) / twice * twice + align);
}

static int untouched(const uint8_t* p, size_t n) {
  while (n-- != 0)
    if (*p++ != FILL) return 0;
  return 1;
}

static int sides_untouched(const uint8_t* p, size_t n) {
  return untouched(p - ONSA__H_GUARD, ONSA__H_GUARD) && untouched(p + n, ONSA__H_GUARD);
}

static uint32_t guards(uint32_t k) {
  uint32_t g = 0;
  if (!sides_untouched(inst[k].s, inst[k].f->size)) g |= WROTE_STATE;
  if (inst[k].bulk != NULL && !sides_untouched(inst[k].bulk, inst[k].f->bulk_size)) g |= WROTE_BULK;
  return g;
}

/* ---- requests ------------------------------------------------------------ */
static uint32_t hello(void) {
  put32(2); /* the version of the messages */
  put(onsa__h_hash, 8);
  put32(FRAMES);
  put32(EVENTS);
  put32(FTZ_BITS != 0);
  put32(onsa_harness_clock_hz);
  put32(ONSA__H_FLOWS);
#if defined(__clang__)
  put_text(__VERSION__);
#elif defined(__GNUC__)
  put_text("GCC " __VERSION__);
#else
  put_text("unknown");
#endif
  return 0;
}

static uint32_t flow(void) {
  uint32_t i = get(4);
  if (i >= ONSA__H_FLOWS) return RANGE;
  const onsa__h_flow* f = &onsa__h_flows[i];
  put_text(f->path);
  put32(f->impl_count);
  for (uint32_t k = 0; k < f->impl_count; k++) {
    put32(f->impls[k].size);
    put32(f->impls[k].align);
    put32(f->impls[k].bulk_size);
    put_text(f->impls[k].name);
  }
  return 0;
}

/* Check the first call before latency gets a chance to restore the host. */
static void result(uint32_t k, int status, uint64_t fp, uint32_t g, int latency) {
  if (fp_get() != fp) g |= FP_CHANGED;
  uint32_t delay = 0;
  if (latency) {
    fp_set(fp);
    delay = inst[k].f->latency(inst[k].s);
    if (fp_get() != fp) g |= FP_CHANGED;
  }
  put32((uint32_t)status);
  put32(g | guards(k));
  put32(delay);
}

static uint32_t init(void) {
  uint32_t k = get(1), i = get(4), impl = get(4), bits = get(4);
  float rate;
  memcpy(&rate, &bits, 4);
  if (k >= INSTANCES || i >= ONSA__H_FLOWS || impl >= onsa__h_flows[i].impl_count) return RANGE;
  const onsa__h_impl* f = &onsa__h_flows[i].impls[impl];
  memset(&state_mem[k], FILL, sizeof state_mem[k]);
  memset(&bulk_mem[k], FILL, sizeof bulk_mem[k]);
  inst[k].flow = &onsa__h_flows[i];
  inst[k].f = f;
  inst[k].s = place(state_mem[k].b, f->align);
  inst[k].bulk = f->bulk_size != 0 ? place(bulk_mem[k].b, f->bulk_align) : NULL;
  inst[k].host = rate == 44100 ? ROUND_UP : 0;
  uint64_t fp = host_fp(inst[k].host);
  int status = f->init(inst[k].s, inst[k].bulk, rate);
  result(k, status, fp, 0, 1);
  return 0;
}

static uint32_t reset(void) {
  uint32_t k = get(1);
  if (k >= INSTANCES || inst[k].f == NULL) return RANGE;
  uint64_t fp = host_fp(inst[k].host);
  inst[k].f->reset(inst[k].s);
  put32(guards(k) | (fp_get() != fp ? FP_CHANGED : 0));
  return 0;
}

static uint32_t process(void) {
  uint32_t k = get(1), flags = get(1), frames = get(4), count = get(4);
  if (k >= INSTANCES || inst[k].f == NULL || frames > FRAMES || count > EVENTS) return RANGE;
  const onsa__h_flow* f = inst[k].flow;
  if (count != 0 && f->event == NULL) return RANGE;
  const uint32_t ins = f->in_count, outs = f->out_count;
  if (ins > ONSA__H_CHANNELS_IN || outs > ONSA__H_CHANNELS_OUT) return RANGE;
  void *in[ONSA__H_CHANNELS_IN] = {NULL}, *out[ONSA__H_CHANNELS_OUT];
  const uint8_t* sent[ONSA__H_CHANNELS_IN] = {NULL};

  if (f->params != NULL && !(flags & NULL_PARAMS)) rp = f->params(&params_mem, rp);
  memset(&events_mem, 0, sizeof events_mem);
  for (uint32_t i = 0; i < count; i++) rp = f->event(&events_mem, i, rp);
  /* A sample pointer is aligned to its element only. */
  for (uint32_t c = 0; c < outs; c++) {
    memset(&out_mem[c], FILL, sizeof out_mem[c]);
    out[c] = out_mem[c].b + ONSA__H_GUARD + (flags & SHIFTED ? f->out[c] : 0);
  }
  /* Rotate the longer side so that even a single output can alias a later input.
   * With only F32 and F64, equal widths mean equal element types. */
  if (flags & IN_PLACE) {
    uint8_t used[ONSA__H_CHANNELS_OUT] = {0};
    uint32_t offset = flags & CROSS ? frames : 0;
    for (uint32_t i = 0; i < ins; i++) {
      uint32_t c = (i + (ins > outs ? offset : 0)) % ins;
      for (uint32_t k2 = 0; k2 < outs; k2++) {
        uint32_t j = (k2 + (ins <= outs ? offset : 0)) % outs;
        if (!used[j] && f->in[c] == f->out[j]) {
          used[j] = 1;
          in[c] = out[j];
          break;
        }
      }
    }
  }
  for (uint32_t c = 0; c < ins; c++) {
    size_t n = (size_t)frames * f->in[c];
    if ((size_t)(rend - rp) < n) return SIZE;
    memset(&in_mem[c], FILL, sizeof in_mem[c]);
    if (!in[c]) {
      in[c] = in_mem[c].b + ONSA__H_GUARD + (flags & SHIFTED ? f->in[c] : 0);
      sent[c] = rp;
    }
    if (flags & SHARED_INPUTS) {
      for (uint32_t j = 0; j < c; j++)
        if (f->in[c] == f->in[j]) { in[c] = in[j]; break; }
    }
    memcpy(in[c], rp, n);
    rp += n;
  }
  if (rp != rend) return SIZE;

  onsa__h_call c = {flags & NULL_PARAMS ? NULL : (const void*)&params_mem, &events_mem, count, in, out, frames};
  uint64_t fp = host_fp(flags);
  uint32_t start = onsa_harness_clock();
  int status = inst[k].f->process(inst[k].s, &c);
  uint32_t time = onsa_harness_clock() - start, g = 0;
  for (uint32_t i = 0; i < outs; i++)
    if (!sides_untouched(out[i], (size_t)frames * f->out[i])) g |= WROTE_OUTPUT;
  for (uint32_t i = 0; i < ins; i++)
    if (sent[i] != NULL && memcmp(in[i], sent[i], (size_t)frames * f->in[i]) != 0) g |= WROTE_INPUT;
  result(k, status, fp, g, status != 0);
  put32(time);
  for (uint32_t i = 0; i < outs; i++) put(out[i], (size_t)frames * f->out[i]);
  return 0;
}

void onsa_harness_serve(void) {
  size_t n = 0;
  for (;;) {
    int r = receive(&n);
    if (r < 0) return;
    if (r == 0) continue; /* the computer asks again */
    uint8_t type = rx[0], seq = rx[1];
    if (type == HELLO || seq != last_seq) {
      static uint32_t (*const handlers[])(void) = {NULL, hello, flow, init, process, reset};
      uint8_t head[2] = {(uint8_t)(type | REPLY), seq};
      uint32_t error = UNKNOWN;
      rp = rx + 2;
      rend = rx + n;
      tx_len = 0;
      tx_full = 0;
      put(head, 2);
      uint64_t before = fp_get();
      if (type >= HELLO && type <= RESET) error = handlers[type]();
      fp_set(before);
      if (tx_full) error = RANGE;
      if (error != 0) {
        head[0] = ERROR;
        tx_len = 0;
        put(head, 2);
        put32(error);
      }
      uint32_t crc = crc32(tx, tx_len);
      memcpy(tx + tx_len, &crc, 4);
      tx_len += 4;
      last_seq = seq;
    }
    transmit();
  }
}
