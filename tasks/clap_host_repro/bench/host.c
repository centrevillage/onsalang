/* M10-04: a CLAP host that measures. No sound, no window: it calls process() of one plugin as fast as it can.
 * usage: host <library> <plugin id> <block> <every> <moved> <mode> <seconds> <reps>
 *   every   a change of the parameters at each <every> frames (0: none). One event for each moved parameter.
 *           with the mode letter r: at the first and the last frame of each call instead, as REAPER 7.86 sends a moving automation
 *   moved   how many parameters move together (the first ones of the plugin)
 *   mode    letters: c the host clears the exception flags before each call, n the input is noise, s one burst of noise and then
 *           silence (the tail is what is timed), t as s, but one run that prints each half second: ns a sample, subnormal outputs, - nothing
 * One line: ns a sample (least, median), ns a call of process (median), a hash of the output. The event lists and the input are made
 * before the clock starts. An instrument (a note port) gets eight held notes, one of them played again each 6000 frames. */
#define _GNU_SOURCE
#include <clap/entry.h>
#include <clap/events.h>
#include <clap/ext/audio-ports.h>
#include <clap/ext/note-ports.h>
#include <clap/ext/params.h>
#include <clap/factory/plugin-factory.h>
#include <clap/plugin.h>
#include <clap/process.h>
#include <dlfcn.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#if defined(__x86_64__)
#include <xmmintrin.h>
static void clear_flags(void) { _mm_setcsr(_mm_getcsr() & ~0x3fu); }
static void raise_inexact(void) { _mm_setcsr(_mm_getcsr() | 0x20u); }
#else
static void clear_flags(void) { uint64_t x; __asm__ volatile("mrs %0, fpsr" : "=r"(x)); x &= ~(uint64_t)0x9f; __asm__ volatile("msr fpsr, %0" :: "r"(x)); }
static void raise_inexact(void) { uint64_t x; __asm__ volatile("mrs %0, fpsr" : "=r"(x)); x |= 0x10; __asm__ volatile("msr fpsr, %0" :: "r"(x)); }
#endif

enum { RATE = 48000, MAXCH = 2, NOTE_EVERY = 6000 };
static const void* no_ext(const clap_host_t* h, const char* id) { (void)h; (void)id; return NULL; }
static void nop(const clap_host_t* h) { (void)h; }
static const clap_host_t host = { CLAP_VERSION_INIT, NULL, "bench", "onsa", "", "1", no_ext, nop, nop, nop };

typedef union { clap_event_header_t h; clap_event_param_value_t v; clap_event_note_t n; } Ev;
typedef struct { const Ev* e; uint32_t n; } List;
static uint32_t in_size(const clap_input_events_t* l) { return ((const List*)l->ctx)->n; }
static const clap_event_header_t* in_get(const clap_input_events_t* l, uint32_t i) { return &((const List*)l->ctx)->e[i].h; }
static bool out_push(const clap_output_events_t* l, const clap_event_header_t* e) { (void)l; (void)e; return true; }

static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC_RAW, &t); return (double)t.tv_sec * 1e9 + (double)t.tv_nsec; }
static int less(const void* a, const void* b) { double x = *(const double*)a, y = *(const double*)b; return (x > y) - (x < y); }

int main(int argc, char** argv) {
  if (argc != 9) { fprintf(stderr, "usage: host <library> <id> <block> <every> <moved> <mode> <seconds> <reps>\n"); return 2; }
  const uint32_t block = (uint32_t)atoi(argv[3]), every = (uint32_t)atoi(argv[4]);
  uint32_t moved = (uint32_t)atoi(argv[5]);
  const char* mode = argv[6];
  const int clear = strchr(mode, 'c') != NULL, trace = strchr(mode, 't') != NULL, tail = trace || strchr(mode, 's') != NULL;
  const int reps = atoi(argv[8]), ends = strchr(mode, 'r') != NULL;
  void* lib = dlopen(argv[1], RTLD_NOW | RTLD_LOCAL);
  if (!lib) { fprintf(stderr, "%s\n", dlerror()); return 2; }
  const clap_plugin_entry_t* entry = (const clap_plugin_entry_t*)dlsym(lib, "clap_entry");
  if (!entry || !entry->init(argv[1])) return 3;
  const clap_plugin_factory_t* f = entry->get_factory(CLAP_PLUGIN_FACTORY_ID);
  const clap_plugin_t* p = f->create_plugin(f, &host, argv[2]);
  if (!p || !p->init(p)) return 3;
  const clap_plugin_audio_ports_t* ports = p->get_extension(p, CLAP_EXT_AUDIO_PORTS);
  const clap_plugin_note_ports_t* notes = p->get_extension(p, CLAP_EXT_NOTE_PORTS);
  const clap_plugin_params_t* params = p->get_extension(p, CLAP_EXT_PARAMS);
  clap_audio_port_info_t info;
  uint32_t chans[2] = { 0, 0 };
  for (int d = 0; d < 2; d++) if (ports->count(p, d == 0) && ports->get(p, 0, d == 0, &info)) chans[d] = info.channel_count;
  const int inst = notes && notes->count(p, true) > 0;
  clap_param_info_t pi[64];
  uint32_t np = params ? params->count(p) : 0;
  if (moved > np) moved = np;
  for (uint32_t i = 0; i < np && i < 64; i++) params->get_info(p, i, &pi[i]);

  const uint32_t frames = ((uint32_t)(atof(argv[7]) * RATE) / block) * block, calls = frames / block;
  float* in = calloc((size_t)frames * MAXCH, sizeof *in);
  float* out = calloc((size_t)frames * MAXCH, sizeof *out);
  uint32_t r = 2463534242u;
  for (uint32_t i = 0; i < frames * MAXCH; i++) { r ^= r << 13; r ^= r >> 17; r ^= r << 5; in[i] = 0.5f * ((float)(r >> 8) / 8388608.0f - 1.0f); }
  if (tail) memset(in, 0, (size_t)frames * MAXCH * sizeof *in);

  /* The events of every call, in the order of time. */
  size_t cap = (every ? (size_t)(ends ? calls * 2 : frames / every + 1) * moved : 0) + (inst ? (size_t)(frames / NOTE_EVERY + 1) * 2 + 16 : 0) + 1;
  Ev* ev = calloc(cap, sizeof *ev);
  List* lists = calloc(calls, sizeof *lists);
  size_t n = 0;
  uint32_t step = 0;
  for (uint32_t c = 0; c < calls; c++) {
    lists[c].e = &ev[n];
    const size_t n0 = n;
    for (uint32_t t = 0; t < block; t++) {
      const uint32_t at = c * block + t;
      if (every && (ends ? t == 0 || t == block - 1 : at % every == 0)) {
        const uint32_t k = ++step % 64;
        const double x = 0.25 + 0.5 * (k < 32 ? k : 64 - k) / 32.0;
        for (uint32_t i = 0; i < moved; i++) {
          clap_event_param_value_t* v = &ev[n++].v;
          *v = (clap_event_param_value_t){ { sizeof *v, t, CLAP_CORE_EVENT_SPACE_ID, CLAP_EVENT_PARAM_VALUE, 0 }, pi[i].id, NULL, -1, -1, -1, -1,
                                           pi[i].min_value + (pi[i].max_value - pi[i].min_value) * x };
        }
      }
      if (inst && (at < 8 || at % NOTE_EVERY == 0)) {
        const uint32_t j = at < 8 ? at : (at / NOTE_EVERY) % 8;
        for (int on = at < 8; on < 2; on++) {
          clap_event_note_t* e = &ev[n++].n;
          *e = (clap_event_note_t){ { sizeof *e, t, CLAP_CORE_EVENT_SPACE_ID, on ? CLAP_EVENT_NOTE_ON : CLAP_EVENT_NOTE_OFF, 0 }, -1, 0, 0, (int16_t)(48 + 5 * j), 0.8 };
        }
      }
    }
    lists[c].n = (uint32_t)(n - n0);
  }

  double* times = calloc((size_t)reps, sizeof *times);
  uint64_t h = 1469598103934665603u;
  for (int rep = 0; rep < reps + 1; rep++) { /* the first run warms up */
    if (!p->activate(p, RATE, 1, block)) return 3;
    p->start_processing(p);
    clap_audio_buffer_t ab = { 0 }, bb = { 0 };
    float *ip[MAXCH], *op[MAXCH];
    ab.data32 = ip; ab.channel_count = chans[0];
    bb.data32 = op; bb.channel_count = chans[1];
    const clap_output_events_t oe = { NULL, out_push };
    clap_input_events_t ie = { NULL, in_size, in_get };
    clap_process_t q = { 0 };
    q.steady_time = -1; q.frames_count = block; q.in_events = &ie; q.out_events = &oe;
    q.audio_inputs = chans[0] ? &ab : NULL; q.audio_inputs_count = chans[0] != 0;
    q.audio_outputs = &bb; q.audio_outputs_count = 1;
    if (tail) { /* one second of noise first, not timed */
      float* b = calloc((size_t)block * MAXCH, sizeof *b);
      const List none = { ev, 0 };
      ie.ctx = (void*)&none;
      for (uint32_t c = 0; c < RATE / block + 1; c++) {
        for (uint32_t i = 0; i < block * MAXCH; i++) { r ^= r << 13; r ^= r >> 17; r ^= r << 5; b[i] = 0.5f * ((float)(r >> 8) / 8388608.0f - 1.0f); }
        for (uint32_t ch = 0; ch < MAXCH; ch++) { ip[ch] = b + ch * block; op[ch] = out + ch * frames; }
        p->process(p, &q);
      }
      free(b);
    }
    raise_inexact(); /* as the audio thread of a host that has computed anything (REAPER: at every call) */
    const double t0 = now();
    double part = t0;
    for (uint32_t c = 0; c < calls; c++) {
      ie.ctx = &lists[c];
      for (uint32_t ch = 0; ch < MAXCH; ch++) { ip[ch] = in + ch * frames + c * block; op[ch] = out + ch * frames + c * block; }
      if (clear) clear_flags();
      p->process(p, &q);
      if (trace && rep && (c + 1) % (RATE / 2 / block) == 0) {
        const double x = now();
        const uint32_t len = RATE / 2 / block * block, from = (c + 1) * block - len;
        uint32_t small = 0;
        for (uint32_t ch = 0; ch < chans[1]; ch++) for (uint32_t i = 0; i < len; i++) {
          uint32_t u; memcpy(&u, out + ch * frames + from + i, 4); u &= 0x7fffffffu; small += u && u < 0x800000u;
        }
        printf("%.2f/%u ", (x - part) / len, small);
        part = now();
      }
    }
    const double t = now() - t0;
    if (rep) times[rep - 1] = t;
    p->stop_processing(p);
    p->deactivate(p);
  }
  for (size_t i = 0; i < (size_t)frames * chans[1]; i++) { uint32_t u; memcpy(&u, &out[i], 4); h = (h ^ u) * 1099511628211u; }
  uint32_t sub = 0;
  for (size_t i = 0; i < (size_t)frames * chans[1]; i++) { uint32_t u; memcpy(&u, &out[i], 4); u &= 0x7fffffffu; sub += u && u < 0x800000u; }
  qsort(times, (size_t)reps, sizeof *times, less);
  printf("%.3f %.3f %.1f %016llx %u\n", times[0] / frames, times[reps / 2] / frames, times[reps / 2] / calls, (unsigned long long)h, sub);
  p->destroy(p);
  entry->deinit();
  return 0;
}
