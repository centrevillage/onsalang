/* A small CLAP host: plays from `start` beats at a constant tempo and prints where each step begins, for the two channels of beat.steps.
 * usage: clap_drive <plugin.clap> <rate> <tempo in thousandths> <grid> <block> <seconds> <round|floor|ceil>
 * The place of a call is what the header of CLAP says: round(2^31 * beats). */
#include <clap/clap_min.h>
#include <dlfcn.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static const void *ext(const clap_host_t *h, const char *id) { (void)h; (void)id; return NULL; }
static void nop(const clap_host_t *h) { (void)h; }
static clap_event_param_value_t pv; static int has;
static uint32_t isize(const clap_input_events_t *l) { (void)l; return (uint32_t)has; }
static const clap_event_header_t *iget(const clap_input_events_t *l, uint32_t i) { (void)l; (void)i; return &pv.header; }
static bool push(const clap_output_events_t *l, const clap_event_header_t *e) { (void)l; (void)e; return true; }
int main(int argc, char **argv) {
  if (argc < 8) return 2;
  void *lib = dlopen(argv[1], RTLD_NOW); if (!lib) { puts(dlerror()); return 1; }
  const clap_plugin_entry_t *en = dlsym(lib, "clap_entry"); en->init(argv[1]);
  const clap_plugin_factory_t *f = en->get_factory(CLAP_PLUGIN_FACTORY_ID);
  static const clap_host_t host = { CLAP_VERSION_INIT, NULL, "h", "v", "u", "1", ext, nop, nop, nop };
  const clap_plugin_t *p = f->create_plugin(f, &host, f->get_plugin_descriptor(f, 0)->id); p->init(p);
  const long rate = atol(argv[2]), bpm = atol(argv[3]), grid = atol(argv[4]), block = atol(argv[5]);
  const long long total = (long long)(atof(argv[6]) * rate);
  p->activate(p, rate, 1, block); p->start_processing(p);
  const clap_plugin_params_t *pp = p->get_extension(p, CLAP_EXT_PARAMS);
  clap_param_info_t pi; pp->get_info(p, 0, &pi);
  pv = (clap_event_param_value_t){ { sizeof pv, 0, 0, CLAP_EVENT_PARAM_VALUE, 0 }, pi.id, NULL, -1, -1, -1, -1, grid }; has = 1;
  float *L = calloc(total + block, 4), *R = calloc(total + block, 4);
  clap_input_events_t in = { NULL, isize, iget }; clap_output_events_t out = { NULL, push };
  for (long long n = 0; n < total; n += block) {
    double beats = (double)n * (bpm / 1000.0) / 60 / rate, fx = beats * 2147483648.0;
    long long pos = argv[7][0] == 'r' ? llround(fx) : (long long)(argv[7][0] == 'f' ? floor(fx) : ceil(fx));
    clap_event_transport_t t = { { sizeof t, 0, 0, CLAP_EVENT_TRANSPORT, 0 }, CLAP_TRANSPORT_HAS_TEMPO | CLAP_TRANSPORT_HAS_BEATS_TIMELINE | CLAP_TRANSPORT_HAS_TIME_SIGNATURE | CLAP_TRANSPORT_IS_PLAYING, pos };
    t.tempo = bpm / 1000.0; t.tsig_num = 4; t.tsig_denom = 4;
    float *ch[2] = { L + n, R + n }; clap_audio_buffer_t ob = { ch, NULL, 2, 0, 0 };
    clap_process_t pr = { n, (uint32_t)block, &t, NULL, &ob, 0, 1, &in, &out };
    p->process(p, &pr); has = 0;
  }
  /* The exact place of step m is m * 60000 * rate / (bpm * grid). */
  const char *name[2] = { "add (A)", "mul+ahead (D)" };
  for (int c = 0; c < 2; c++) {
    float *x = c ? R : L; long steps = 0, on = 0, late = 0, early = 0, lateon = 0;
    for (long long m = 1;; m++) {
      __int128 num = (__int128)m * 60000 * rate, den = (__int128)bpm * grid;
      long long want = (long long)((num + den - 1) / den); if (want >= total - 2) break;
      int exact = num % den == 0; steps++; on += exact;
      long long at = want; while (at > 0 && x[at - 1] >= m + 1) at--; while (x[at] < m + 1) at++;
      if (at > want) { late++; lateon += exact; if (late <= 3) printf("  %s: step %lld should begin at %lld, begins at %lld\n", name[c], m, want, at); }
      if (at < want) early++;
    }
    printf("%s: %ld steps, %ld exactly on a sample, late %ld (of those on a sample %ld), early %ld\n", name[c], steps, on, late, lateon, early);
  }
  p->stop_processing(p); p->deactivate(p); p->destroy(p); return 0;
}
