/* clap_host.c - a CLAP host for the tests of the plugin of Onsa (M10-01 U1/t, spec 14.3, CLAP 1.2.10 headers).
 * usage: host <shared library of the plugin>; the commands come from stdin as words (any white space), the answers go to stdout.
 * Each command answers with lines that start with a tag, and ends with "done". Strings are written as hex of their bytes
 * ("~" is NULL, "-" is empty), so that any byte is exact. A float is 8 hex digits of its bits. A library that signals
 * (SIGSEGV, SIGABRT, ...) ends the host with the exit code from the shared driver preamble, with no crash report.
 *   descs                    -> count N, then desc I clap M.m.r id H name H vendor H version H features H,H url H manual H support H text H
 *   create <hex id>          -> instance K desc H   |   null  (create_plugin gave NULL)  |  init-false     (K is the current instance)
 *   select K                 -> select K           (the commands below act on the current instance)
 *   ports                    -> ports in N out M, then port in|out I id N name H flags N ch N type H pair N|~  (audio-ports, 14.3)
 *   activate <rate> <max>    -> activate 0|1       (min frames 1; the ports are scanned first, the buffers are made when it gave true)
 *   latency                  -> latency N changed C (latency.get; C counts clap_host_latency.changed of this instance, from its create)
 *   tail                     -> tail N             (tail.get)
 *   process <separate|inplace> <k> <n1> .. <nk> then, for each input port and channel, n1+..+nk hex words
 *                            -> process S1 .. Sk (the clap_process_status of each call), aliased I J (an input and an output port that
 *                               got one buffer, for each pair), out P C <hex words> (each output port and channel; the buffers are
 *                               filled with 7fc0dead first, so a sample the plugin did not write shows)
 *   reset | deactivate | destroy -> reset ok | deactivate ok | destroy ok  (start_processing is called with the first process,
 *                               stop_processing before deactivate; destroy ends what is open first; at the end of the input the
 *                               instances that are left are closed and destroyed)
 * The same buffer (inplace) is given only to a pair that the input port names in in_place_pair and that has the same channels. */
#include <clap/entry.h>
#include <clap/ext/audio-ports.h>
#include <clap/ext/latency.h>
#include <clap/ext/tail.h>
#include <clap/factory/plugin-factory.h>
#include <clap/plugin.h>
#include <clap/process.h>
#include <dlfcn.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAXI 8
#define MAXP 4
#define MAXC 2
#define MAXK 64
typedef struct {
  const clap_plugin_t *p;
  clap_host_t host;
  unsigned changed, in_ports, out_ports;
  int alive, active, processing;
  uint32_t max;
  int64_t steady;
  clap_audio_port_info_t port[2][MAXP];
  float *buf[2][MAXP][MAXC];
} Inst;

static Inst insts[MAXI];
static unsigned ninst, cur;

static void on_changed(const clap_host_t *h) { ((Inst *)h->host_data)->changed++; }
static const clap_host_latency_t host_latency = { on_changed };
static const void *host_ext(const clap_host_t *h, const char *id) {
  (void)h;
  return strcmp(id, CLAP_EXT_LATENCY) == 0 ? &host_latency : NULL;
}
static void host_nop(const clap_host_t *h) { (void)h; }
static uint32_t no_events(const clap_input_events_t *l) { (void)l; return 0; }
static const clap_event_header_t *no_event(const clap_input_events_t *l, uint32_t i) { (void)l; (void)i; return NULL; }
static bool refuse(const clap_output_events_t *l, const clap_event_header_t *e) { (void)l; (void)e; return false; }

static void hex(const char *s) {
  if (!s) { printf("~"); return; }
  if (!*s) { printf("-"); return; }
  for (; *s; s++) printf("%02x", (unsigned char)*s);
}
static char *unhex(const char *w) {
  size_t n = strlen(w) / 2;
  char *s = malloc(n + 1);
  for (size_t i = 0; i < n; i++) { unsigned v = 0; if (sscanf(w + 2 * i, "%2x", &v) != 1) v = 0; s[i] = (char)v; }
  s[n] = 0;
  return s;
}
static void features(const char *const *f) {
  if (!f) { printf("~"); return; }
  if (!*f) printf("-");
  for (; *f; f++) { hex(*f); if (f[1]) printf(","); }
}
static void desc_line(unsigned i, const clap_plugin_descriptor_t *d) {
  printf("desc %u clap %u.%u.%u id ", i, d->clap_version.major, d->clap_version.minor, d->clap_version.revision);
  hex(d->id); printf(" name "); hex(d->name); printf(" vendor "); hex(d->vendor); printf(" version "); hex(d->version);
  printf(" features "); features(d->features); printf(" url "); hex(d->url); printf(" manual "); hex(d->manual_url);
  printf(" support "); hex(d->support_url); printf(" text "); hex(d->description); printf("\n");
}

static const clap_plugin_factory_t *factory;
static const clap_plugin_audio_ports_t *ports_of(Inst *s) {
  return (const clap_plugin_audio_ports_t *)s->p->get_extension(s->p, CLAP_EXT_AUDIO_PORTS);
}
static int scan(Inst *s) {
  const clap_plugin_audio_ports_t *ap = ports_of(s);
  if (!ap) return 0;
  s->in_ports = ap->count(s->p, true);
  s->out_ports = ap->count(s->p, false);
  if (s->in_ports > MAXP || s->out_ports > MAXP) return 0;
  for (int d = 0; d < 2; d++)
    for (unsigned i = 0; i < (d ? s->in_ports : s->out_ports); i++)
      if (!ap->get(s->p, i, d == 1, &s->port[d][i]) || s->port[d][i].channel_count > MAXC) return 0;
  return 1;
}
/* index 0 of port[] is the output, 1 the input (the same d as above: d == 1 is input) */
static void print_ports(Inst *s) {
  printf("ports in %u out %u\n", s->in_ports, s->out_ports);
  for (int d = 1; d >= 0; d--)
    for (unsigned i = 0; i < (d ? s->in_ports : s->out_ports); i++) {
      const clap_audio_port_info_t *q = &s->port[d][i];
      printf("port %s %u id %u name ", d ? "in" : "out", i, q->id);
      hex(q->name);
      printf(" flags %u ch %u type ", q->flags, q->channel_count);
      hex(q->port_type);
      if (q->in_place_pair == CLAP_INVALID_ID) printf(" pair ~\n"); else printf(" pair %u\n", q->in_place_pair);
    }
}

static void do_process(Inst *s) {
  char mode[16];
  unsigned k, n[MAXK], total = 0;
  if (scanf(" %15s %u", mode, &k) != 2 || k > MAXK) exit(2);
  for (unsigned i = 0; i < k; i++) { if (scanf(" %u", &n[i]) != 1 || n[i] > s->max) exit(2); total += n[i]; }
  float *in[MAXP][MAXC], *out[MAXP][MAXC];
  for (unsigned p = 0; p < s->in_ports; p++)
    for (unsigned c = 0; c < s->port[1][p].channel_count; c++) {
      in[p][c] = malloc((total + 1) * sizeof(float));
      for (unsigned t = 0; t < total; t++) { unsigned w; if (scanf(" %x", &w) != 1) exit(2); memcpy(&in[p][c][t], &w, 4); }
    }
  for (unsigned p = 0; p < s->out_ports; p++)
    for (unsigned c = 0; c < s->port[0][p].channel_count; c++) out[p][c] = malloc((total + 1) * sizeof(float));
  int alias[MAXP];
  for (unsigned p = 0; p < s->in_ports; p++) {
    alias[p] = -1;
    for (unsigned j = 0; j < s->out_ports && strcmp(mode, "inplace") == 0; j++)
      if (s->port[1][p].in_place_pair == s->port[0][j].id && s->port[1][p].channel_count == s->port[0][j].channel_count) alias[p] = (int)j;
  }
  if (!s->processing) { if (!s->p->start_processing(s->p)) exit(2); s->processing = 1; }
  clap_input_events_t ie = { NULL, no_events, no_event };
  clap_output_events_t oe = { NULL, refuse };
  printf("process");
  unsigned at = 0;
  for (unsigned i = 0; i < k; at += n[i], i++) {
    float *ip[MAXP][MAXC], *op[MAXP][MAXC];
    clap_audio_buffer_t ib[MAXP], ob[MAXP];
    for (unsigned j = 0; j < s->out_ports; j++)
      for (unsigned c = 0; c < s->port[0][j].channel_count; c++) {
        op[j][c] = s->buf[0][j][c];
        for (unsigned t = 0; t < n[i]; t++) { uint32_t w = 0x7fc0dead; memcpy(&op[j][c][t], &w, 4); }
      }
    for (unsigned p = 0; p < s->in_ports; p++)
      for (unsigned c = 0; c < s->port[1][p].channel_count; c++) {
        ip[p][c] = alias[p] >= 0 ? op[alias[p]][c] : s->buf[1][p][c];
        memcpy(ip[p][c], &in[p][c][at], n[i] * sizeof(float));
      }
    for (unsigned p = 0; p < s->in_ports; p++) ib[p] = (clap_audio_buffer_t){ ip[p], NULL, s->port[1][p].channel_count, 0, 0 };
    for (unsigned j = 0; j < s->out_ports; j++) ob[j] = (clap_audio_buffer_t){ op[j], NULL, s->port[0][j].channel_count, 0, 0 };
    clap_process_t pr = { s->steady, n[i], NULL, s->in_ports ? ib : NULL, s->out_ports ? ob : NULL, s->in_ports, s->out_ports, &ie, &oe };
    printf(" %d", (int)s->p->process(s->p, &pr));
    s->steady += n[i];
    for (unsigned j = 0; j < s->out_ports; j++)
      for (unsigned c = 0; c < s->port[0][j].channel_count; c++) memcpy(&out[j][c][at], op[j][c], n[i] * sizeof(float));
  }
  printf("\n");
  for (unsigned p = 0; p < s->in_ports; p++) if (alias[p] >= 0) printf("aliased %u %d\n", p, alias[p]);
  for (unsigned j = 0; j < s->out_ports; j++)
    for (unsigned c = 0; c < s->port[0][j].channel_count; c++) {
      printf("out %u %u", j, c);
      for (unsigned t = 0; t < total; t++) { uint32_t w; memcpy(&w, &out[j][c][t], 4); printf(" %08x", w); }
      printf("\n");
      free(out[j][c]);
    }
  for (unsigned p = 0; p < s->in_ports; p++) for (unsigned c = 0; c < s->port[1][p].channel_count; c++) free(in[p][c]);
}

static void close_inst(Inst *s) {
  if (s->processing) s->p->stop_processing(s->p);
  if (s->active) {
    s->p->deactivate(s->p);
    for (int d = 0; d < 2; d++) for (unsigned i = 0; i < MAXP; i++) for (unsigned c = 0; c < MAXC; c++) { free(s->buf[d][i][c]); s->buf[d][i][c] = NULL; }
  }
  s->processing = s->active = 0;
}

int main(int argc, char **argv) {
  if (!onsa_driver_signals()) return 1;
  if (argc != 2) return 2;
  void *lib = dlopen(argv[1], RTLD_NOW);
  const clap_plugin_entry_t *entry = lib ? (const clap_plugin_entry_t *)dlsym(lib, "clap_entry") : NULL;
  if (!entry || !entry->init(argv[1])) { printf("no-entry\n"); return 3; }
  factory = (const clap_plugin_factory_t *)entry->get_factory(CLAP_PLUGIN_FACTORY_ID);
  if (!factory) { printf("no-factory\n"); return 3; }
  char w[512];
  while (scanf(" %511s", w) == 1) {
    Inst *s = &insts[cur];
    if (!strcmp(w, "descs")) {
      printf("count %u\n", factory->get_plugin_count(factory));
      for (unsigned i = 0; i < factory->get_plugin_count(factory); i++) desc_line(i, factory->get_plugin_descriptor(factory, i));
    } else if (!strcmp(w, "create")) {
      if (scanf(" %511s", w) != 1 || ninst == MAXI) return 2;
      char *id = unhex(w);
      s = &insts[ninst];
      s->host = (clap_host_t){ CLAP_VERSION_INIT, s, "onsa-test-host", "onsa", "", "1", host_ext, host_nop, host_nop, host_nop };
      s->p = factory->create_plugin(factory, &s->host, id);
      free(id);
      if (!s->p) printf("null\n");
      else if (!s->p->init(s->p)) printf("init-false\n");
      else { s->alive = 1; cur = ninst++; printf("instance %u desc ", cur); hex(s->p->desc->id); printf("\n"); }
    } else if (!strcmp(w, "select")) {
      if (scanf(" %u", &cur) != 1 || cur >= ninst) return 2;
      printf("select %u\n", cur);
    } else if (!s->alive) return 2;
    else if (!strcmp(w, "ports")) {
      if (!scan(s)) printf("no-ports\n"); else print_ports(s);
    } else if (!strcmp(w, "activate")) {
      double rate; unsigned max;
      if (scanf(" %lf %u", &rate, &max) != 2 || !scan(s)) return 2;
      s->max = max;
      s->active = s->p->activate(s->p, rate, 1, max);
      for (int d = 0; s->active && d < 2; d++)
        for (unsigned i = 0; i < (d ? s->in_ports : s->out_ports); i++)
          for (unsigned c = 0; c < s->port[d][i].channel_count; c++) s->buf[d][i][c] = malloc(max * sizeof(float));
      printf("activate %d\n", s->active);
    } else if (!strcmp(w, "latency")) {
      const clap_plugin_latency_t *e = (const clap_plugin_latency_t *)s->p->get_extension(s->p, CLAP_EXT_LATENCY);
      if (e) printf("latency %u changed %u\n", e->get(s->p), s->changed); else printf("latency none\n");
    } else if (!strcmp(w, "tail")) {
      const clap_plugin_tail_t *e = (const clap_plugin_tail_t *)s->p->get_extension(s->p, CLAP_EXT_TAIL);
      if (e) printf("tail %u\n", e->get(s->p)); else printf("tail none\n");
    } else if (!strcmp(w, "process")) {
      if (!s->active) return 2;
      do_process(s);
    } else if (!strcmp(w, "reset")) {
      if (!s->active) return 2;
      s->p->reset(s->p); printf("reset ok\n");
    } else if (!strcmp(w, "deactivate") || !strcmp(w, "destroy")) {
      close_inst(s);
      if (w[2] == 's') { s->p->destroy(s->p); s->alive = 0; }
      printf("%s ok\n", w);
    } else { printf("unknown %s\n", w); return 2; }
    printf("done\n");
    fflush(stdout);
  }
  for (unsigned i = 0; i < ninst; i++) if (insts[i].alive) { close_inst(&insts[i]); insts[i].p->destroy(insts[i].p); }
  entry->deinit();
  return 0;
}
