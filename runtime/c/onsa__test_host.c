/* One render per request. The driver starts a new host after a panic. */
#define _XOPEN_SOURCE 700
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

void onsa__test_render(uint32_t flow);
static FILE* reply;

void onsa__test_read(void* p, size_t size, size_t n) {
  if (fread(p, size, n, stdin) != n) _Exit(4);
}
void onsa__test_write(const void* p, size_t size, size_t n) {
  /* A reply has variable length (events, enum arms). End its chunks with zero. */
  uint64_t bytes = (uint64_t)size * n;
  if (bytes && (fwrite(&bytes, 8, 1, reply) != 1 || fwrite(p, size, n, reply) != n)) _Exit(4);
}
static void flush(void) {
  uint64_t end = 0;
  if (fwrite(&end, 8, 1, reply) != 1 || fflush(reply) || ferror(reply)) _Exit(4);
}
void onsa__test_panic(const char* msg, const char* file, uint32_t line) {
  uint32_t one = 1, n = (uint32_t)strlen(msg), m = (uint32_t)strlen(file);
  onsa__test_write(&one, 4, 1);
  onsa__test_write(&n, 4, 1);
  onsa__test_write(msg, 1, n);
  onsa__test_write(&m, 4, 1);
  onsa__test_write(file, 1, m);
  onsa__test_write(&line, 4, 1);
  flush();
  _Exit(75);
}

static void stop(int sig) { _Exit(sig == SIGALRM ? 77 : 76); }

int main(void) {
  reply = fdopen(dup(STDOUT_FILENO), "w");
  if (!reply || !freopen("/dev/null", "w", stdout)) return 4;
  static char alt[65536];
  stack_t st = {.ss_sp = alt, .ss_size = sizeof alt};
  struct sigaction sa = {.sa_handler = stop, .sa_flags = SA_ONSTACK};
  if (sigaltstack(&st, NULL) || sigemptyset(&sa.sa_mask) || signal(SIGPIPE, SIG_IGN) == SIG_ERR) return 4;
  const int sigs[] = {SIGSEGV, SIGBUS, SIGILL, SIGFPE, SIGTRAP, SIGABRT, SIGALRM};
  for (size_t i = 0; i < sizeof sigs / sizeof *sigs; i++)
    if (sigaction(sigs[i], &sa, NULL)) return 4;
  for (;;) {
    uint32_t flow;
    size_t n = fread(&flow, 1, sizeof flow, stdin);
    if (n != sizeof flow) return n == 0 && !ferror(stdin) ? 0 : 4;
    alarm(60);
    onsa__test_render(flow);
    flush();
    alarm(0);
  }
}
