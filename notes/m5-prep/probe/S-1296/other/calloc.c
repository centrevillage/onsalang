/* S-1296: what all-bits-zero (calloc) gives for each kind of element in C. */
#define _POSIX_C_SOURCE 200809L
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <signal.h>
#include <setjmp.h>

typedef struct Mode { uint8_t tag; } Mode;             /* Onsa enum Mode { Off, Low, High } */
typedef struct OptU8 { uint8_t tag; union { struct { uint8_t f0; } v_Some; } u; } OptU8;
typedef struct Mix { float gain; bool on; int32_t n; } Mix;
typedef uint32_t (*FnU32)(uint32_t);
typedef struct Elem { float f; int32_t i; bool b; uint32_t c; Mode m; OptU8 o; Mix mix; FnU32 fn; float arr[3]; } Elem;

static sigjmp_buf jb;
static void on_segv(int s) { (void)s; siglongjmp(jb, 1); }

int main(int argc, char **argv) {
  size_t n = (size_t)(argc > 1 ? atoi(argv[1]) : 2);
  Elem *e = calloc(n, sizeof(Elem));
  if (!e) return 1;
  uint32_t fb; memcpy(&fb, &e[1].f, 4);
  printf("f = %g (bits %08x, signbit %d)\n", e[1].f, fb, (int)(fb >> 31));
  printf("i = %d, b = %d, c = %u\n", e[1].i, (int)e[1].b, e[1].c);
  printf("m.tag = %u (Off), o.tag = %u (None)\n", e[1].m.tag, e[1].o.tag);
  printf("mix = { %g, %d, %d }\n", e[1].mix.gain, (int)e[1].mix.on, e[1].mix.n);
  printf("fn == NULL: %d\n", e[1].fn == NULL);
  printf("arr = [%g, %g, %g]\n", e[1].arr[0], e[1].arr[1], e[1].arr[2]);
  signal(SIGSEGV, on_segv);
  if (sigsetjmp(jb, 1) == 0) {
    uint32_t r = e[1].fn(1);
    printf("call returned %u\n", r);
  } else {
    printf("call through the zero function pointer: SIGSEGV\n");
  }
  free(e);
  return 0;
}
