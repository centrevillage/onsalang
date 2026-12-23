/* Copyright (c) 2026 centrevillage
 * SPDX-License-Identifier: MIT-0 */
/* onsa_harness_pc.c: the port of onsa_harness.h for a computer. */
#if !defined(_WIN32) && !defined(_POSIX_C_SOURCE)
#define _POSIX_C_SOURCE 200809L
#endif
#include "onsa.h"
#include "onsa_harness.h"

#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#ifdef _WIN32
#include <fcntl.h>
#include <io.h>
#endif

int onsa_harness_recv(void) { return getchar(); }

void onsa_harness_send(const uint8_t* data, size_t n) {
  fwrite(data, 1, n, stdout);
  if (n != 0 && data[n - 1] == 0) fflush(stdout);
}

const uint32_t onsa_harness_clock_hz = 1000000000u;

uint32_t onsa_harness_clock(void) {
  struct timespec t;
#ifdef CLOCK_MONOTONIC
  if (clock_gettime(CLOCK_MONOTONIC, &t) != 0) return 0;
#else
  timespec_get(&t, TIME_UTC);
#endif
  return (uint32_t)((uint64_t)t.tv_sec * 1000000000u + (uint64_t)t.tv_nsec);
}

/* For panic = "reset" (onsa.h). */
void onsa_reset_hook(void) { _Exit(1); }

int main(void) {
#ifdef _WIN32
  _setmode(_fileno(stdin), _O_BINARY);
  _setmode(_fileno(stdout), _O_BINARY);
#endif
  onsa_harness_serve();
  return 0;
}
