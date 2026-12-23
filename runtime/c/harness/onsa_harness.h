/* Copyright (c) 2026 centrevillage
 * SPDX-License-Identifier: MIT-0 */
/* onsa_harness.h: the board side of `onsa test --against`.
 *
 * `onsa build --harness` writes this file with a table of the exported flows.
 * Compile onsa_harness.c, the generated C, the tuned C and a port.
 * Use the flags at the top of the generated C (including -ffp-contract=off)
 * for the tuned C too. The port supplies the functions below and calls onsa_harness_serve. On a computer
 * onsa_harness_pc.c is the port (standard input and output).
 */
#ifndef ONSA_HARNESS_H
#define ONSA_HARNESS_H

#include <stddef.h>
#include <stdint.h>

#ifndef ONSA_HARNESS_MAX_FRAMES
#define ONSA_HARNESS_MAX_FRAMES 256
#endif
#ifndef ONSA_HARNESS_MAX_EVENTS
#define ONSA_HARNESS_MAX_EVENTS 32
#endif

#ifdef __cplusplus
extern "C" {
#endif

/* Supplied by the port. */
int onsa_harness_recv(void);                           /* wait for a byte; -1 when the line is closed */
void onsa_harness_send(const uint8_t* data, size_t n); /* wait until `data` is taken; a message ends with a zero byte */
uint32_t onsa_harness_clock(void);                     /* a counter that may wrap around; 0 when there is none */
extern const uint32_t onsa_harness_clock_hz;

/* Answers requests until the line is closed. Never speaks first. */
void onsa_harness_serve(void);

#ifdef __cplusplus
}
#endif

#endif /* ONSA_HARNESS_H */
