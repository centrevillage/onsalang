#pragma once
#include "onsa.h"
#if ONSA_ABI_VERSION != 1
#error "g_export_fn_modes.h needs ONSA_ABI_VERSION 1"
#endif
#ifdef __cplusplus
extern "C" {
#endif

/* 0: ok, 1: panic (out is not written).
 * The host must provide correct Span lengths and non-NULL pointers.
 * Each inout range must be disjoint from all other pointer arguments.
 * These conditions are not checked. Violations have undefined behavior. */
int g_f(uint32_t x, uint32_t* y, float* z, uint32_t z_len, const uint8_t* w, uint32_t w_len, uint32_t n, uint32_t* out);

#ifdef __cplusplus
}
#endif
