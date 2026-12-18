#pragma once
#include "onsa.h"
#if ONSA_ABI_VERSION != 1
#error "g_export_fn_modes.h needs ONSA_ABI_VERSION 1"
#endif
#ifdef __cplusplus
extern "C" {
#endif

uint32_t g_f(uint32_t x, uint32_t* y, float* z, uint32_t z_len, const uint8_t* w, uint32_t w_len, uint32_t n);

#ifdef __cplusplus
}
#endif
