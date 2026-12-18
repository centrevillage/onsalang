#pragma once
#include "onsa.h"
#if ONSA_ABI_VERSION != 1
#error "const_call_const_call.h needs ONSA_ABI_VERSION 1"
#endif
#ifdef __cplusplus
extern "C" {
#endif

/* flow `const_call.scaled` */
#define CONST_CALL_SCALED_SIZE      2   /* bytes of the fast region (spec §12.4) */
#define CONST_CALL_SCALED_BULK_SIZE 0   /* bytes of the bulk region */
#define CONST_CALL_SCALED_ALIGN     1
#define CONST_CALL_SCALED_BULK_ALIGN 1
#define CONST_CALL_SCALED_PARAM_COUNT 0

typedef struct const_call_scaled const_call_scaled;   /* the state (fast region); opaque */
typedef struct const_call_scaled_params { uint8_t onsa_empty; } const_call_scaled_params;

/* Memory is the caller's: `s` has CONST_CALL_SCALED_SIZE bytes aligned to CONST_CALL_SCALED_ALIGN.
 * `bulk` has CONST_CALL_SCALED_BULK_SIZE bytes aligned to CONST_CALL_SCALED_BULK_ALIGN (NULL allowed when size is 0).
 * Keep it at the same address for the state's lifetime. Do not share it or copy a state with bulk. */
/* 0: ok, 1: `init` panicked (panic = "poison" only), 2: required `bulk` is NULL.
 * On failure the state is left uninitialized: `process` returns 1 and `reset` does nothing until `init` succeeds (spec §14.2, S-27). */
int  const_call_scaled_init(const_call_scaled* s, void* bulk, float sample_rate);
void const_call_scaled_reset(const_call_scaled* s);   /* clears `_poisoned`; no effect on an uninitialized instance */
void const_call_scaled_params_default(const_call_scaled_params* p);
/* 0: ok, 1: poisoned or uninitialized, 2: overlapping buffers that are not an in-place pair (an in-place pair
 * is an input and an output of the same element type at the same pointer). On 1 and 2 all outputs are zero. */
int  const_call_scaled_process(const_call_scaled* s, const const_call_scaled_params* p, const float* x, float* out, uint32_t frames);

#ifdef __cplusplus
}
#endif
