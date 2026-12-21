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
#define CONST_CALL_SCALED_HOST_COUNT 0
#define CONST_CALL_SCALED_EVENT_IN_COUNT 0
#define CONST_CALL_SCALED_EVENT_OUT_KIND ONSA_EVENT_NONE
#define CONST_CALL_SCALED_OUT_EVENTS_PER_FRAME 0

typedef struct const_call_scaled const_call_scaled;   /* the state (fast region); opaque */

/* Memory is the caller's: `s` has CONST_CALL_SCALED_SIZE bytes aligned to CONST_CALL_SCALED_ALIGN.
 * `bulk` has CONST_CALL_SCALED_BULK_SIZE bytes aligned to CONST_CALL_SCALED_BULK_ALIGN (NULL allowed when size is 0).
 * Use character arrays (including struct or union members) or storage with no declared type (e.g. malloc).
 * Access bytes via character types, memcpy or assignment of a struct containing the array.
 * Keep it at the same address for the state's lifetime. Do not share it or copy a state with bulk. */
/* The state must not overlap the memory of any other argument (cfg, params, events, buffers). Not checked. */
/* While init, reset, process or free runs on a state, nothing else (the panic handler, an interrupt, another thread) may touch that state; latency may run beside reset and process. Not checked. */
/* 0: ok, 1: `init` panicked (panic = "poison" only).
 * The host must supply non-NULL `bulk` and `cfg` when required. This is not checked.
 * On failure the state is left uninitialized: `process` returns 1 and `reset` does nothing until `init` succeeds (spec §14.2, S-27). */
int  const_call_scaled_init(const_call_scaled* s, void* bulk, float sample_rate);
void const_call_scaled_reset(const_call_scaled* s);   /* back to the state after _init; no effect on an uninitialized instance */
/* 0: ok, 1: poisoned or uninitialized. On 1 all outputs are zero.
 * Host duties (unchecked): non-NULL `s` and `params` (if present), at least `frames` elements per sample buffer.
 * No overlap except between read-only arguments or an in-place input/output pair
 * with the same pointer and element type. Sample pointers may be NULL when `frames` is zero. */
int  const_call_scaled_process(const_call_scaled* s, const float* input, float* output, uint32_t frames);
extern const onsa_param_info const_call_scaled_param_info[];
extern const onsa_host_info const_call_scaled_host_info[];
extern const onsa_event_in_info const_call_scaled_event_in_info[];
int const_call_scaled_param_index(uint32_t number);
uint32_t const_call_scaled_latency(const const_call_scaled* s);

#ifdef __cplusplus
}
#endif
