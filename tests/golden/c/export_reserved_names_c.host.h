#pragma once
#include "onsa.h"
#if ONSA_ABI_VERSION != 1
#error "ern_export_reserved_names_c.h needs ONSA_ABI_VERSION 1"
#endif
#ifdef __cplusplus
extern "C" {
#endif

/* flow `export_reserved_names_c.register` */
#define ERN_REGISTER_SIZE      2   /* bytes of the fast region (spec §12.4) */
#define ERN_REGISTER_BULK_SIZE 0   /* bytes of the bulk region */
#define ERN_REGISTER_ALIGN     1
#define ERN_REGISTER_BULK_ALIGN 1
#define ERN_REGISTER_PARAM_COUNT 0
#define ERN_REGISTER_HOST_COUNT 0
#define ERN_REGISTER_EVENT_IN_COUNT 0
#define ERN_REGISTER_EVENT_OUT_KIND ONSA_EVENT_NONE
#define ERN_REGISTER_OUT_EVENTS_PER_FRAME 0

typedef struct ern_register ern_register;   /* the state (fast region); opaque */

/* Memory is the caller's: `s` has ERN_REGISTER_SIZE bytes aligned to ERN_REGISTER_ALIGN.
 * `bulk` has ERN_REGISTER_BULK_SIZE bytes aligned to ERN_REGISTER_BULK_ALIGN (NULL allowed when size is 0).
 * Use character arrays (including struct or union members) or storage with no declared type (e.g. malloc).
 * Access bytes via character types, memcpy or assignment of a struct containing the array.
 * Keep it at the same address for the state's lifetime. Do not share it or copy a state with bulk. */
/* The state must not overlap the memory of any other argument (cfg, params, events, buffers). Not checked. */
/* While init, reset, process or free runs on a state, nothing else (the panic handler, an interrupt, another thread) may touch that state; latency may run beside reset and process. Not checked. */
/* 0: ok, 1: `init` panicked (panic = "poison" only).
 * The host must supply non-NULL `bulk` and `cfg` when required. This is not checked.
 * On failure the state is left uninitialized: `process` returns 1 and `reset` does nothing until `init` succeeds (spec §14.2, S-27). */
int  ern_register_init(ern_register* s, void* bulk, float sample_rate);
void ern_register_reset(ern_register* s);   /* back to the state after _init; no effect on an uninitialized instance */
/* 0: ok, 1: poisoned or uninitialized. On 1 all outputs are zero.
 * Host duties (unchecked): non-NULL `s` and `params` (if present), at least `frames` elements per sample buffer.
 * No overlap except between read-only arguments or an in-place input/output pair
 * with the same pointer and element type. Sample pointers may be NULL when `frames` is zero. */
int  ern_register_process(ern_register* s, const float* input, float* output, uint32_t frames);
extern const onsa_param_info ern_register_param_info[];
extern const onsa_host_info ern_register_host_info[];
extern const onsa_event_in_info ern_register_event_in_info[];
int ern_register_param_index(uint32_t number);
uint32_t ern_register_latency(const ern_register* s);

/* 0: ok, 1: panic (out is not written).
 * The host must provide correct Span lengths and non-NULL pointers.
 * Each inout range must be disjoint from all other pointer arguments.
 * These conditions are not checked. Violations have undefined behavior. */
int ern_double(uint32_t a, uint32_t* out);
int ern_case(uint32_t a, uint32_t b, uint32_t* out);

#ifdef __cplusplus
}
#endif
