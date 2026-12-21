#pragma once
#include "onsa.h"
#if ONSA_ABI_VERSION != 1
#error "pve_param_value_exprs_c_pkg.h needs ONSA_ABI_VERSION 1"
#endif
#ifdef __cplusplus
extern "C" {
#endif

/* flow `main.gain` */
#define PVE_GAIN_SIZE      8   /* bytes of the fast region (spec §12.4) */
#define PVE_GAIN_BULK_SIZE 0   /* bytes of the bulk region */
#define PVE_GAIN_ALIGN     4
#define PVE_GAIN_BULK_ALIGN 1
#define PVE_GAIN_PARAM_COUNT 2
#define PVE_GAIN_HOST_COUNT 0
#define PVE_GAIN_EVENT_IN_COUNT 0
#define PVE_GAIN_EVENT_OUT_KIND ONSA_EVENT_NONE
#define PVE_GAIN_OUT_EVENTS_PER_FRAME 0

typedef struct pve_gain pve_gain;   /* the state (fast region); opaque */
typedef struct pve_gain_params { float level; uint8_t taps; } pve_gain_params;

/* Memory is the caller's: `s` has PVE_GAIN_SIZE bytes aligned to PVE_GAIN_ALIGN.
 * `bulk` has PVE_GAIN_BULK_SIZE bytes aligned to PVE_GAIN_BULK_ALIGN (NULL allowed when size is 0).
 * Use character arrays (including struct or union members) or storage with no declared type (e.g. malloc).
 * Access bytes via character types, memcpy or assignment of a struct containing the array.
 * Keep it at the same address for the state's lifetime. Do not share it or copy a state with bulk. */
/* The state must not overlap the memory of any other argument (cfg, params, events, buffers). Not checked. */
/* While init, reset, process or free runs on a state, nothing else (the panic handler, an interrupt, another thread) may touch that state; latency may run beside reset and process. Not checked. */
/* 0: ok, 1: `init` panicked (panic = "poison" only).
 * The host must supply non-NULL `bulk` and `cfg` when required. This is not checked.
 * On failure the state is left uninitialized: `process` returns 1 and `reset` does nothing until `init` succeeds (spec §14.2, S-27). */
int  pve_gain_init(pve_gain* s, void* bulk, float sample_rate);
void pve_gain_reset(pve_gain* s);   /* back to the state after _init, keeping the params given (the defaults after a failure); no effect on an uninitialized instance */
void pve_gain_params_default(pve_gain_params* p);
/* 0: ok, 1: poisoned or uninitialized. On 1 all outputs are zero.
 * Host duties (unchecked): non-NULL `s`, supply `params` on changes, at least `frames` elements per sample buffer.
 * `params` may be NULL: the values given before; the defaults when none were given since _init, or since the _reset after a failure.
 * No overlap except between read-only arguments or an in-place input/output pair
 * with the same pointer and element type. Sample pointers may be NULL when `frames` is zero. */
int  pve_gain_process(pve_gain* s, const pve_gain_params* params, const float* input, float* output, uint32_t frames);
extern const onsa_param_info pve_gain_param_info[];
extern const onsa_host_info pve_gain_host_info[];
extern const onsa_event_in_info pve_gain_event_in_info[];
int pve_gain_param_index(uint32_t number);
uint32_t pve_gain_latency(const pve_gain* s);

/* flow `main.wide` */
#define PVE_WIDE_SIZE      16   /* bytes of the fast region (spec §12.4) */
#define PVE_WIDE_BULK_SIZE 0   /* bytes of the bulk region */
#define PVE_WIDE_ALIGN     8
#define PVE_WIDE_BULK_ALIGN 1
#define PVE_WIDE_PARAM_COUNT 1
#define PVE_WIDE_HOST_COUNT 0
#define PVE_WIDE_EVENT_IN_COUNT 0
#define PVE_WIDE_EVENT_OUT_KIND ONSA_EVENT_NONE
#define PVE_WIDE_OUT_EVENTS_PER_FRAME 0

typedef struct pve_wide pve_wide;   /* the state (fast region); opaque */
typedef struct pve_wide_params { double level; } pve_wide_params;

/* Memory is the caller's: `s` has PVE_WIDE_SIZE bytes aligned to PVE_WIDE_ALIGN.
 * `bulk` has PVE_WIDE_BULK_SIZE bytes aligned to PVE_WIDE_BULK_ALIGN (NULL allowed when size is 0).
 * Use character arrays (including struct or union members) or storage with no declared type (e.g. malloc).
 * Access bytes via character types, memcpy or assignment of a struct containing the array.
 * Keep it at the same address for the state's lifetime. Do not share it or copy a state with bulk. */
/* The state must not overlap the memory of any other argument (cfg, params, events, buffers). Not checked. */
/* While init, reset, process or free runs on a state, nothing else (the panic handler, an interrupt, another thread) may touch that state; latency may run beside reset and process. Not checked. */
/* 0: ok, 1: `init` panicked (panic = "poison" only).
 * The host must supply non-NULL `bulk` and `cfg` when required. This is not checked.
 * On failure the state is left uninitialized: `process` returns 1 and `reset` does nothing until `init` succeeds (spec §14.2, S-27). */
int  pve_wide_init(pve_wide* s, void* bulk, float sample_rate);
void pve_wide_reset(pve_wide* s);   /* back to the state after _init, keeping the params given (the defaults after a failure); no effect on an uninitialized instance */
void pve_wide_params_default(pve_wide_params* p);
/* 0: ok, 1: poisoned or uninitialized. On 1 all outputs are zero.
 * Host duties (unchecked): non-NULL `s`, supply `params` on changes, at least `frames` elements per sample buffer.
 * `params` may be NULL: the values given before; the defaults when none were given since _init, or since the _reset after a failure.
 * No overlap except between read-only arguments or an in-place input/output pair
 * with the same pointer and element type. Sample pointers may be NULL when `frames` is zero. */
int  pve_wide_process(pve_wide* s, const pve_wide_params* params, const double* input, double* output, uint32_t frames);
extern const onsa_param_info pve_wide_param_info[];
extern const onsa_host_info pve_wide_host_info[];
extern const onsa_event_in_info pve_wide_event_in_info[];
int pve_wide_param_index(uint32_t number);
uint32_t pve_wide_latency(const pve_wide* s);

#ifdef __cplusplus
}
#endif
