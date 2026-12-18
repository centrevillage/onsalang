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

typedef struct pve_gain pve_gain;   /* the state (fast region); opaque */
typedef struct pve_gain_params { float level; uint8_t taps; } pve_gain_params;

/* Memory is the caller's: `s` has PVE_GAIN_SIZE bytes aligned to PVE_GAIN_ALIGN.
 * `bulk` has PVE_GAIN_BULK_SIZE bytes aligned to PVE_GAIN_BULK_ALIGN (NULL allowed when size is 0).
 * Keep it at the same address for the state's lifetime. Do not share it or copy a state with bulk. */
/* 0: ok, 1: `init` panicked (panic = "poison" only), 2: required `bulk` is NULL.
 * On failure the state is left uninitialized: `process` returns 1 and `reset` does nothing until `init` succeeds (spec §14.2, S-27). */
int  pve_gain_init(pve_gain* s, void* bulk, float sample_rate);
void pve_gain_reset(pve_gain* s);   /* clears `_poisoned`; no effect on an uninitialized instance */
void pve_gain_params_default(pve_gain_params* p);
/* 0: ok, 1: poisoned or uninitialized, 2: overlapping buffers that are not an in-place pair (an in-place pair
 * is an input and an output of the same element type at the same pointer). On 1 and 2 all outputs are zero. */
int  pve_gain_process(pve_gain* s, const pve_gain_params* p, const float* x, float* out, uint32_t frames);
extern const onsa_param_info pve_gain_param_info[2];

/* flow `main.wide` */
#define PVE_WIDE_SIZE      16   /* bytes of the fast region (spec §12.4) */
#define PVE_WIDE_BULK_SIZE 0   /* bytes of the bulk region */
#define PVE_WIDE_ALIGN     8
#define PVE_WIDE_BULK_ALIGN 1
#define PVE_WIDE_PARAM_COUNT 1

typedef struct pve_wide pve_wide;   /* the state (fast region); opaque */
typedef struct pve_wide_params { double level; } pve_wide_params;

/* Memory is the caller's: `s` has PVE_WIDE_SIZE bytes aligned to PVE_WIDE_ALIGN.
 * `bulk` has PVE_WIDE_BULK_SIZE bytes aligned to PVE_WIDE_BULK_ALIGN (NULL allowed when size is 0).
 * Keep it at the same address for the state's lifetime. Do not share it or copy a state with bulk. */
/* 0: ok, 1: `init` panicked (panic = "poison" only), 2: required `bulk` is NULL.
 * On failure the state is left uninitialized: `process` returns 1 and `reset` does nothing until `init` succeeds (spec §14.2, S-27). */
int  pve_wide_init(pve_wide* s, void* bulk, float sample_rate);
void pve_wide_reset(pve_wide* s);   /* clears `_poisoned`; no effect on an uninitialized instance */
void pve_wide_params_default(pve_wide_params* p);
/* 0: ok, 1: poisoned or uninitialized, 2: overlapping buffers that are not an in-place pair (an in-place pair
 * is an input and an output of the same element type at the same pointer). On 1 and 2 all outputs are zero. */
int  pve_wide_process(pve_wide* s, const pve_wide_params* p, const double* x, double* out, uint32_t frames);
extern const onsa_param_info pve_wide_param_info[1];

#ifdef __cplusplus
}
#endif
