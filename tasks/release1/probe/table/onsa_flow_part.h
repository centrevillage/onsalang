/* S-1607 の直した形。onsa.h の終わりに足す字の見本 */
#include "onsa.h"
#ifndef ONSA_FLOW_PART_H
#define ONSA_FLOW_PART_H
typedef enum onsa_sample_kind {
  ONSA_SAMPLE_F32, ONSA_SAMPLE_F64, ONSA_SAMPLE_I8, ONSA_SAMPLE_I16, ONSA_SAMPLE_I32, ONSA_SAMPLE_I64,
  ONSA_SAMPLE_U8, ONSA_SAMPLE_U16, ONSA_SAMPLE_U32, ONSA_SAMPLE_U64, ONSA_SAMPLE_BOOL, ONSA_SAMPLE_CHAR
} onsa_sample_kind;

typedef struct onsa_port {
  const char* name;
  uint32_t kind;       /* the element type: an onsa_sample_kind */
  uint32_t channels;   /* 1 for a scalar, N for [T; N] */
} onsa_port;

typedef struct onsa_param_grid {
  double base, inc, scale, last;   /* the value steps (spec 11.7): (base + k * inc) / scale, k = 0..last; inc is 0 for a continuous parameter */
} onsa_param_grid;

typedef struct onsa_call {         /* one call of process, with the contract of <p>_process */
  const void* params;
  const void* events;
  uint32_t events_len;
  uint32_t frames;
  const void* const* in;           /* one pointer per channel, in the order of the ports; not read when frames is 0 */
  void* const* out;
  void* out_events;
  uint32_t out_events_cap;
  uint32_t* out_events_len;
} onsa_call;

typedef struct onsa_flow {
  uint32_t abi;                    /* ONSA_ABI_VERSION of the generator */
  uint32_t table_size;             /* sizeof(onsa_flow) of the generator: fields are only added at the end */
  const char* name;                /* "vc_voice" */
  const char* path;                /* "dsp.voice" */
  uint32_t size, align, bulk_size, bulk_align;
  uint32_t config_size, config_align, params_size, params_align;
  uint32_t in_count, out_count;
  const onsa_port* in;
  const onsa_port* out;
  uint32_t param_count, host_count;
  const onsa_param_info* param_info;
  const onsa_param_grid* param_grid;
  const onsa_host_info* host_info;
  const onsa_event_in_info* event_in_info;
  uint32_t event_in_count, event_size, event_align, event_value;          /* event_value: the offset of v in <p>_event */
  uint32_t event_out_kind, out_events_per_frame, out_event_size, out_event_align, out_event_value;
  int (*init)(void* s, void* bulk, const void* config, float sample_rate);
  void (*reset)(void* s);
  int (*process)(void* s, const onsa_call* call);
  uint32_t (*latency)(const void* s);
  void (*params_default)(void* params);   /* NULL without a param input */
} onsa_flow;
#endif
