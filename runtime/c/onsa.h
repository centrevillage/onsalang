/* Copyright (c) 2026 centrevillage
 * SPDX-License-Identifier: MIT-0 */
/* onsa.h — the public definitions of the Onsa runtime (spec §14.2, S-53).
 *
 * A host reads this header through the header of a package (`<prefix><package>.h`):
 * the types the API uses and the version of the ABI. It is the same for every
 * package and every target, holds no definition of the runtime and no check of
 * the compiler flags, so a host compiles it with its own mode and its own
 * floating-point flags. The runtime that the generated `.c` uses is in the
 * internal header, which only the generated `.c` reads.
 */
#ifndef ONSA_H
#define ONSA_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

/* The version of the C ABI of the generated code (spec §14.2, R-121). */
#define ONSA_ABI_VERSION 1

/* ---- flow metadata (spec §11.7, §14.2) ------------------------------ */
typedef enum onsa_param_kind {
  ONSA_PARAM_F32, ONSA_PARAM_F64, ONSA_PARAM_I8, ONSA_PARAM_I16, ONSA_PARAM_I32,
  ONSA_PARAM_U8, ONSA_PARAM_U16, ONSA_PARAM_U32, ONSA_PARAM_BOOL
} onsa_param_kind;
typedef enum onsa_param_scale { ONSA_PARAM_LINEAR, ONSA_PARAM_LOG } onsa_param_scale;
typedef struct onsa_enum_value {
  const char* label;   /* display text (spec §11.7) */
  uint32_t id;         /* variant ID (spec §11.7) */
} onsa_enum_value;
typedef struct onsa_param_info {
  const char* name;    /* path in the source */
  const char* id;
  uint32_t number;     /* the numeric ID (spec §11.7), for hosts and plugin wrappers */
  uint32_t offset;     /* the offset in Params, for hosts that write values without knowing the flow */
  const char* unit;    /* "" when not given */
  const char* label;   /* display text (spec §11.7) */
  const char* group;   /* group name, or "" */
  uint32_t kind;       /* onsa_param_kind */
  union {
    struct { double  min, max, def, step; uint32_t scale; } f;  /* F32, F64; scale is an onsa_param_scale */
    struct { int64_t min, max, def, step; uint32_t scale;
             const onsa_enum_value* values; } i;                /* integers and enums, NULL for integers */
    struct { bool def; } b;                                             /* Bool */
  } v;
} onsa_param_info;

typedef enum onsa_event_kind {
  ONSA_EVENT_NONE,     /* no event output */
  ONSA_EVENT_F32, ONSA_EVENT_F64, ONSA_EVENT_I8, ONSA_EVENT_I16, ONSA_EVENT_I32,
  ONSA_EVENT_U8, ONSA_EVENT_U16, ONSA_EVENT_U32, ONSA_EVENT_BOOL,
  ONSA_EVENT_UNIT, ONSA_EVENT_MIDI_MESSAGE, ONSA_EVENT_TRANSPORT_EVENT
} onsa_event_kind;
typedef enum onsa_transport_kind {
  ONSA_TRANSPORT_STOP = 0, ONSA_TRANSPORT_START = 1, ONSA_TRANSPORT_CONTINUE = 2
} onsa_transport_kind;
typedef enum onsa_host_kind {
  ONSA_HOST_TEMPO, ONSA_HOST_BEAT, ONSA_HOST_BAR_START, ONSA_HOST_SIG_NUM, ONSA_HOST_SIG_DEN
} onsa_host_kind;
typedef struct onsa_event_in_info { const char* name; uint32_t kind; /* onsa_event_kind */ } onsa_event_in_info;
typedef struct onsa_host_info { const char* name; uint32_t offset; uint32_t kind; /* onsa_host_kind */ } onsa_host_info;

/* Provided by the firmware for panic = "reset". Does not return. */
#ifdef __cplusplus
extern "C" {
#endif
void onsa_reset_hook(void);
#ifdef __cplusplus
}
#endif

#endif /* ONSA_H */
