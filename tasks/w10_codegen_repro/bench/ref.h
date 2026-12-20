/* ref.c の型。repro.onsa と tract.onsa の flow を普通に書いた C */
#ifndef REF_H
#define REF_H
#include <stdint.h>
#define REF_M 6
#define REF_W 128u

typedef struct { float sr, ph; } ref_table_osc;
void ref_table_osc_init(ref_table_osc* s, float sr);
void ref_table_osc_process(ref_table_osc* s, float freq, float morph, float* out, int n);

typedef struct { float b0, a1, a2, y1, y2; } ref_section;
typedef struct { ref_section sec[REF_M]; } ref_res_bank;
void ref_res_bank_init(ref_res_bank* s, float sr);
void ref_res_bank_process(ref_res_bank* s, float g, const float* x, float* out, int n);

typedef struct { float gain; float wave[REF_W]; } ref_cycle;
typedef struct { float sr, t, g; ref_cycle cyc; } ref_cycle_osc;
void ref_cycle_osc_init(ref_cycle_osc* s, float sr);
void ref_cycle_osc_process(ref_cycle_osc* s, float freq, float shape, float* out, int n);

typedef struct { float b0, a1, a2, y1, y2; } ref_res;
typedef struct { float sr; float last_freq[3], last_bw[3]; ref_res res[3]; } ref_tuned;
void ref_tuned_init(ref_tuned* s, float sr);
void ref_tuned_process(ref_tuned* s, float f1, float f2, float f3, float bw, const float* x, float* out, int n);

typedef struct { float r[44], l[44]; } ref_tube;
void ref_pipe_process(ref_tube* s, const float* x, float* out, int n);
void ref_pipe1_process(ref_tube* s, const float* x, float* out, int n);
void ref_pipe2_process(ref_tube* s, const float* x, float* out, int n);
void ref_pipe3_process(ref_tube* s, const float* x, float* out, int n);
#endif
