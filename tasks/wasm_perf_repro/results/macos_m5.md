# U2 の後と M6-05 の終わりの比べ（Apple M5、2026-12-23）

`compare.py 5 u2=… now=… --noinl --jsc` の出力。ns/フレーム。Node 26.11.1、macOS の `jsc`、C は clang -O2。
`u2` は dev `cbf525495`、`now` は `c915b9c3d`（U3 の局所変数化と受け渡し、U4 の展開まで）。`.wasm` の合計は 288,504 B と 344,614 B、`gzip -9` で 100,910 B と 137,419 B。

| flow | C | node:u2 | noinl:u2 | jsc:u2 | node:now | noinl:now | jsc:now |
|---|---|---|---|---|---|---|---|
| sv_onepole | 1.70 | 2.08 | 1.83 | 2.21 | 1.93 | 1.90 | 2.22 |
| sv_biquad | 1.88 | 3.81 | 4.40 | 3.77 | 3.80 | 3.79 | 3.78 |
| sv_biquad_struct | 1.87 | 7.18 | 7.42 | 5.57 | 3.81 | 3.82 | 3.79 |
| sv_cascade4 | 5.13 | 6.13 | 13.26 | 5.39 | 5.02 | 5.03 | 4.82 |
| sv_svf | 3.55 | 4.79 | 3.32 | 5.38 | 4.84 | 4.76 | 5.30 |
| sv_ladder | 33.91 | 48.10 | 50.46 | 47.60 | 45.12 | 49.19 | 37.01 |
| sv_echo | 0.88 | 1.94 | 2.26 | 2.31 | 2.18 | 2.18 | 2.33 |
| sv_chorus | 3.44 | 5.44 | 7.11 | 4.48 | 4.60 | 4.59 | 5.44 |
| sv_schroeder | 4.22 | 6.02 | 9.24 | 5.71 | 5.72 | 5.72 | 5.69 |
| sv_taps | 0.69 | 3.38 | 7.36 | 3.39 | 2.27 | 2.27 | 1.58 |
| sv_fir_shift | 5.09 | 27.51 | 29.66 | 27.26 | 29.17 | 28.84 | 26.74 |
| sv_fir_ring | 8.58 | 13.51 | 15.87 | 18.62 | 14.78 | 14.80 | 18.08 |
| sv_sine | 2.34 | 5.20 | 5.78 | 4.13 | 4.84 | 4.94 | 6.68 |
| sv_saw_blep | 1.69 | 1.45 | 3.24 | 0.87 | 1.41 | 0.91 | 0.86 |
| sv_wavetable | 1.68 | 1.28 | 2.04 | 1.11 | 1.35 | 1.36 | 1.08 |
| sv_quad_osc | 4.35 | 11.60 | 9.43 | 9.13 | 5.67 | 6.26 | 6.29 |
| sv_noise | 1.38 | 2.42 | 1.47 | 2.10 | 1.86 | 1.86 | 2.08 |
| sv_adsr | 1.56 | 5.25 | 5.54 | 5.37 | 3.08 | 3.07 | 1.77 |
| sv_follower | 3.83 | 1.82 | 2.54 | 2.10 | 1.81 | 1.83 | 2.08 |
| sv_retrig | 1.16 | 0.88 | 3.25 | 0.86 | 0.85 | 0.86 | 0.84 |
| sv_gated_lfo | 2.31 | 2.25 | 4.47 | 1.88 | 2.02 | 2.07 | 2.86 |
| sv_sah | 0.45 | 0.63 | 1.54 | 0.72 | 0.63 | 0.66 | 0.64 |
| sv_transport | 1.39 | 1.54 | 2.50 | 1.31 | 1.29 | 1.30 | 1.26 |
| sv_par_voices | 3.21 | 7.82 | 18.37 | 7.93 | 7.73 | 7.72 | 7.45 |
| sv_par_bank | 5.45 | 8.09 | 19.01 | 9.30 | 7.94 | 7.94 | 9.38 |
| sv_par_nested | 5.97 | 9.60 | 42.48 | 12.88 | 15.33 | 15.32 | 16.33 |
| sv_par_gated | 8.95 | 19.68 | 38.55 | 14.44 | 11.52 | 11.52 | 10.88 |
| sv_struct_bank | 1.94 | 9.26 | 16.99 | 7.82 | 8.94 | 8.94 | 7.82 |
| sv_mesh2d | 13.23 | 54.21 | 54.41 | 37.46 | 54.09 | 54.06 | 43.12 |
| sv_additive | 16.64 | 33.30 | 36.08 | 28.52 | 28.29 | 28.18 | 24.56 |
| sv_softclip | 5.24 | 13.59 | 18.06 | 10.08 | 6.02 | 6.70 | 5.01 |
| sv_clipper | 0.18 | 0.59 | 3.14 | 0.56 | 0.58 | 0.59 | 0.56 |
| sv_folder | 0.12 | 0.51 | 1.33 | 0.56 | 0.51 | 0.52 | 0.56 |
| sv_crush | 0.72 | 0.81 | 1.54 | 0.77 | 0.81 | 0.82 | 0.77 |
| sv_limiter | 1.18 | 1.30 | 1.42 | 1.35 | 1.42 | 1.32 | 1.67 |
| sv_smooth_gain | 1.73 | 1.97 | 1.88 | 1.83 | 1.81 | 1.92 | 1.83 |
| sv_wobble | 1.76 | 1.96 | 2.44 | 1.92 | 1.88 | 1.89 | 1.86 |
| survey_ring | 0.56 | 2.11 | 3.09 | 1.01 | 2.10 | 1.82 | 1.02 |
| survey_vd | 0.87 | 2.13 | 2.21 | 2.23 | 2.12 | 2.13 | 2.25 |
| survey_down | 1.77 | 1.93 | 2.49 | 1.91 | 1.88 | 1.90 | 1.88 |
| survey_hold | 0.72 | 0.75 | 1.50 | 0.75 | 0.74 | 0.77 | 0.74 |
| survey_clip | 0.12 | 0.38 | 2.78 | 0.36 | 0.38 | 0.40 | 0.36 |
| survey_pargate | 8.33 | 19.10 | 38.48 | 13.78 | 10.91 | 10.91 | 10.94 |
| survey_pardup | 2.46 | 5.89 | 16.37 | 6.07 | 5.83 | 5.79 | 6.14 |
| survey_gain | 0.11 | 0.35 | 1.32 | 0.35 | 0.35 | 0.36 | 0.35 |
| repro_table_osc | 1.74 | 3.36 | 3.45 | 2.78 | 2.18 | 2.15 | 1.98 |
| repro_res_bank | 1.97 | 15.08 | 15.00 | 15.05 | 6.19 | 6.18 | 6.25 |
| repro_cycle_osc | 0.96 | 3.44 | 3.56 | 3.44 | 1.54 | 1.54 | 1.44 |
| repro_tuned | 4.44 | 7.40 | 16.81 | 7.79 | 5.44 | 5.41 | 5.68 |
| repro_tuned_ev | 2.41 | 2.14 | 6.15 | 2.16 | 2.13 | 2.14 | 2.13 |
| repro_pipe | 0.50 | 13.06 | 14.76 | 12.05 | 11.81 | 11.86 | 11.67 |
| repro_pipe1 | 8.24 | 37.16 | 37.36 | 29.60 | 36.43 | 36.46 | 30.67 |
| repro_pipe2 | 14.44 | 64.89 | 65.50 | 52.60 | 63.17 | 63.14 | 54.70 |
| repro_pipe3 | 16.55 | 98.87 | 99.32 | 89.92 | 97.10 | 97.27 | 87.94 |
| repro_pipe2n | 14.38 | 64.92 | 65.52 | 52.59 | 63.17 | 63.16 | 54.72 |
| repro_small | 25.57 | 113.91 | 113.82 | 55.54 | 105.37 | 105.84 | 50.34 |
| sing_kl | 27.42 | 131.94 | 137.29 | 122.41 | 118.50 | 118.68 | 115.22 |
| sing_formant | 15.32 | 39.33 | 46.23 | 32.66 | 18.23 | 18.21 | 19.61 |
| hb_gain | 1.35 | 2.91 | 4.44 | 2.84 | 1.45 | 1.45 | 1.66 |
| hb_lp1 | 1.68 | 1.95 | 1.91 | 2.24 | 1.95 | 1.88 | 2.33 |
| hb_eq | 5.98 | 23.03 | 25.87 | 20.74 | 8.63 | 8.62 | 8.72 |
| hb_verb | 12.24 | 39.49 | 42.76 | 34.53 | 17.36 | 17.34 | 16.34 |
| hb_shaper | 38.25 | 83.79 | 126.54 | 77.44 | 41.90 | 47.70 | 37.69 |
| hb_shaper_ev | 1.27 | 3.50 | 6.31 | 2.86 | 1.73 | 1.69 | 1.70 |
| hb_synth | 18.56 | 73.99 | 121.68 | 85.07 | 24.26 | 24.33 | 20.90 |
| **C との比（幾何平均）** | 1.000 | 2.230 | 3.323 | 2.049 | 1.809 | 1.809 | 1.735 |

- node:u2 より node:now が 5 % を超えて遅い: sv_wavetable 1.28 → 1.35, sv_fir_shift 27.51 → 29.17, sv_fir_ring 13.51 → 14.78, sv_limiter 1.30 → 1.42, sv_echo 1.94 → 2.18, sv_par_nested 9.60 → 15.33
- node:u2 より node:now が 5 % を超えて速い: hb_synth 73.99 → 24.26, hb_eq 23.03 → 8.63, repro_res_bank 15.08 → 6.19, hb_verb 39.49 → 17.36, sv_softclip 13.59 → 6.02, repro_cycle_osc 3.44 → 1.54, sing_formant 39.33 → 18.23, sv_quad_osc 11.60 → 5.67, hb_shaper_ev 3.50 → 1.73, hb_gain 2.91 → 1.45, hb_shaper 83.79 → 41.90, sv_biquad_struct 7.18 → 3.81, survey_pargate 19.10 → 10.91, sv_par_gated 19.68 → 11.52, sv_adsr 5.25 → 3.08, repro_table_osc 3.36 → 2.18, sv_taps 3.38 → 2.27, repro_tuned 7.40 → 5.44, sv_noise 2.42 → 1.86, sv_cascade4 6.13 → 5.02, sv_transport 1.54 → 1.29, sv_chorus 5.44 → 4.60, sv_additive 33.30 → 28.29, sv_gated_lfo 2.25 → 2.02, sing_kl 131.94 → 118.50, repro_pipe 13.06 → 11.81, sv_smooth_gain 1.97 → 1.81, sv_onepole 2.08 → 1.93, repro_small 113.91 → 105.37, sv_sine 5.20 → 4.84, sv_ladder 48.10 → 45.12, sv_schroeder 6.02 → 5.72
- noinl:u2 より noinl:now が 5 % を超えて遅い: sv_noise 1.47 → 1.86, sv_svf 3.32 → 4.76
- noinl:u2 より noinl:now が 5 % を超えて速い: survey_clip 2.78 → 0.40, sv_clipper 3.14 → 0.59, hb_synth 121.68 → 24.33, sv_retrig 3.25 → 0.86, hb_shaper_ev 6.31 → 1.69, survey_gain 1.32 → 0.36, sv_saw_blep 3.24 → 0.91, survey_pargate 38.48 → 10.91, sv_par_gated 38.55 → 11.52, sv_taps 7.36 → 2.27, repro_tuned 16.81 → 5.41, hb_gain 4.44 → 1.45, hb_eq 25.87 → 8.62, repro_tuned_ev 6.15 → 2.14, survey_pardup 16.37 → 5.79, sv_par_nested 42.48 → 15.32, sv_softclip 18.06 → 6.70, hb_shaper 126.54 → 47.70, sv_cascade4 13.26 → 5.03, sv_folder 1.33 → 0.52, sing_formant 46.23 → 18.21, hb_verb 42.76 → 17.34, repro_res_bank 15.00 → 6.18, sv_par_bank 19.01 → 7.94, sv_par_voices 18.37 → 7.72, sv_sah 1.54 → 0.66, repro_cycle_osc 3.56 → 1.54, sv_gated_lfo 4.47 → 2.07, survey_hold 1.50 → 0.77, sv_biquad_struct 7.42 → 3.82, sv_transport 2.50 → 1.30, sv_struct_bank 16.99 → 8.94, sv_crush 1.54 → 0.82, sv_adsr 5.54 → 3.07, survey_ring 3.09 → 1.82, sv_schroeder 9.24 → 5.72, repro_table_osc 3.45 → 2.15, sv_chorus 7.11 → 4.59, sv_quad_osc 9.43 → 6.26, sv_wavetable 2.04 → 1.36, sv_follower 2.54 → 1.83, survey_down 2.49 → 1.90, sv_wobble 2.44 → 1.89, sv_additive 36.08 → 28.18, repro_pipe 14.76 → 11.86, sv_sine 5.78 → 4.94, sv_biquad 4.40 → 3.79, sing_kl 137.29 → 118.68, sv_limiter 1.42 → 1.32, repro_small 113.82 → 105.84, sv_fir_ring 15.87 → 14.80
- jsc:u2 より jsc:now が 5 % を超えて遅い: sv_mesh2d 37.46 → 43.12, sv_chorus 4.48 → 5.44, sv_limiter 1.35 → 1.67, sv_par_nested 12.88 → 16.33, sv_gated_lfo 1.88 → 2.86, sv_sine 4.13 → 6.68
- jsc:u2 より jsc:now が 5 % を超えて速い: hb_synth 85.07 → 20.90, sv_adsr 5.37 → 1.77, repro_res_bank 15.05 → 6.25, repro_cycle_osc 3.44 → 1.44, hb_eq 20.74 → 8.72, sv_taps 3.39 → 1.58, hb_verb 34.53 → 16.34, hb_shaper 77.44 → 37.69, sv_softclip 10.08 → 5.01, hb_gain 2.84 → 1.66, hb_shaper_ev 2.86 → 1.70, sing_formant 32.66 → 19.61, sv_biquad_struct 5.57 → 3.79, sv_quad_osc 9.13 → 6.29, repro_table_osc 2.78 → 1.98, repro_tuned 7.79 → 5.68, sv_par_gated 14.44 → 10.88, sv_ladder 47.60 → 37.01, survey_pargate 13.78 → 10.94, sv_additive 28.52 → 24.56, sv_cascade4 5.39 → 4.82, sv_sah 0.72 → 0.64, repro_small 55.54 → 50.34, sv_par_voices 7.93 → 7.45, sing_kl 122.41 → 115.22
- node:u2 より noinl:u2 が 5 % を超えて遅い: sv_adsr 5.25 → 5.54, sv_fir_shift 27.51 → 29.66, hb_verb 39.49 → 42.76, sv_additive 33.30 → 36.08, sv_limiter 1.30 → 1.42, sv_sine 5.20 → 5.78, hb_eq 23.03 → 25.87, repro_pipe 13.06 → 14.76, sv_biquad 3.81 → 4.40, sv_echo 1.94 → 2.26, sv_fir_ring 13.51 → 15.87, sing_formant 39.33 → 46.23, sv_wobble 1.96 → 2.44, survey_down 1.93 → 2.49, sv_chorus 5.44 → 7.11, sv_softclip 13.59 → 18.06, sv_follower 1.82 → 2.54, survey_ring 2.11 → 3.09, hb_shaper 83.79 → 126.54, hb_gain 2.91 → 4.44, sv_schroeder 6.02 → 9.24, sv_wavetable 1.28 → 2.04, sv_transport 1.54 → 2.50, hb_synth 73.99 → 121.68, hb_shaper_ev 3.50 → 6.31, sv_struct_bank 9.26 → 16.99, sv_crush 0.81 → 1.54, sv_par_gated 19.68 → 38.55, sv_gated_lfo 2.25 → 4.47, survey_hold 0.75 → 1.50, survey_pargate 19.10 → 38.48, sv_cascade4 6.13 → 13.26, sv_taps 3.38 → 7.36, sv_saw_blep 1.45 → 3.24, repro_tuned 7.40 → 16.81, sv_par_bank 8.09 → 19.01, sv_par_voices 7.82 → 18.37, sv_sah 0.63 → 1.54, sv_folder 0.51 → 1.33, survey_pardup 5.89 → 16.37, repro_tuned_ev 2.14 → 6.15, sv_retrig 0.88 → 3.25, survey_gain 0.35 → 1.32, sv_par_nested 9.60 → 42.48, sv_clipper 0.59 → 3.14, survey_clip 0.38 → 2.78
- node:u2 より noinl:u2 が 5 % を超えて速い: sv_noise 2.42 → 1.47, sv_svf 4.79 → 3.32, sv_quad_osc 11.60 → 9.43, sv_onepole 2.08 → 1.83
- node:now より noinl:now が 5 % を超えて遅い: sv_smooth_gain 1.81 → 1.92, sv_ladder 45.12 → 49.19, sv_quad_osc 5.67 → 6.26, sv_softclip 6.02 → 6.70, hb_shaper 41.90 → 47.70
- node:now より noinl:now が 5 % を超えて速い: sv_saw_blep 1.41 → 0.91, survey_ring 2.10 → 1.82, sv_limiter 1.42 → 1.32

## 本物の Chrome（ヘッドレス、`tools/rounds.sh` の 3 周、128 サンプルのブロック）

C の ns と、C に対する比（周の最小）。`u2`・`now` は上と同じ版。

| flow | native.clang.O2.soft ns | chrome.u2 | chrome.now |
|---|---|---|---|
| sv_onepole | 1.72 | 1.13 | 1.14 |
| sv_biquad | 1.89 | 2.03 | 2.05 |
| sv_biquad_struct | 1.88 | 3.81 | 2.04 |
| sv_cascade4 | 5.15 | 1.20 | 0.98 |
| sv_svf | 3.61 | 1.35 | 1.34 |
| sv_ladder | 34.46 | 1.29 | 1.21 |
| sv_echo | 0.88 | 2.61 | 1.74 |
| sv_chorus | 3.45 | 1.58 | 1.32 |
| sv_schroeder | 4.25 | 1.36 | 1.36 |
| sv_taps | 0.68 | 4.86 | 3.32 |
| sv_fir_shift | 5.10 | 5.03 | 5.44 |
| sv_fir_ring | 8.56 | 1.71 | 1.81 |
| sv_sine | 2.34 | 2.25 | 2.07 |
| sv_saw_blep | 1.70 | 0.52 | 0.53 |
| sv_wavetable | 1.68 | 0.76 | 0.81 |
| sv_quad_osc | 4.42 | 2.49 | 1.28 |
| sv_noise | 1.40 | 1.00 | 1.34 |
| sv_adsr | 1.55 | 3.42 | 1.06 |
| sv_follower | 3.90 | 0.47 | 0.47 |
| sv_retrig | 1.18 | 0.75 | 0.72 |
| sv_gated_lfo | 2.32 | 1.00 | 0.87 |
| sv_sah | 0.43 | 1.53 | 1.46 |
| sv_transport | 1.40 | 0.93 | 0.92 |
| sv_par_voices | 3.21 | 2.44 | 2.42 |
| sv_par_bank | 5.46 | 1.49 | 1.46 |
| sv_par_nested | 5.98 | 1.53 | 2.50 |
| sv_par_gated | 8.97 | 2.14 | 1.29 |
| sv_struct_bank | 1.94 | 4.87 | 4.64 |
| sv_mesh2d | 13.20 | 4.05 | 4.04 |
| sv_additive | 16.74 | 1.99 | 1.68 |
| sv_softclip | 5.29 | 2.56 | 1.12 |
| sv_clipper | 0.18 | 3.16 | 3.15 |
| sv_folder | 0.12 | 4.17 | 4.14 |
| sv_crush | 0.71 | 1.14 | 1.12 |
| sv_limiter | 1.18 | 1.11 | 1.12 |
| sv_smooth_gain | 1.77 | 1.11 | 1.04 |
| sv_wobble | 1.79 | 1.09 | 1.05 |
| survey_ring | 0.56 | 3.73 | 3.80 |
| survey_vd | 0.87 | 1.55 | 1.65 |
| survey_down | 1.80 | 1.08 | 1.04 |
| survey_hold | 0.73 | 1.03 | 0.98 |
| survey_clip | 0.12 | 3.33 | 3.24 |
| survey_pargate | 8.34 | 2.24 | 1.38 |
| survey_pardup | 2.46 | 2.39 | 2.37 |
| survey_gain | 0.11 | 3.06 | 3.10 |
| repro_table_osc | 1.74 | 1.92 | 1.18 |
| repro_res_bank | 1.98 | 7.34 | 3.13 |
| repro_cycle_osc | 0.96 | 2.77 | 1.57 |
| repro_tuned | 4.44 | 1.67 | 1.22 |
| repro_tuned_ev | 2.42 | 0.88 | 0.89 |
| repro_pipe | 0.50 | 24.34 | 23.89 |
| repro_pipe1 | 8.27 | 4.42 | 4.36 |
| repro_pipe2 | 14.46 | 4.49 | 4.37 |
| repro_pipe3 | 16.57 | 5.98 | 5.87 |
| repro_pipe2n | 14.41 | 4.51 | 4.39 |
| repro_small | 25.90 | 4.45 | 4.17 |
| sing_kl | 27.39 | 4.82 | 4.32 |
| sing_formant | 15.32 | 2.50 | 1.17 |
| hb_gain | 1.35 | 2.34 | 1.06 |
| hb_lp1 | 1.72 | 1.14 | 1.14 |
| hb_eq | 5.99 | 3.84 | 1.44 |
| hb_verb | 12.28 | 3.27 | 1.37 |
| hb_shaper | 38.07 | 2.21 | 1.10 |
| hb_shaper_ev | 1.19 | 2.98 | 1.43 |
| hb_synth | 18.66 | 4.06 | 1.54 |
| **幾何平均** |  | 2.16 | 1.75 |
| **中央値** |  | 2.24 | 1.43 |
| **9割の点** |  | 4.82 | 4.36 |
揺れ native.clang.O2.soft: 周の最大/最小 中央値 1.005 9割 1.017
揺れ chrome.u2: 周の最大/最小 中央値 1.008 9割 1.046
揺れ chrome.now: 周の最大/最小 中央値 1.007 9割 1.050