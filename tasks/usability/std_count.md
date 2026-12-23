# 種類 × 書き手の表（12 人の `flows/`）

- 行は、空行とコメントだけの行と、行頭の `@…` を除いた数。テストは「テストの補助」の行だけに入れた。
- 名前の付いた `fn`・`flow`・`struct`・`const` は道具で数え、（ ）の物は本体の中に直接書かれた分を目で数えた（±1 行の見当）。
- **同じ行が二つの種類に入る所がある**（遅延線の中の三次補間、位相の中の折り返し、LFO の中の S&H）。縦に足しても、その人の自作の合計にはならない。
- 12 人の全体は 5,988 行（テストを含む）。
- 12 人は同じ種類のモデルなので、式が揃うことは「形が決まっている」の弱い証拠でしかない。

| 種類 | 人 | 行 | W01 | W02 | W03 | W04 | W05 | W06 | W07 | W08 | W09 | W10 | W11 | W12 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 最初の値から始まる平滑（一次） | 7 | 50 | 7 | 7 | 7 | 6 | 7 | 7 |  |  |  |  | 9 |  |
| 最初の値から始まる直線・決まった速さの移動 | 6 | 60 |  |  |  |  | 8 |  | 10 | 14 | 11 |  | 13 | 4 |
| 音程のグライド（条件つきの直線）・飛べる平滑 | 2 | 28 | 12 | 16 |  |  |  |  |  |  |  |  |  |  |
| 一次の係数（秒→k） | 9 | 32 | 3 | 3 | 3 |  | 3 | 6 | 4 | 3 | 4 |  | 3 |  |
| 立ち上がり・変化の検出 | 7 | 23 | 1 | 1 | 1 | 2 |  |  |  |  | 4 |  | 10 | 4 |
| ADSR・AR エンベロープ | 5 | 113 | 27 | 28 | 38 |  |  |  |  |  | 13 | 7 |  |  |
| PolyBLEP の波形（のこぎり・パルス・三角） | 3 | 75 | 33 | 30 |  |  |  |  |  |  | 12 |  |  |  |
| 位相の積み上げ | 9 | 53 | 11 | 4 | 6 | 8 | 4 | 7 | 5 |  | 4 | 4 |  |  |
| 0〜1 への折り返し（x - floor(x)） | 7 | 10 |  | 1 | 1 | 1 | 1 | 3 | 1 |  | 2 |  |  |  |
| LFO・揺れ | 5 | 78 | 15 | 14 |  |  | 22 | 23 | 4 |  |  |  |  |  |
| 雑音 | 3 | 11 | 4 | 4 |  |  |  |  |  |  | 3 |  |  |  |
| 種つき乱数（ハッシュ）・S&H | 4 | 22 | 5 | 2 |  |  |  |  |  |  | 7 | 8 |  |  |
| 一次のフィルター | 3 | 24 |  |  |  |  |  |  | 7 | 6 |  |  | 11 |  |
| 直流の除去 | 1 | 5 |  |  |  |  |  |  |  |  |  |  | 5 |  |
| 二次の状態変数フィルター | 5 | 106 |  |  |  |  | 19 | 17 |  | 11 | 10 |  | 49 |  |
| 四次のラダー | 2 | 50 | 29 | 21 |  |  |  |  |  |  |  |  |  |  |
| エンベロープの追従（速い上げ・遅い下げ） | 4 | 61 |  |  |  |  | 8 | 7 |  | 23 |  |  | 23 |  |
| 圧縮の曲線（しきい値・ニー） | 2 | 25 |  |  |  |  |  |  |  | 14 |  |  | 11 |  |
| 窓の最大・平均、真のピーク | 1 | 23 |  |  |  |  |  |  |  | 23 |  |  |  |  |
| メーター（区間の最大） | 1 | 10 |  |  |  |  |  |  |  | 10 |  |  |  |  |
| amp_to_db | 3 | 7 |  |  |  |  |  |  | 1 | 5 |  |  | 1 |  |
| 等しいパワーの混ぜ・パン | 5 | 21 |  |  | 2 |  | 6 | 5 |  |  |  | 2 | 6 |  |
| S 字の曲線 x²(3-2x) | 5 | 5 |  |  | 1 |  | 1 |  | 1 |  |  | 1 | 1 |  |
| 多点で読める遅延線・輪 | 3 | 84 |  |  |  |  | 30 | 29 | 25 |  |  |  |  |  |
| 4 点の三次補間 | 5 | 29 |  |  |  | 12 | 4 | 4 |  |  |  | 6 |  | 3 |
| 2 倍へ値を保つ | 3 | 7 | 3 | 1 |  |  |  |  |  |  |  |  | 3 |  |
| 2 倍で点ごとに関数・ステレオを分ける | 2 | 9 |  |  | 3 |  |  |  |  |  |  |  | 6 |  |
| 速さを落とす F64 版 | 1 | 3 |  |  |  |  | 3 |  |  |  |  |  |  |  |
| 音符から周波数 | 5 | 8 | 3 | 1 | 1 | 2 |  |  |  |  | 1 |  |  |  |
| 鍵の記憶（最後の鍵） | 2 | 134 | 64 | 70 |  |  |  |  |  |  |  |  |  |  |
| 多声の割り当て | 2 | 169 |  |  | 122 |  |  |  |  |  |  | 47 |  |  |
| 段の入切（休み・状態を消す・渡り） | 1 | 27 |  |  |  |  |  |  |  |  |  |  | 27 |  |
| 読み口の渡り（クロスフェードの頭） | 2 | 109 |  |  |  |  | 61 | 48 |  |  |  |  |  |  |
| スイッチのチャタリング除去 | 1 | 9 |  |  |  |  |  |  |  |  |  |  |  | 9 |
| クロックの追従 | 1 | 49 |  |  |  |  |  |  |  |  | 49 |  |  |  |
| 有限でない値の洗浄 | 5 | 13 |  |  |  |  | 3 | 3 | 1 | 3 |  |  | 3 |  |
| テストの補助: 途中でつまみを変える | 3 | 103 |  |  |  |  |  | 9 |  |  |  |  | 9 | 85 |
| テストの補助: 正弦の入力 | 6 | 29 |  |  |  | 3 |  | 7 | 3 | 4 |  | 5 | 7 |  |
| テストの補助: 段差の検出 | 2 | 14 |  |  | 7 |  |  |  |  |  |  |  | 7 |  |
| テストの補助: 既定のつまみ | 10 | 165 | 12 | 15 | 9 |  | 21 | 21 | 6 | 8 | 11 | 7 | 55 |  |

## 名前

- **最初の値から始まる平滑（一次）**: W01 `follow` 7、W02 `glue` 7、W03 `glide` 7、W04 `glide` 6、W05 `glide` 7、W06 `soft` 7、W11 `glide` 9
- **最初の値から始まる直線・決まった速さの移動**: W05 `ramp` 8、W07 `slew`・`fade` 10、W08 `glide` 14、W09 `slew` 11、W11 `fade` 13、W12 `slew` 4
- **音程のグライド（条件つきの直線）・飛べる平滑**: W01 `glide` 12、W02 `glide`・`follow` 16
- **一次の係数（秒→k）**: W01 `rate_of` 3、W02 （式で） 3、W03 `decay_coef` 3、W05 （式で） 3、W06 （式で） 6、W07 `one_pole_k` 4、W08 `one_pole_coef` 3、W09 （式で） 4、W11 `pole` 3
- **立ち上がり・変化の検出**: W01 （strikes の変化） 1、W02 （starts の変化） 1、W03 （trig の変化） 1、W04 （sync の 0 越え） 2、W09 `rise` 4、W11 （active && !was） 10、W12 （pressed・undo） 4
- **ADSR・AR エンベロープ**: W01 `adsr`・`Contour`・`AIM`・`ATTACK_TAUS`・`FALL_TAUS` 27、W02 `adsr`・`advance`・`Env`・`OVER` 28、W03 `adsr`・`env_step`・`EnvState`・`OpCoef`・`op_coef` 38、W09 `env`・（drum の減衰） 13、W10 （play_next の amp） 7
- **PolyBLEP の波形（のこぎり・パルス・三角）**: W01 `blep`・`blamp`・`saw`・`pulse`・`triangle` 33、W02 `blep`・`blamp`・`saw`・`pulse`・`triangle` 30、W09 `blep`・（bass の saw） 12
- **位相の積み上げ**: W01 `phase_step`・`unit`・`phasor`・`TURN` 11、W02 `phasor` 4、W03 `phasor` 6、W04 `to_phase`・`TURN`・（vco の中） 8、W05 `song_clock` 4、W06 `turn`・（wobble の中） 7、W07 `phasor` 5、W09 （bass・drum の中） 4、W10 （play_next の u） 4
- **0〜1 への折り返し（x - floor(x)）**: W02 `wrap01` 1、W03 `wrap01` 1、W04 （to_phase の中） 1、W05 （wave の中） 1、W06 `wrap01` 3、W07 （phasor の中） 1、W09 （bass・drum の中） 2
- **LFO・揺れ**: W01 `lfo`・`choose` 15、W02 `lfo`・`LfoWave` 14、W05 `wobble`・`wave` 22、W06 `wobble`・`swing`・`depth` 23、W07 （control の中） 4
- **雑音**: W01 `noise` 4、W02 `noise` 4、W09 （drum の中） 3
- **種つき乱数（ハッシュ）・S&H**: W01 `random_at` 5、W02 （lfo の held） 2、W09 `hash` 7、W10 `scramble`・`rand` 8
- **一次のフィルター**: W07 `damp` 7、W08 `mean_square` 6、W11 `hp1_tick`・`hp1` 11
- **直流の除去**: W11 `dc_block` 5
- **二次の状態変数フィルター**: W05 `svf`・`Svf`・`warp` 19、W06 `svf`・`Bands` 17、W08 `highpass` 11、W09 （bass の中） 10、W11 `svf`・`svf_tick`・`Coefs`・`coefs`・`hp2` 49
- **四次のラダー**: W01 `ladder`・`Ladder`・`impl Ladder`・`SELF_OSCILLATION` 29、W02 `ladder` 21
- **エンベロープの追従（速い上げ・遅い下げ）**: W05 `activity` 8、W06 `duck_amount` 7、W08 `envelope`・`SLOW_CHARGE`・`SLOW_RELEASE`・`SLOW_SHARE` 23、W11 `gate_gain`・（comp_gain の gr） 23
- **圧縮の曲線（しきい値・ニー）**: W08 `reduction`・`ratio_to_slope` 14、W11 `reduction` 11
- **窓の最大・平均、真のピーク**: W08 `max64`・`mean64`・`peak4`・`true_peak` 23
- **メーター（区間の最大）**: W08 `interval_peak`・`METER_RATE` 10
- **amp_to_db**: W07 （テストの db（エネルギー比）） 1、W08 `amp_to_db`・`DB_PER_OCTAVE`・`FLOOR_AMP` 5、W11 （comp_gain の中） 1
- **等しいパワーの混ぜ・パン**: W03 （engine の pan） 2、W05 `blend`・（dry・wet） 6、W06 （read_head・mix） 5、W10 （voice の to_l・to_r） 2、W11 `panner` 6
- **S 字の曲線 x²(3-2x)**: W03 `smoothstep` 1、W05 （blend の中） 1、W07 （octave_up の中） 1、W10 `ease` 1、W11 （fade の中） 1
- **多点で読める遅延線・輪**: W05 `Tape`・`record`・`play_back`・`MASK`・`MAX_READ` 30、W06 `Reel`・`write_reel`・`at_age`・`read_reel` 29、W07 `put`・`read`・`RING`・`RING_MASK` 25
- **4 点の三次補間**: W04 `read` 12、W05 （play_back の中） 4、W06 （read_reel の中） 4、W10 `hermite` 6、W12 `halfway` 3
- **2 倍へ値を保つ**: W01 `twice` 3、W02 `hold2` 1、W11 `hold2` 3
- **2 倍で点ごとに関数・ステレオを分ける**: W03 `channel` 3、W11 `shape2x`・`shape2` 6
- **速さを落とす F64 版**: W05 `take16` 3
- **音符から周波数**: W01 `key_to_hz` 3、W02 `semitones_to_hz` 1、W03 （ctl_step の中） 1、W04 （1 V/oct） 2、W09 （1 V/oct） 1
- **鍵の記憶（最後の鍵）**: W01 `Keys`・`impl Keys`・`MAX_HELD` 64、W02 `Keys`・`impl Keys`・`step`・`keys`・`MAX_KEYS` 70
- **多声の割り当て**: W03 `Slot`・`Keys`・`Inbox`・`post`・`rank`・`choose`・`release`・`impl Keys`・`drain`・`VOICES`・`QUEUE` 122、W10 `Slots`・`pick`・`assign` 47
- **段の入切（休み・状態を消す・渡り）**: W11 `section`・（gate・comp・hpf・saturate の中） 27
- **読み口の渡り（クロスフェードの頭）**: W05 `Head`・`HeadRates`・`head_rates`・`advance`・`head`・`play_head` 61、W06 `Head`・`Motion`・`advance`・`read_head` 48
- **スイッチのチャタリング除去**: W12 `debounce`・`BOUNCE` 9
- **クロックの追従**: W09 `follow_clock`・`internal_clock`・`Pos`・`HOLD` 49
- **有限でない値の洗浄**: W05 `clean` 3、W06 `finite` 3、W07 （hall の中） 1、W08 `clean` 3、W11 `finite` 3
- **テストの補助: 途中でつまみを変える**: W06 `two_parts` 9、W11 `switched` 9、W12 `Rig`・`impl Rig`・`pair` 85
- **テストの補助: 正弦の入力**: W04 （ループ） 3、W06 `tone` 7、W07 （ループ） 3、W08 （ループ） 4、W10 `tone` 5、W11 `tone` 7
- **テストの補助: 段差の検出**: W03 `worst_bend` 7、W11 `roughness` 7
- **テストの補助: 既定のつまみ**: W01 `plain` 12、W02 `plain` 15、W03 `sine` 9、W05 `plain` 21、W06 `plain` 21、W07 `plain` 6、W08 `test_params` 8、W09 `TEST_PARAMS` 11、W10 `knobs` 7、W11 `defaults` 55
