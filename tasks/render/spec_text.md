# 仕様の字の案（S-1521）

- 基: dev `287f4bd12` の `spec/`（§18.2 と `tools.md` §6 は `220563151` から変わっていない）。
- 独立の審査と字の監査は、まだ通していない。クラウドが選んだ細部（`README.md` の「引数」の終わり）も字に入れてある。

## §18.2（`spec/18-diagnostics.md`）

コマンドの表の `onsa probe` の行の次に足す:

````
| `onsa render <flow> [<経路>] -o <ファイル>` | 音を鳴らさずに flow を動かし、出力の音を WAV に書く（下記） |
````

````
今  : `graph`・`play`・`probe` の `<flow>` は、
新  : `graph`・`play`・`probe`・`render` の `<flow>` は、
````

````
今  : `onsa play` と `onsa probe` は、名指した flow を、
新  : `onsa play`・`onsa probe`・`onsa render` は、名指した flow を、
````

## `spec/tools.md` §6

見出しと初めの段:

````
今  : ## 6. `onsa play` と `onsa probe`
新  : ## 6. `onsa play`・`onsa probe`・`onsa render`
````

````
今  : 二つの命令は、入力の引数を同じ綴りで取る。
新  : 三つの命令は、入力の引数を同じ綴りで取る。
````

「**聴く出力**」の行:

````
今  : `play` は一つの出力だけを鳴らす。
新  : `play` は一つの出力だけを鳴らし、`render` は一つの出力だけを書く。
````

`probe` の項の次に足す:

````
- **台本**（`probe` と `render`）: `--score <ファイル>` は、一行に `<秒> <名前> <値>` を書いたテキストで、その時刻に `--set` か `--in` を打ったのと同じに働く。名前と値の綴りも同じである。`param` の入力はその時刻から値が変わり、`sample` の入力は源が替わり、イベントの入力には値が一つ届く。
  イベントの値は、`midi.Message` は std の作る関数の形（`note_on(0, 60, 100)`。`note_off`・`cc`・`bend`・`pressure`・`poly_pressure`・`program` も同じ）、`transport.Event` は `START`・`STOP`・`CONTINUE`、ほかは数である。
  時刻は、秒×レート に最も近いフレームに置く。同じフレームの行は書いた順に働く。空の行と、`//` から行の終わりまでは読まない。
  知らない名前、`init` の入力、読めない値、範囲の外の値、終わり以後の時刻は、行を示して使い方の誤りにする。
- **レート**（`probe` と `render`）: WAV の源があればそのレート、無ければ `--rate <Hz>`、どちらも無ければ 48000。源と `--rate` が違えば使い方の誤りである。
- **`render`**: `--seconds <秒>` の長さを計算し、`-o <ファイル>` に浮動小数 32 ビットの WAV を書く。長さを省けば、WAV の源があればその中の最も長い物の長さ、無ければ 1 秒である。
  欄の全てのチャンネルを書き、値は切らず、NaN もそのまま書く。終わりに、長さ、レート、チャンネルの数、最大の振幅、実効値、NaN の数を一行で示す。
````

例に足す:

````
onsa render dsp.voice --score riff.txt --seconds 4 -o riff.wav
````
