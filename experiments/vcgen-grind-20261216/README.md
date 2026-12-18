# vcgen と grind が何をしているかを動かして見る（2026-12-16）

西尾「これ（井上亜星さんの TPP2026 のスライド https://speakerdeck.com/inoueasei/slide-aa115490-ea99-4286-9de2-40794f4e861f ）の vcgen と grind について解説して」。解説（Cosense の「vcgen」 https://scrapbox.io/etude-verification/vcgen が入口で、そこから 20 ページ。検証条件を証明する側は「grind」 https://scrapbox.io/etude-verification/grind ）に書いたことを、ここで動かして確かめた。

- Lean は 4.36.0（この repo の `lean-toolchain`）。標準ライブラリだけを使う
- 動かし方: repo の根で `lean experiments/vcgen-grind-20261216/<file>.lean`
- わざとエラーを出しているファイルがある（「通らないこと」を見せるため）。下の表に書いた
- スライドの例をそのまま動かして通ることは、前に `experiments/source-checks-20261211/mvcgen/` で確かめてある。ここは、その途中で何が起きているかを見る

| ファイル | 何を見るか | 結果（2026-12-16） |
|---|---|---|
| `RevGoals.lean` | 手続き的 reverse の、do をほどいた形（`#print`）、`Id.of_run_eq_wp` の前と後のゴール、`vcgen` の後のゴール | ほどいた形は `forIn xs ys fun x __s => …`。`vcgen` の後は検証条件が 2 つ（入口、1 回分） |
| `RevSteps.lean` | `vcgen (stepLimit := some k)` で k = 0〜6。`vcgen` が 1 歩ずつ何をするか | 0: 何もしない、1: `have ys := []` を文脈へ、2: つなぎ（bind）をほどく、3: `for` にループの規則を当てて 3 つに分ける、4〜5: 出口の条件が自明になって消える、6: 1 回分の条件の中へ進む |
| `RevInvariant.lean` | `with grind` と書く、不変条件を渡さない、間違った不変条件を渡す、`apply Id.of_run_eq_wp` を飛ばす | `with grind` は「expects a `grind`-mode discharging step」で拒まれる。不変条件を渡さないと `?inv1` の穴の入った 3 つ（入口・出口・1 回分）が残る。`ys = pref` を渡すと `finish` が落ち、どの検証条件が通らないかが出る。`apply` を飛ばすと「vcgen: could not determine the program type of the goal」 |
| `ExpoGoals.lean` | 繰り返し自乗法の、do をほどいた形と、`vcgen` の後のゴール | `while` は `forIn { } (x, y, e) fun x __s => …`（可変変数 3 つが 1 つの組になる）。検証条件は 5 つ |
| `ExpoEach.lean` | 5 つの検証条件を 1 つずつ `grind` に渡す。補題なし、補題を 1 つずつ、スライドの `with finish` | 補題なしでは vc1・vc2 が通り、vc3・vc4・vc5 が落ちる（エラー 3 つ）。vc3 に `pow_odd_step`、vc4 に `pow_even_step`、vc5 に `pow_exit` を渡すと通る。`#print axioms` は標準の 3 つ |
| `ExpoMeasure.lean` | 繰り返し自乗法を `root = 3`、`n = 5` で動かした周ごとの値と、停止の尺度を渡さないときの `vcgen` | 周ごとの `(x, y, e, y * x ^ e)` は `(3,1,5,243)`、`(3,3,4,243)`、`(9,3,2,243)`、`(81,3,1,243)`、`(81,243,0,243)`。尺度を渡さないと `⊢ Variant (Nat × Nat × Nat) Prop` というゴールが残り、検証条件に穴 `?inv2` が出る（定理はエラーになる） |
| `GrindParts.lean` | `grind` の仕組み（合同閉包、E-matching、線形算術、環、場合分け）と、`grind` が補題なしでは示せない冪の事実、補題の渡し方、失敗の報告。変数の名前はプログラムに合わせた | エラー 12（どれもわざと）: `grind only` での reverse の条件、`-splitIte`、冪の事実 3 つ、`e = 0 → x ^ e = 1`、`x ^ e = x ^ 0`、`x ^ (a * b) = (x ^ a) ^ b`、`(x * x) ^ e = x ^ (2 * e)`、`(x * x) ^ e = x ^ e * x ^ e`、`grind [= pow_odd_step]`、補題なしの奇数の枝。通るもの: `x ^ (e + 1) = x * x ^ e`、`x ^ (a + b) = x ^ a * x ^ b`、`e = k + 1` を仮定した `x * x ^ (e - 1) = x ^ e`、`¬0 < e` を仮定した `f e = f 0`、人が場合分けを書いた `cases e <;> grind`（奇数の枝の事実と、条件が偽の事実）。trace に、当てはめられた定理（`List.reverse_concat`、`pow_odd_step`、`pow_exit` が 2 回、`[=_ pow_odd_step]` では 3 回）が出る。`grind?` は `instantiate only [pow_odd_step]` のあと `ring` という手順を出す。最後の失敗の報告に `x := 0`、`e := 1`、`「x ^ (e - 1)」 := 0` の割り当てが出る |

## Dafny で同じ題材（2026-12-16）

スライドの想定質問「Dafny で簡単に証明できることは Lean でもやはり簡単にできるの？」（発表者の宿題）に、この 1 題だけ当てる。Dafny 4.11.0 と Z3 4.12.2（`experiments/dafny-tictactoe/` の `.dotnet/`・`.tools/dafny`・`.venv/bin/z3` に入れたもの。道具そのものはこの repo に入っていない。無ければ PATH の `dafny` を使う）。動かし方は `python3 experiments/vcgen-grind-20261216/dafny/run.py`。

Dafny には冪の演算子が無いので、`Pow` を再帰の関数として自分で定義する（Lean の `^` は標準ライブラリのもの）。不変条件 `y * Pow(x, e) == Pow(root, n)` と `decreases e` は Lean 版と同じ。

### 予想（動かす前に書いた。2026-12-16）

- P1: 補題なし（`dafny/expo_nolemma.dfy`）は通らない。落ちるのは偶数の枝で、「不変条件が保たれない」と出る（自信: 高）
- P2: 奇数の枝と、ループを抜けた後の事後条件は、補題なしで通る。`Pow` の定義を 1 回開けば出る事実（`Pow(x, e) == x * Pow(x, e - 1)`、`Pow(x, 0) == 1`）なので（自信: 高）
- P3: 偶数の枝のための補題 `Pow(x * x, k) == Pow(x, 2 * k)` を 1 つ足して呼べば通る。補題の数は Lean の 3 に対して 1（自信: 中〜高）
- P4: その補題は、Dafny の自動の帰納法だけでは通らず、中に 1〜2 行の手がかりが要る（自信: 中）

### 結果（2026-12-16、`dafny/results.txt`）

- P1 当たり: `expo_nolemma.dfy` は「this invariant could not be proved to be maintained by the loop」。枝ごとに assert を置いた `expo_nolemma_where.dfy` で落ちるのは偶数の枝だけ
- P2 当たり: 奇数の枝の assert と事後条件は補題なしで通る
- P3 当たり: `expo_lemma_auto.dfy`（補題 `PowSquare` を 1 つ、偶数の枝で呼ぶ）は「4 verified, 0 errors」
- P4 外れ: 補題の中身は空で通った。`{:induction false}` を付けた `expo_lemma_noinduction.dfy` は「a postcondition could not be proved」なので、通しているのは Dafny の自動の帰納法
- 足した確かめ: `Pow` に `{:fuel 0,0}`（定義を開かせない）を付けた `expo_nofuel_where.dfy` は、奇数の枝・偶数の枝・事後条件の 3 つで落ちる。Lean の `grind` が何も足さないときに落ちる 3 つと同じ所。Dafny が補題 2 つ分だけ楽なのは、再帰の関数の定義を自動で開くから（Dafny Reference Manual の `{:fuel}`: 既定は 1,2）
- 予想に無かったこと: `var x := root;` と型を書かないと `int` と見なされ、「value does not satisfy the subset constraints of 'nat'」になる（`nat` と書いて直した）
- 解説: Cosense の「繰り返し自乗法の補題はDafnyでは1つでLeanでは3つ要った」 https://scrapbox.io/etude-verification/%E7%B9%B0%E3%82%8A%E8%BF%94%E3%81%97%E8%87%AA%E4%B9%97%E6%B3%95%E3%81%AE%E8%A3%9C%E9%A1%8C%E3%81%AFDafny%E3%81%A7%E3%81%AF1%E3%81%A4%E3%81%A7Lean%E3%81%A7%E3%81%AF3%E3%81%A4%E8%A6%81%E3%81%A3%E3%81%9F

## ここに無いもの

- repo の外で動かしたとき、elan が Lean 4.37.0 を取ってきて、`RevGoals.lean` はそこでも同じ 2 つの検証条件になった（仮定の見え方は少し違う）。ほかのファイルは 4.37.0 では動かしていない
