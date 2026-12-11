# Mathlib を入れて、候補 A の崖を越えてみる（2026-12-12）

西尾「Mathlib入れれるようになったと思う」（2026-12-12）。ディスクの空きが 28GB になったので、Mathlib v4.36.0 をこのディレクトリの lake プロジェクトに入れた（`lake update` と `lake exe cache get`、キャッシュ 9117 ファイル、約 2 分、`.lake` は 7.4GB）。etude-lean 本体の lakefile には入れていない。

`../crypto-series-candidates-20261212/ShortKey.lean` では、鍵を伸ばした暗号の安全性（「効率のよい敵には見分けられない」）を数え上げの定理にできず、崖は書けなかったものとして残った。ここでは、効率という言葉を使わずに、敵 A から PRG を見分ける D を作る具体的な還元（concrete security）として書いてみる。

## 書く前に立てた予想

- M1（8 割）: 「伸ばした鍵の暗号を 1 回の暗号化で見分ける advantage は、PRG を見分ける 2 つの敵 D0・D1 の advantage の和以下」を、Mathlib の上で 80 行以内で示せる
- M2（6 割）: これで前回の「崖は定理にできない」は言い過ぎだったことになる。効率は定理の中ではなく、「D は A を 1 回呼んで足し算を 1 回するだけ」という作り方の側に出る

## 書いたもの

`CryptoCliff/PrgReduction.lean`（88 行）。動かし方は `lake exe cache get` のあと `lake env lean CryptoCliff/PrgReduction.lean`（Mathlib の読み込みを含めて 7〜20 秒）。

- 確率は、有限の型の上の一様な分布で true になる割合として、実数で書いた（`prob`）。Mathlib の `PMF` は使っていない。使ったのは有限和の並べ替え（`Fintype.sum_equiv`）、`Finset.sum_boole`、`Finset.card_image_le`、実数の不等式
- `red_uniform`: 一様な u に m を足しても一様（足し算でずらす並べ替え）
- `reduction`: どの G・どの敵 A・どの平文 m0・m1 でも、暗号を 1 回の暗号化で見分ける advantage ≤ D_{m0} の PRG の advantage + D_{m1} の PRG の advantage。D_m は「受け取った列に m を足して A に渡す」だけ
- `secure_of_prg`: G がどの D にも advantage ε 以下なら、暗号はどの A にも 2ε 以下
- `brute_force`: 鍵を全部試す D（列が G の像に入るか）の advantage は 1 − |K|/|M| 以上
- `#print axioms` は 2 本とも `propext`・`Classical.choice`・`Quot.sound`

## 結果

- M1 当たり: `reduction` は最初の 1 回で通り、系まで含めて約 50 行
- M2 当たり: 前回の「崖は定理にできない」は言い過ぎだった。具体的な還元として書けば定理になる。効率は定理の文の中ではなく、D の作り方（A を 1 回呼び、足し算を 1 回する）に出る
- 予想していなかったこと: 系 `secure_of_prg` は、鍵が短いと空虚に真になる。仮定「どの D にも ε 以下」は、`brute_force` により ε < 1 − |K|/|M| では満たせないから。仮定を「効率のよい D」に限らないと意味が無く、その「効率のよい」を Lean で書くのが、残った崖の本体。`reduction` の方は特定の D についての不等式なので、空虚にならない
- 本物のゲームの証明（VCVio・EasyCrypt）は、敵が問い合わせを繰り返す・確率的に動く・状態を持つ形で、ここ（1 回だけ見て true/false を返す決定的な敵）より広い
