# Mathlib を入れて、候補 A の崖を越えてみる（2026-12-12）

西尾「Mathlib入れれるようになったと思う」（2026-12-12）。ディスクの空きが 28GB になったので、Mathlib v4.36.0 をこのディレクトリの lake プロジェクトに入れた（`lake update` と `lake exe cache get`、キャッシュ 9117 ファイル、約 2 分、`.lake` は 7.4GB）。etude-lean 本体の lakefile には入れていない。

`../crypto-series-candidates-20261212/ShortKey.lean` では、鍵を伸ばした暗号の安全性（「効率のよい敵には見分けられない」）を数え上げの定理にできず、崖は書けなかったものとして残った。ここでは、効率という言葉を使わずに、敵 A から PRG を見分ける D を作る具体的な還元（concrete security）として書いてみる。

## 書く前に立てた予想

- M1（8 割）: 「伸ばした鍵の暗号を 1 回の暗号化で見分ける advantage は、PRG を見分ける 2 つの敵 D0・D1 の advantage の和以下」を、Mathlib の上で 80 行以内で示せる
- M2（6 割）: これで前回の「崖は定理にできない」は言い過ぎだったことになる。効率は定理の中ではなく、「D は A を 1 回呼んで足し算を 1 回するだけ」という作り方の側に出る

## 書いたもの

`CryptoCliff/PrgReduction.lean`（87 行）。動かし方は `lake exe cache get` のあと `lake env lean CryptoCliff/PrgReduction.lean`（Mathlib の読み込みを含めて 7〜20 秒）。3 本まとめては `lake build`（約 30 秒）。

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

## 次の試し（2026-12-12、西尾「両方やってみて」）

Mathlib が入ったので、候補 C の残った壁（本物の p が素数であること）と、候補 B の段 5（NTT が多項式の掛け算になること）を試す。

### 書く前に立てた予想

- N1（7 割）: Mathlib には 254 ビットの数を素数と示す出来合いの道具が無い（`norm_num` の素数判定は割り算を試していくので届かない）。Lucas の判定法（`lucas_primality`）に p−1 の素因数分解を渡す Pratt 証明書を自分で書くことになり、120 行以内・2 分以内で通る。p−1 に 94 ビットの素因数があるので、証明書は 2 段以上の入れ子になる
- N2（7 割）: NTT の 1 成分（X^256+1 を法とする多項式から X^2−γ を法とする多項式へ移す写像）が掛け算を保つことは、γ^128 = −1 だけを使う環の代数として 40 行以内で通る。FIPS 203 の BaseCaseMultiply がその剰余環の掛け算と同じ式であることも短く通る
- N3（5 割）: 高速な NTT（バタフライ演算の 7 段）が定義どおりの NTT と等しいことは、kernel の計算で確かめようとすると 1 分を超えるか、通らない。通すには Cooley–Tukey の帰納法を書くことになり、N2 の 5 倍以上の行数になる

### 書いたもの

`CryptoCliff/Bn254Prime.lean`（122 行、`lake env lean` で 7 秒）

- `pm`・`powMod`・`powMod_eq`: 2 進の繰り返し 2 乗で a^b % m を計算する関数と、それが a^b % m に等しいこと。Mathlib の `Mathlib/Tactic/NormNum/PowMod.lean` は `reduce_mod_char` の中でだけ使われ、`norm_num` の `Nat.mod` には繋がっていない（ファイルの TODO に書いてある）ので、自分で書いた
- `lucas_nat`: `lucas_primality` を、自然数の計算（`decide +kernel` で kernel が確かめる。コンパイラは信頼しない）で埋められる形にしたもの。p−1 = ∏ q^e と、各 q が素数であることと、a^(p−1) ≡ 1、a^((p−1)/q) ≢ 1 を渡す
- 証明書は sympy で探した（底 a と p−1 の分解）。Lucas の段は 9 つ、入れ子は r → 1670836401704629 → 5156902474397 → 12048837557 の 4 段。10^6 未満の素因数は `norm_num`
- `prime_r`: circom の既定の素数 r（BN254 のスカラー体の位数、254 ビット）は素数
- `isPrime_r`: `ZkSteps.lean`・`LessThan.lean` の仮定 `IsPrime p` を r が満たす
- `lessThan_bound`・`lessThan_bound_tight`: n ≤ 252 なら `lessThan_sound` の仮定 2^(n+1) < r が成り立ち、n = 253 では成り立たない。circomlib の LessThan の `assert(n <= 252)` は、この仮定が成り立つ最大の n
- わざと壊した確かめ: 底を 5 から 4（平方数）に変えると `decide` が偽を示して止まる。r を r+2 に変えると p−1 の積が合わず止まる

`CryptoCliff/KyberNtt.lean`（218 行、9 秒）。FIPS 203 の PDF（p.24–27 の §4.3、Algorithm 9・11・12、p.44 の付録 A）を読んで書き写した

- `baseCaseMultiply`・`baseCase_eq_mul`: Algorithm 12 は、Mathlib の `QuadraticAlgebra Zq γ 0`（ω^2 = γ）の掛け算と同じ式（式 (4.14)）
- `layer`・`ntt`: Algorithm 9 の 1 段を「各位置の新しい値を古い値から決める関数」として書き、7 段重ねたもの。in place の 2 重ループからこの形への書き写しは読んで確かめただけで、定理の外にある
- `tableA_ok`: 書き写した BitRev7 と ζ = 17 が、付録 A の表（PDF から写した 128 個）と一致する
- `butterfly_lo`・`butterfly_hi`: バタフライ演算 1 段の補題。x^L = z なら前半の L 個を x で評価した値が、もとの 2L 個を評価した値に等しい（後半は x^L = −z で）。どの可換環 R・R 代数 S でも成り立つ
- `zs_sq`・`c_last`・`γ_pow`: 段をつなぐ 127 個、最後の段の 128 個、γ_b^128 = −1 の 128 個の計算（`decide +kernel`）
- `invariant`: k 段のあとのブロック b は、x^(256/2^k) = c_{k,b} となるどの x で評価しても入力全体と同じ値（Cooley–Tukey の帰納法）
- `ntt_component`: 式 (4.12)・(4.13)。`ntt` の 2b・2b+1 番目は、入力を X^2 − γ_b で割った余り
- `ntt_mul`: 式 (4.9) の成分ごとの形。次数 256 未満の f・g と、X^256+1 を法とする積 h について、h の NTT の第 b 成分 = BaseCaseMultiply(f の NTT の第 b 成分, g の NTT の第 b 成分, γ_b)
- 扱っていないもの: Algorithm 10（逆変換）、NTT が全単射であること（式 (4.10) の分解と中国剰余定理）、C の実装（pq-crystals の ref は Montgomery 形式の int16 で、並びも違う）
- わざと壊した確かめ: zeta の添字を 1 ずらすと `zs_sq`・`c_last` の `decide` が偽を示す。後半のバタフライ演算の符号を + にすると `butterfly_hi` が通らない。BaseCaseMultiply から γ を落とすと `baseCase_eq_mul` が通らない
- `#print axioms` は 3 本（`prime_r`・`lessThan_bound`・`ntt_mul`）とも `propext`・`Classical.choice`・`Quot.sound`

### 結果

- N1 当たり: Mathlib に Pratt 証明書の道具は無く、累乗の余りの計算も `norm_num` からは使えなかったので、`powMod` から自分で書いた。素数の証明までで 108 行、7 秒。入れ子は 4 段（予想は 2 段以上）
- N2 当たり（形は予想と違う）: 環準同型を組み立てる代わりに、「ω^2 = γ_b の環で ω^256 = −1、だから X^256+1 で割った余りを ω で評価しても値は変わらない」と書いた。BaseCaseMultiply がその環の掛け算であることは `QuadraticAlgebra` の掛け算の定義そのもので、`ext; simp; ring` の 3 語で通った
- N3 外れ（前半は試していない）: kernel の計算で高速版と定義どおりの版を比べる道は試さず、最初から Cooley–Tukey の帰納法を書いた。バタフライ演算の 2 補題と帰納法で約 75 行、N2（約 30 行）の 2.5 倍で、5 倍には届かなかった。短く済んだのは、ブロックの中身を「x^L = z となる x で評価した値」で言ったから。バタフライ演算 1 段が「和を前後に 2 つに割る」だけになり、ζ の具体的な値は 383 個の有限の計算として kernel に任せられた
- 予想していなかったこと: FIPS 203 の付録 A の表と書き写した BitRev7 を突き合わせる `tableA_ok` を入れたら、PDF から表を写すときの自分の切り出しの誤り（最後の 8 個を落とした）が見つかった
