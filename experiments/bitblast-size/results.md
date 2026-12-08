# ビットブラストした回路の大きさ（Lean 4.36.0 の bv_decide、2026-12-05）

実行: `lake env lean experiments/bitblast-size/BitblastSize.lean`。出力は `results.txt`（`set_option trace.Meta.Tactic.bv true` の「AIG has N nodes」）。

`x + y ≠ z` と `x * y ≠ z`（どちらも偽なので、ソルバは反例を返す）を幅ごとに bv_decide に渡し、ビットブラストした AIG（AND と NOT だけの回路）の節の数を見た。

| 幅 | 足し算の AIG | 掛け算の AIG | 掛け算 ÷ 足し算 |
|---|---|---|---|
| 8 | 108 | 400 | 3.7 |
| 16 | 220 | 1,628 | 7.4 |
| 32 | 444 | 6,580 | 14.8 |
| 64 | 892 | 26,468 | 29.7 |

- 足し算は幅が 2 倍で約 2 倍（幅に比例）、掛け算は約 4 倍（幅の 2 乗）
- 実装: 足し算は ripple carry adder（`Std/Tactic/BVDecide/Bitblast/BVExpr/Circuit/Impl/Operations/Add.lean` の冒頭の説明）、掛け算は `BitVec.mulRec`（右辺のビット s ごとに `x <<< s` を足すかを分ける、`Init/Data/BitVec/Bitblast.lean`）をまねた回路（`Mul.lean` の冒頭の説明）。幅 n の掛け算は n 個の n ビットの足し算になるので 2 乗で増える、というのが AI の読み
- AIG の節の数は CNF の節の数とは違う（AIG から CNF に直すときに変わる）。ここで見たのは増え方
