# 0 ≠ 1 に何が要るか（Lean 4.36.0、2026-12-05）

実行: `lake env lean experiments/inductive-zero-ne-one/ZeroNeOne.lean`。出力は `results.txt`。

| 節 | 何を置いたか | 結果 |
|---|---|---|
| 1 | 帰納型の `Nat`、`IsZero : Nat → Prop` | `0 ≠ 1` が通る。公理なし |
| 2 | Church 数を `Type` で量化（`CNat : Type 1`）、`X := Prop` で反復 | `czero ≠ cone` が通る。公理なし |
| 3 | Church 数を impredicative な `Prop` に置く（`PCNat : Prop`） | `pczero = pcone` が `rfl` で通る（Lean の Prop は証明を区別しない） |
| 4 | `Prop` に置いた帰納型 `PNat` | `PNat.rec` の motive の行き先は `Prop` だけ。`PNat.z = PNat.s PNat.z` が `rfl` で通る |

## 型エラー

`PCNat` から `Prop` への関数を反復で書くと、`X := Prop` を入れる所で止まる。

```lean
def PCNat : Prop := ∀ P : Prop, (P → P) → P → P
def PCIsZero (n : PCNat) : Prop := n Prop (fun _ => False) True
```

```
error: Application type mismatch: The argument
  Prop
has type
  Type
of sort `Type 1` but is expected to have type
  Prop
of sort `Type` in the application
  n Prop
```

## 読み（AI の読み）

0 ≠ 1 の証明は、どれも「データから命題への関数」（0 には True、1 には False を返す）を作り、等式で書き換えて False を得る形。この関数は値が命題そのものなので、除去の行き先が命題の宇宙になる（大きな除去）。Church 数を impredicative な宇宙に置くと、量化の範囲にその宇宙自身が入らないので、この関数が反復では書けない。Lean は宇宙を階層にしているので、Church 数を `Type 1` に上げれば書ける（節 2）。構成の計算は宇宙が `*` と `□` の 2 つだけで、`* : □` なので、`*` に置いた Church 数では `X := *` と取れない。

節 3 は構成の計算の再現ではない。Lean の Prop は定義の上で証明を区別しないので、0 = 1 が証明できてしまう。構成の計算の `*` には定義の上での証明の無関係性が無いので、この節から構成の計算で 0 = 1 が証明できるとは言えない。一次ソースで確かめたのは「0 ≠ 1 が証明できない」の方だけ（Coquand のスライド「We cannot show ¬(Eq N 0 (S 0))」）。
