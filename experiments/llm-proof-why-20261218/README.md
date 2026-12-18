# LLM はなんで証明できるのか: 書く台本と、カーネルが受け取る項の大きさ（2026-12-18）

Lean勉強会1（2026-12-18）の最後に出た問い「LLM がなんで証明できるのかわからない。（証明項を作る = パズルを解く）」に答えるために動かしたもの。答えは Cosense の「LLMは証明項を組み立てずに短い台本を書いて検査器の答えで直す」（https://scrapbox.io/etude-verification/LLM%E3%81%AF%E8%A8%BC%E6%98%8E%E9%A0%85%E3%82%92%E7%B5%84%E3%81%BF%E7%AB%8B%E3%81%A6%E3%81%9A%E3%81%AB%E7%9F%AD%E3%81%84%E5%8F%B0%E6%9C%AC%E3%82%92%E6%9B%B8%E3%81%84%E3%81%A6%E6%A4%9C%E6%9F%BB%E5%99%A8%E3%81%AE%E7%AD%94%E3%81%88%E3%81%A7%E7%9B%B4%E3%81%99 ）、この実験の解説は「教科書の補題はLeanのタクティク1語でほぼ閉じる」（https://scrapbox.io/etude-verification/%E6%95%99%E7%A7%91%E6%9B%B8%E3%81%AE%E8%A3%9C%E9%A1%8C%E3%81%AFLean%E3%81%AE%E3%82%BF%E3%82%AF%E3%83%86%E3%82%A3%E3%82%AF1%E8%AA%9E%E3%81%A7%E3%81%BB%E3%81%BC%E9%96%89%E3%81%98%E3%82%8B ）。予想は動かす前に `PREDICTIONS.md` に書いた。Lean 4.36.0、Mathlib なし（コアのライブラリだけ）。

## 動かし方

```
python3 gen.py            # oneword/ に 12 主張 × 6 タクティク = 72 ファイル
ls oneword/*.lean | xargs -P 8 -I{} sh -c 'lake env lean {} > {}.out 2>&1'   # repo の根で
python3 table.py          # oneword-table.md
python3 gen_size.py       # size/ に、閉じた組と手書きの項の大きさを数えるファイル
```

`induct/` は和の公式を帰納法と組み合わせて試したもの。

## 結果

### P2: タクティク 1 語（`intros` の後）で閉じるか → 12 個のうち 11 個（予想どおり）

`oneword-table.md` のとおり。`grind` は 11 個を閉じ、`exact?` も 11 個で証明を見つけた。閉じなかったのは帰納法の要る `2 * sumTo n = n * (n + 1)` だけ。

`exact?` が見つけた 11 個のうち 9 個は、ライブラリにすでにある定理を引いただけ（`Nat.zero_add`、`Nat.add_comm`、`Nat.add_assoc`、`Nat.mul_add`、`List.reverse_reverse`、`List.length_append`、`Nat.lt_succ_of_le` など）。残る 2 個（S と三段論法）は、仮定の関数を組み合わせた項を作った。

1 回目は 72 個の定理を 1 つのファイルに並べたため、失敗した定理（sorry 入り）も環境に入り、`exact?` がそれを引いて「閉じた」ように見えた（和の公式も含め 12/12）。1 組 1 ファイルに分けて直した。

### P1: カーネルが受け取る項は、書いた台本より大きいか → `omega`・`grind` では大きい、`simp` では大きくない（半分外れ）

`size-results.txt`。大きさは、形の違う部分項の数（同じ形は 1 回と数える）。補助の定理（`grind` と `omega` は 1 つ作る）も足した。

- 物差し: 手で書いた S の項 `fun _ _ _ f g a => f a (g a)`（28 字）は 18。三段論法 `fun _ _ a f => f a` は 10
- `intros` と `omega`（13 字）: 222〜553
- `intros` と `grind`（13 字）: 63〜337
- `intros` と `simp`（12 字）: 13〜85。ライブラリの定理（`Nat.add_zero` など）を名前で引いて書き換えるので、項は小さい。仕事はその定理を証明したときに済んでいる
- 和の公式 `induction n <;> grind [sumTo]`（30 字）: 902、補助の定理 2 つ

なので「書く側が組み立てるのは項より小さい」は、`omega`・`grind` では項を Lean が作るから、`simp`・`exact?` では既にある定理を引くから、のどちらかで成り立つ。

### P3: 帰納法の要る式は 1 語では閉じず、`induction n` と 1 語なら閉じる → 予想どおり

- `grind [sumTo]` だけ: 閉じない
- `induction n <;> grind [sumTo]`: 閉じる
- `induction n <;> simp [sumTo] <;> grind`: 閉じる
- `induction n <;> simp [sumTo]`、その後に `omega`: 閉じない（掛け算が入るので `omega` の範囲外）

### P4: 間違った台本へのエラーは、残ったゴールを名指しするか → する

`induct/wrong_base_only.lean`（`succ` の場合も `rfl` で済ませようとした）へのエラー:

```
error: Tactic `rfl` failed: The left-hand side
  2 * sumTo (k + 1)
is not definitionally equal to the right-hand side
  (k + 1) * (k + 1 + 1)

case succ
k : Nat
ih : 2 * sumTo k = k * (k + 1)
⊢ 2 * sumTo (k + 1) = (k + 1) * (k + 1 + 1)
```

どの場合で、使える仮定（`ih`）が何で、何を示せばよいかが出る。

## 限り

- 主張はどれも教科書の易しいもの。競技の問題は 1 語では閉じない。そこでは補題への分け方の選びと、何千回の試しが効く（論文の数字は Cosense の「検査器が採点するのでLLMの証明器は何千回でも試せて練習も積める」 https://scrapbox.io/etude-verification/%E6%A4%9C%E6%9F%BB%E5%99%A8%E3%81%8C%E6%8E%A1%E7%82%B9%E3%81%99%E3%82%8B%E3%81%AE%E3%81%A7LLM%E3%81%AE%E8%A8%BC%E6%98%8E%E5%99%A8%E3%81%AF%E4%BD%95%E5%8D%83%E5%9B%9E%E3%81%A7%E3%82%82%E8%A9%A6%E3%81%9B%E3%81%A6%E7%B7%B4%E7%BF%92%E3%82%82%E7%A9%8D%E3%82%81%E3%82%8B ）
- 大きさは部分項の数で、カーネルの検査の時間ではない。ライブラリの定理の中身は数えていない
