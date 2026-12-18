# S の間違った証明を区別するのに依存型は要るか（2026-12-18）

勉強会の資料「Lean勉強会1」（https://scrapbox.io/etude-verification/Lean%E5%8B%89%E5%BC%B7%E4%BC%9A1 ）に、はじめ「「全ての A、B、C について」が書けて初めて、S の間違った証明を区別できる」と書いていた。西尾の問い「A,B,Cの方をプリミティブとして入れたらできたの？」を確かめるために作った。

## 中身

- `atoms.py`: mini-lean §1 の `stlc.py`（単純型付きラムダ計算の型検査器、https://github.com/nishio/mini-lean ）に、中身を何も知らない基本の型 `Atom` を足し、S（`λ f g x, f x (g x)`）と間違い 2 つ（`f x x`・`g x`）を検査する。`stlc.py` には手を入れない
- `atoms-output.txt`: その出力
- `Atoms.lean`・`atoms-lean-output.txt`: 本物の Lean（4.36.0）で同じこと。A・B・C を `axiom A : Prop` のように中身の無い命題として置き、`∀` を書かずに S と間違い 2 つを検査する。全部を 1 つの命題 N にした版と、`∀` を書いた版も並べた。わざと拒ませる行が 3 つあり、終了コードは 1

## 動かし方

```
git clone https://github.com/nishio/mini-lean
python3 atoms.py mini-lean
lean Atoms.lean
```

## 結果（Python 3.14.4、Lean 4.36.0）

- A・B・C を別々の基本の型にすると、正しい S は `(A → B → C) → (A → B) → A → C`、`f x x` は「引数の型が合わない」で拒まれ、`g x` は型の最後が C でなく B になる
- A・B・C を全部同じ基本の型にすると（基本の型が `nat` 1 つしかない §1 と同じ状況）、3 つとも同じ型になる
- Lean でも同じ。A・B・C を別々の `axiom` にすると、`f x x` は「Application type mismatch」（x の型は A、求められているのは B）、`g x` は「Type mismatch」（`g x` の型は B、求められているのは C）で拒まれる。1 つの命題 N だけにすると、`f x x` も `g x` も通る
- `∀` を書かない S（`s_ok`）は、その A・B・C についての定理で、ほかの命題 P・Q・R には当てられない（「Type mismatch」）。`∀ (A B C : Prop), …` と書いた `s_all` は `s_all P Q R` で当てられる
- 間違いを区別できるのは、依存型だからではなく、A・B・C が別々の型だから。依存型（Π 型）で増えるのは「全ての A、B、C について」を言語の中で書けること
