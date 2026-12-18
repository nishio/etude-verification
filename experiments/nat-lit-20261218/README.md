# Lean の Nat は帰納型だが、数は nat_lit として持つ（2026-12-18）

西尾「LeanでNatって帰納的定義をされてる？」「この話をnat_litも含めて新しいページにしておいて」。Lean 4.36.0 で動かしたものと、カーネルのソース（タグ v4.36.0 の `src/kernel/type_checker.cpp`・`inductive.cpp`・`inductive.h`）を読んだこと。

## 動かしたもの

- `NatLit.lean`（出力は `NatLit-output.txt`）
  - `#print Nat`: `inductive Nat : Type`、構成子は `Nat.zero : Nat` と `Nat.succ : Nat → Nat`
  - `pp.all` で `(5 : Nat)` を表示すると `@OfNat.ofNat.{0} Nat (nat_lit 5) (instOfNatNat (nat_lit 5))`。`instOfNatNat` は `fun n => { ofNat := n }`
  - `(5 : Nat) = Nat.succ 4`、`(3 : Nat) = Nat.succ (Nat.succ (Nat.succ Nat.zero))` は `rfl` で通る
  - `Nat.rec (motive := fun _ => Nat) 0 (fun _ ih => ih + 2) 3 = 6` は `rfl` で通る（再帰子が数の値に当たる）
  - `2^64 * 2^64 = 2^128`（`decide`）、`123456789 * 987654321 = 121932631112635269`（`rfl`）はすぐ通る
  - `#eval 2^200` は 61 桁の数をすぐ出す
- `Slow_{100,200,400,800}.lean` と `Fast.lean`: 定義どおりに 1 段ずつ計算する自前の足し算 `myAdd` と、`Nat.add` の比べ
  - `myAdd 0 100 = 100` は `decide` と `rfl` の両方で通る
  - `myAdd 0 200` は `decide` が「maximum recursion depth has been reached」で落ち、`rfl` は通る
  - `myAdd 0 400`・`800` は両方落ちる
  - `Nat.add 0 100000 = 100000` は `decide` でも `rfl` でも通る（全体で 0.4 秒ほど）
  - 落ちたのはエラボレータ（カーネルの手前）の再帰の深さの上限（`maxRecDepth`、既定 512）。カーネルまで届いていない

## カーネルのソースで確かめたこと（v4.36.0）

- `type_checker.cpp` の `reduce_nat`: 引数が数の値（または `Nat.zero`）のとき、`Nat.succ` と次の 14 個を数のまま計算する。`Nat.add`・`Nat.sub`・`Nat.mul`・`Nat.pow`・`Nat.gcd`・`Nat.mod`・`Nat.div`・`Nat.beq`・`Nat.ble`・`Nat.land`・`Nat.lor`・`Nat.xor`・`Nat.shiftLeft`・`Nat.shiftRight`
- 同じファイル: 計算する数の大きさの上限 `LEAN_NAT_MAX_SIZE_DEFAULT = 128*1024*1024`（128 MB、環境変数 `LEAN_NAT_MAX_SIZE` で変えられる）
- `inductive.h` の再帰子の計算: 主の引数が数の値なら `nat_lit_to_constructor` で `Nat.succ (n - 1)`（0 なら `Nat.zero`）に 1 段だけ戻してから、再帰子の規則を当てる（`inductive.cpp` の `nat_lit_to_constructor`）
- `type_checker.cpp` の `is_nat_succ`: 定義上の等しさを比べるとき、数の値 n（0 でない）を `Nat.succ (n - 1)` と見る
