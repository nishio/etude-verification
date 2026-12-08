-- コラッツの手順の回数: 止まるかは未解決の問題なので、Lean は止まることを示せない
-- 1. そのまま書くと拒まれる（Bad.lean）
-- 2. partial: 定義できて実行もできるが、証明の中では中身が見えない
partial def collatzSteps (n : Nat) : Nat :=
  if n ≤ 1 then 0 else if n % 2 == 0 then 1 + collatzSteps (n / 2) else 1 + collatzSteps (3 * n + 1)
#eval collatzSteps 27

-- 3. 燃料（fuel）: 回数の上限を引数に足して、構造的な再帰にする
def collatzFuel : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, n =>
    if n ≤ 1 then some 0
    else (collatzFuel fuel (if n % 2 == 0 then n / 2 else 3 * n + 1)).map (· + 1)
#eval collatzFuel 1000 27
example : collatzFuel 20 6 = some 8 := by rfl   -- 6→3→10→5→16→8→4→2→1

-- 4. partial_fixpoint: Option の中で、止まらないかもしれない関数を定義し、等式を証明に使える
def collatzOpt (n : Nat) : Option Nat :=
  if n ≤ 1 then some 0
  else do
    let k ← collatzOpt (if n % 2 == 0 then n / 2 else 3 * n + 1)
    pure (k + 1)
partial_fixpoint
#eval collatzOpt 27
#check collatzOpt.eq_1
