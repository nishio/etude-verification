/-! Lean の Nat は帰納型だが、数は nat_lit として持ち、決まった関数だけ数のまま計算する（Lean 4.36.0、2026-12-18） -/

-- 1. 定義は帰納型
#print Nat

-- 2. `5` と書くと、OfNat.ofNat を通して、数の値 nat_lit 5 が入る
set_option pp.all true in
#check (5 : Nat)
#print instOfNatNat

-- 3. 数の値は succ の形と同じものとして扱われる
example : (5 : Nat) = Nat.succ 4 := rfl
example : (3 : Nat) = Nat.succ (Nat.succ (Nat.succ Nat.zero)) := rfl

-- 4. 再帰子（帰納法）は数の値にも当たる。カーネルは数の値を 1 段ずつ succ の形に戻す
example : Nat.rec (motive := fun _ => Nat) 0 (fun _ ih => ih + 2) 3 = 6 := rfl

-- 5. 決まった関数（Nat.add・Nat.mul・Nat.pow など）は数のまま計算する。大きな数でもすぐ
example : 2^64 * 2^64 = 2^128 := by decide
example : 123456789 * 987654321 = 121932631112635269 := rfl

-- 6. 自分で書いた足し算は、定義どおり 1 段ずつ計算する
def myAdd : Nat → Nat → Nat
  | a, 0 => a
  | a, n + 1 => myAdd a n + 1

example : myAdd 2 3 = 5 := rfl

-- 7. 実行時も多倍長整数
#eval 2^200
