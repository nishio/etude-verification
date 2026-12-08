-- 1. 証明を「実行」する: 簡約すると何になるか
theorem zero_add' : ∀ n : Nat, 0 + n = n := by
  intro n; induction n with
  | zero => rfl
  | succ k ih => rw [Nat.add_succ, ih]

set_option pp.proofs true in
#reduce (proofs := true) zero_add' 3

-- 存在の証明から証拠を取り出す（データの側に置けば実行できる）
def root9 : { n : Nat // n * n = 9 } := ⟨3, rfl⟩
#eval root9.val

theorem ex9 : ∃ n : Nat, n * n = 9 := ⟨3, rfl⟩
-- Prop の ∃ からは、計算で証拠を取り出せない
-- def bad : Nat := match ex9 with | ⟨n, _⟩ => n

-- 2. 止まらない関数があると何でも示せる
-- def f (n : Nat) : Nat := f n + 1
-- partial def loop : False := loop
