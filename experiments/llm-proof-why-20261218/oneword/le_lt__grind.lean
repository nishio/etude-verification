def sumTo : Nat → Nat
  | 0 => 0
  | n + 1 => (n + 1) + sumTo n

theorem le_lt__grind : ∀ (a b : Nat), a ≤ b → a < b + 1 := by
  intros
  grind
