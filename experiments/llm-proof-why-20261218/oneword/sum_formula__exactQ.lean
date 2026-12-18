def sumTo : Nat → Nat
  | 0 => 0
  | n + 1 => (n + 1) + sumTo n

theorem sum_formula__exactQ : ∀ (n : Nat), 2 * sumTo n = n * (n + 1) := by
  intros
  exact?
