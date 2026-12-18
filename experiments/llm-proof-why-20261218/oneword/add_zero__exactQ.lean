def sumTo : Nat → Nat
  | 0 => 0
  | n + 1 => (n + 1) + sumTo n

theorem add_zero__exactQ : ∀ (x : Nat), x + 0 = x := by
  intros
  exact?
