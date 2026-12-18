def sumTo : Nat → Nat
  | 0 => 0
  | n + 1 => (n + 1) + sumTo n

theorem zero_add__simp : ∀ (x : Nat), 0 + x = x := by
  intros
  simp
