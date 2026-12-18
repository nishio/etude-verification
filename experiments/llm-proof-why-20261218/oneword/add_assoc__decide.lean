def sumTo : Nat → Nat
  | 0 => 0
  | n + 1 => (n + 1) + sumTo n

theorem add_assoc__decide : ∀ (a b c : Nat), a + b + c = a + (b + c) := by
  intros
  decide
