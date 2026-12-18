def sumTo : Nat → Nat
  | 0 => 0
  | n + 1 => (n + 1) + sumTo n

theorem add_comm__decide : ∀ (a b : Nat), a + b = b + a := by
  intros
  decide
