def sumTo : Nat → Nat
  | 0 => 0
  | n + 1 => (n + 1) + sumTo n

theorem mul_add__omega : ∀ (a b c : Nat), a * (b + c) = a * b + a * c := by
  intros
  omega
