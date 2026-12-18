def sumTo : Nat → Nat
  | 0 => 0
  | n + 1 => (n + 1) + sumTo n

theorem one_add_one__grind : 1 + 1 = 2 := by
  intros
  grind
