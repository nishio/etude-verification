def sumTo : Nat → Nat
  | 0 => 0
  | n + 1 => (n + 1) + sumTo n

theorem len_append__rfl : ∀ (l m : List Nat), (l ++ m).length = l.length + m.length := by
  intros
  rfl
