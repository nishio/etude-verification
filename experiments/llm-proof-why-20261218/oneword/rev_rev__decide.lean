def sumTo : Nat → Nat
  | 0 => 0
  | n + 1 => (n + 1) + sumTo n

theorem rev_rev__decide : ∀ (l : List Nat), l.reverse.reverse = l := by
  intros
  decide
