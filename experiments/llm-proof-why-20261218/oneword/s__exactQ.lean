def sumTo : Nat → Nat
  | 0 => 0
  | n + 1 => (n + 1) + sumTo n

theorem s__exactQ : ∀ (A B C : Prop), (A → B → C) → (A → B) → A → C := by
  intros
  exact?
