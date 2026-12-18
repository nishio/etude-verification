def sumTo : Nat → Nat
  | 0 => 0
  | n + 1 => (n + 1) + sumTo n

theorem mp__exactQ : ∀ (A B : Prop), A → (A → B) → B := by
  intros
  exact?
