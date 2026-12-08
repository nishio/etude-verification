def IsPrime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p
def Goldbach : Prop :=
  ∀ n, 4 ≤ n → n % 2 = 0 → ∃ p q, IsPrime p ∧ IsPrime q ∧ p + q = n
theorem existsWitness : ∃ n : Nat, (n = 0 ↔ Goldbach) := by
  cases Classical.em Goldbach with
  | inl h => exact ⟨0, by simp [h]⟩
  | inr h => exact ⟨1, by simp [h]⟩
def theWitness : Nat := Classical.choose existsWitness
