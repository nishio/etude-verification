-- ゴールドバッハ予想（4 以上の偶数は 2 つの素数の和）。真か偽かは分かっていない
def IsPrime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p
def Goldbach : Prop :=
  ∀ n, 4 ≤ n → n % 2 = 0 → ∃ p q, IsPrime p ∧ IsPrime q ∧ p + q = n

-- 「n = 0 ⇔ ゴールドバッハ予想」となる n が存在する。排中律で場合分けすれば証明できる
theorem existsWitness : ∃ n : Nat, (n = 0 ↔ Goldbach) := by
  cases Classical.em Goldbach with
  | inl h => exact ⟨0, by simp [h]⟩
  | inr h => exact ⟨1, by simp [h]⟩
#print axioms existsWitness

-- でも、その n が 0 か 1 かは、誰にも分からない。取り出そうとしても計算できない
noncomputable def theWitness : Nat := Classical.choose existsWitness
