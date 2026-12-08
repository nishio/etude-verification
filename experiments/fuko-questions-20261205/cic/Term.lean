-- タクティクで書いた証明
theorem andSwap (p q : Prop) (h : p ∧ q) : q ∧ p := by
  constructor
  · exact h.2
  · exact h.1
#print andSwap

-- 同じ定理を、項で直接書く
theorem andSwap' (p q : Prop) (h : p ∧ q) : q ∧ p := ⟨h.2, h.1⟩
#print andSwap'
