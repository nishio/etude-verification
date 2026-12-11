example (h : ∃ (n : Nat), n > 0) : Nat := h.1
def pick (h : ∃ (n : Nat), n > 0) : Nat :=
  match h with
  | ⟨w, _⟩ => w
example (h : ∃ (n : Nat), n > 0) : ∃ (m : Nat), m > 0 ∧ m ≥ 1 := by
  obtain ⟨w, hw⟩ := h
  exact ⟨w, hw, hw⟩
example (s : (n : Nat) × (n > 0 : Prop)) : Nat := s.1
example (s : { n : Nat // n > 0 }) : Nat := s.1
example : (⟨0, trivial⟩ : ∃ (n : Nat), True) = ⟨1, trivial⟩ := rfl
#check @Exists.rec
def pick2 (h : ∃ (n : Nat), n > 0) : Nat := Classical.choose h
noncomputable def pick3 (h : ∃ (n : Nat), n > 0) : Nat := Classical.choose h
#print axioms pick3
