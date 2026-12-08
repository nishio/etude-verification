theorem ex9 : ∃ n : Nat, n * n = 9 := ⟨3, rfl⟩
def bad : Nat := match ex9 with | ⟨n, _⟩ => n
