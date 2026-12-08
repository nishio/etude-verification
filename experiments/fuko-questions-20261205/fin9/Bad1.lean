def fromNat (n : Nat) (h : n < 9) : Fin 9 := ⟨n, h⟩
#eval fromNat 9 (by decide)
