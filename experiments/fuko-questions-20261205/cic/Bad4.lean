-- もし f n = f n + 1 が使えたら False が出る
example (f : Nat → Nat) (h : ∀ n, f n = f n + 1) : False := by
  have := h 0; omega
