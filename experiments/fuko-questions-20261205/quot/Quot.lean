-- 自然数の組 (a, b) を「a − b」と読み、a + d = b + c なら同じとみなす
def R (p q : Nat × Nat) : Prop := p.1 + q.2 = p.2 + q.1
def MyInt := Quot R

-- (3, 5) と (0, 2) は同じ（3 + 2 = 5 + 0）
theorem same : (Quot.mk R (3, 5) : MyInt) = Quot.mk R (0, 2) := Quot.sound rfl
#print axioms same

-- 組から Lean の Int への関数。同じとみなす組には同じ値を返すので、商型の上に持ち上げられる
def toInt : MyInt → Int :=
  Quot.lift (fun p => (p.1 : Int) - p.2) (by
    intro p q h; simp only [R] at h; omega)
#eval toInt (Quot.mk R (3, 5))
#eval toInt (Quot.mk R (0, 2))
