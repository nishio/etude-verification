/- decide は全ての場合を 1 つずつ数える。場合の数で時間がどう伸びるか -/
set_option maxRecDepth 100000
def S5 (a b c d e : Fin 4) : Bool := a.val + b.val + c.val + d.val + e.val ≤ 15
theorem t4_5 : ∀ a b c d e : Fin 4, S5 a b c d e = true := by decide      -- 4^5 = 1,024 通り
def S6 (a b c d e f : Fin 5) : Bool := a.val + b.val + c.val + d.val + e.val + f.val ≤ 24
theorem t5_6 : ∀ a b c d e f : Fin 5, S6 a b c d e f = true := by decide  -- 5^6 = 15,625 通り
