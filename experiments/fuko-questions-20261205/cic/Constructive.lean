-- 自然数の等しさは、排中律なしで場合分けできる（決められる命題）
theorem natEqOrNot (n m : Nat) : n = m ∨ n ≠ m :=
  match Nat.decEq n m with
  | isTrue h => .inl h
  | isFalse h => .inr h
#print axioms natEqOrNot

-- 任意の命題の排中律は、公理が要る
theorem emAny (p : Prop) : p ∨ ¬p := Classical.em p
#print axioms emAny

-- 「排中律が成り立たないことはない」は、公理なしで示せる
theorem notNotEm (p : Prop) : ¬¬(p ∨ ¬p) :=
  fun h => h (.inr (fun hp => h (.inl hp)))
#print axioms notNotEm
