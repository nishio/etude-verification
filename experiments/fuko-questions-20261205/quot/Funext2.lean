theorem fe : (fun n : Nat => 0 + n) = (fun n => n) := funext Nat.zero_add
#print axioms fe
#print axioms funext
-- n + 0 の方は計算で n になるので、外延性なしで同じ
theorem fe0 : (fun n : Nat => n + 0) = (fun n => n) := rfl
#print axioms fe0
