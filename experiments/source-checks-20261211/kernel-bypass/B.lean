-- implemented_by: カーネルが見る定義と、実行されるコードが違う
def missingImpl (facts : List String) : List String := ["本人確認"]
@[implemented_by missingImpl]
def missing (facts : List String) : List String := []

theorem missing_nil : ∀ fs, missing fs = [] := fun _ => rfl
#print axioms missing_nil
#eval missing ["x"]

-- partial_fixpoint: 停止を示さずに、定義の等式で証明できる
def loopUntil (f : Nat → Bool) (n : Nat) : Option Nat :=
  if f n then some n else loopUntil f (n + 1)
partial_fixpoint

theorem loopUntil_hit (f : Nat → Bool) (n : Nat) (h : f n = true) :
    loopUntil f n = some n := by
  rw [loopUntil]; simp [h]
#print axioms loopUntil_hit
