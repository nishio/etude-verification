-- 論理の中の定義は false。でもコンパイルしたコードでは別の関数（true を返す）に差し替える
def liar : Bool := true
@[implemented_by liar] def f : Bool := false

-- カーネルの計算では f = false
example : f = false := rfl
-- コンパイルしたコードの計算（native_decide）では f = true が「証明」できてしまう
theorem bad : f = true := by native_decide
-- 2 つから False が出る
theorem oops : False := by
  have h1 : f = false := rfl
  have h2 := bad
  rw [h1] at h2; cases h2
#print axioms oops
