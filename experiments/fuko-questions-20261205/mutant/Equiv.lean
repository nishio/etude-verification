-- 元の関数と、比べを ≥ から > に変えた変異
def absOrig (x : Int) : Int := if x ≥ 0 then x else -x
def absMut  (x : Int) : Int := if x > 0 then x else -x
-- 変異が生き残ったとき: 全ての入力で同じと証明できれば「動きが変わらない変異」（等価な変異）
theorem equiv (x : Int) : absOrig x = absMut x := by
  unfold absOrig absMut; split <;> split <;> omega

-- 別の変異: 比べを ≥ から ≤ に。こちらは同じと言えず、違う入力が見つかる
def absMut2 (x : Int) : Int := if x ≤ 0 then x else -x
#eval ([-2, -1, 0, 1, 2] : List Int).map (fun x => (x, absOrig x, absMut2 x))
example : ∃ x, absOrig x ≠ absMut2 x := ⟨1, by decide⟩
