-- F* の nat = x:int{x >= 0} に当たるものを Lean で書くと、部分型（Subtype）になる
def MyNat := { x : Int // x ≥ 0 }
-- 値を作るときに、条件の証明を自分で渡す
def three : MyNat := ⟨3, by decide⟩
-- 使うときは、中の値を明示して取り出す
#eval three.val + 1
-- 条件を満たさない値は作れない
-- def bad : MyNat := ⟨-1, by decide⟩
-- 依存型の例: 返す型が引数の値で変わる
def zeros (n : Nat) : Vector Int n := Vector.replicate n 0
#check zeros 3
