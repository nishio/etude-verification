inductive Cell | empty | x | o deriving DecidableEq, Repr

-- マスを Fin 9（0〜8 だけ）で指す盤
abbrev Board := Fin 9 → Cell
def empty : Board := fun _ => .empty
def play (b : Board) (i : Fin 9) : Board := fun k => if k = i then .x else b k
def countX (b : Board) : Nat := (List.finRange 9).countP (fun k => b k == .x)

-- 1. 実行時に作った数 9 は、範囲の証明が無いと Fin 9 にできない
def fromNat (n : Nat) (h : n < 9) : Fin 9 := ⟨n, h⟩
-- #eval play empty (fromNat 9 (by decide))   -- ← 9 < 9 は証明できない（Bad1.lean）

-- 2. ところが数字をそのまま書くと、9 は黙って 0 になる
#eval (9 : Fin 9)
#eval countX (play empty 9)
#eval (play empty 9) 0
