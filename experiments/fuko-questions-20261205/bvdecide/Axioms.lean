import Std.Tactic.BVDecide
theorem addXorAnd (x y : BitVec 32) : x + y = (x ^^^ y) + 2 * (x &&& y) := by bv_decide
#print axioms addXorAnd
