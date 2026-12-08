import Std.Tactic.BVDecide
set_option trace.Meta.Tactic.bv true
example (x y z : BitVec 8) : x + y ≠ z := by bv_decide
example (x y z : BitVec 8) : x * y ≠ z := by bv_decide
example (x y z : BitVec 16) : x + y ≠ z := by bv_decide
example (x y z : BitVec 16) : x * y ≠ z := by bv_decide
example (x y z : BitVec 32) : x + y ≠ z := by bv_decide
example (x y z : BitVec 32) : x * y ≠ z := by bv_decide
example (x y z : BitVec 64) : x + y ≠ z := by bv_decide
example (x y z : BitVec 64) : x * y ≠ z := by bv_decide
