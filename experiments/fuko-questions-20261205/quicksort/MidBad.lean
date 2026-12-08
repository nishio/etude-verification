import Std.Tactic.BVDecide
-- (lo + hi) / 2（符号付きの割り算）は、溢れて lo より小さく（負に）なることがある
theorem mid_bad (lo hi : BitVec 32) (h1 : (0#32).sle lo) (h2 : lo.sle hi) :
    lo.sle ((lo + hi).sdiv 2#32) := by
  bv_decide
