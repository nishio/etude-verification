import Std.Tactic.BVDecide
-- Java の int（32 ビット、符号付き）で、0 ≤ lo ≤ hi のときの真ん中の添字

-- lo + (hi - lo) / 2 は、lo 以上 hi 以下に収まる（溢れない）
theorem mid_ok (lo hi : BitVec 32) (h1 : (0#32).sle lo) (h2 : lo.sle hi) :
    lo.sle (lo + (hi - lo).sdiv 2#32) ∧ (lo + (hi - lo).sdiv 2#32).sle hi := by
  bv_decide

-- (lo + hi) >>> 1（Bloch のもう 1 つの直し方。符号なしで右に 1 ビットずらす）も収まる
theorem mid_ushr (lo hi : BitVec 32) (h1 : (0#32).sle lo) (h2 : lo.sle hi) :
    lo.sle ((lo + hi) >>> 1) ∧ ((lo + hi) >>> 1).sle hi := by
  bv_decide
