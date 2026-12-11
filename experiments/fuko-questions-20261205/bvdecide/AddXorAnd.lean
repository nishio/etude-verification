import Std.Tactic.BVDecide
-- 定理を 1 つだけ置いたファイル。profiler の時間は 1 ファイル 1 定理で見る
-- （Mul.lean のように並べると、前の定理の処理を待つ時間が後の定理の検査に入って見える）
set_option trace.profiler true
set_option trace.profiler.threshold 0

theorem addXorAnd (x y : BitVec 32) : x + y = (x ^^^ y) + 2 * (x &&& y) := by bv_decide
