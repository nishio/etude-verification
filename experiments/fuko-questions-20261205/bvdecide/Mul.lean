import Std.Tactic.BVDecide
-- SAT ソルバ（CaDiCaL）が解き、出した LRAT の証明を Lean のカーネルで検査する。
-- profiler で「SAT ソルバを走らせる」と「証明を検査する」の時間を分けて見る
set_option trace.profiler true
set_option trace.profiler.threshold 20

theorem mulComm7 (x y : BitVec 7) : x * y = y * x := by bv_decide
theorem mulComm8 (x y : BitVec 8) : x * y = y * x := by bv_decide
-- 32 ビットの足し算と xor・and の関係（よく知られた恒等式）
theorem addXorAnd (x y : BitVec 32) : x + y = (x ^^^ y) + 2 * (x &&& y) := by bv_decide
