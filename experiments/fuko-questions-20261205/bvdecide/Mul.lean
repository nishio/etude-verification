import Std.Tactic.BVDecide
-- SAT ソルバ（CaDiCaL）が解き、出した LRAT の証明を Lean のカーネルで検査する。
-- profiler で「SAT ソルバを走らせる」と「証明を検査する」の時間を分けて見る
-- 注意（2026-12-11）: このファイルのように定理を並べると、前の定理の処理を待つ時間が後の定理の
-- [Kernel] の時間に入って見える（addXorAnd の検査が約 2 秒に見えたのはこのため）。時間は
-- Mul7.lean・Mul8.lean・AddXorAnd.lean のように 1 ファイル 1 定理で見る
set_option trace.profiler true
set_option trace.profiler.threshold 20

theorem mulComm7 (x y : BitVec 7) : x * y = y * x := by bv_decide
theorem mulComm8 (x y : BitVec 8) : x * y = y * x := by bv_decide
-- 32 ビットの足し算と xor・and の関係（よく知られた恒等式）
theorem addXorAnd (x y : BitVec 32) : x + y = (x ^^^ y) + 2 * (x &&& y) := by bv_decide
