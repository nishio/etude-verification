/-
Mystery.lean と同じ推理パズルを、居場所を BitVec 2 で表して bv_decide（SAT ソルバ）に解かせる
-/
import Std.Tactic.BVDecide
set_option linter.unusedVariables false

-- 手がかりが全部あれば、犯人は JS（3）に決まる。SAT ソルバが解き、native の補助公理に依存する
theorem killer_is_js_bv (k ru py pe js : BitVec 2)
    (hru : ru < 3) (hpy : py < 3) (hpe : pe < 3) (hjs : js < 3)
    (hill : (ru = 2 ↔ k = 0) ∧ (py = 2 ↔ k = 1) ∧ (pe = 2 ↔ k = 2) ∧ (js = 2 ↔ k = 3))
    (c0 : k ≠ 0 → py = 1) (c1 : k ≠ 1 → pe = py) (c2 : k ≠ 2 → js ≠ 1) (c3 : k ≠ 3 → ru = 0) :
    k = 3 := by bv_decide
#print axioms killer_is_js_bv

-- JS の言葉（c3）を外すと、反例（Ruby が犯人）が出る。下はエラーになるのでコメントにしてある
-- theorem killer_is_js_missing ... (c0) (c1) (c2) : k = 3 := by bv_decide
--   → counterexample: ru = 2, py = 0, pe = 0, js = 0, k = 0

-- 罠: 最初は「k < 4」と書いていた。2 ビットでは 4 は 0 に折り返すので「k < 0」で、決して成り立たない。
-- 仮定が矛盾しているので、手がかりを外しても「犯人は JS」が証明できてしまう
theorem vacuous_missing (k ru py pe js : BitVec 2)
    (hk : k < 4) (hru : ru < 3) (hpy : py < 3) (hpe : pe < 3) (hjs : js < 3)
    (hill : (ru = 2 ↔ k = 0) ∧ (py = 2 ↔ k = 1) ∧ (pe = 2 ↔ k = 2) ∧ (js = 2 ↔ k = 3))
    (c0 : k ≠ 0 → py = 1) (c1 : k ≠ 1 → pe = py) (c2 : k ≠ 2 → js ≠ 1) :
    k = 3 := by bv_decide
#print axioms vacuous_missing   -- SAT を呼ばずに済んでいる（native の補助公理が無い）

example (k : BitVec 2) : ¬ (k < 4) := by bv_decide
