import Std.WP
open Std.WP
set_option experimental.vcgen true

def myReverse (xs : List α) : List α := Id.run do
  let mut ys := []
  for x in xs do
    ys := x :: ys
  return ys

theorem a1 (xs : List α) : myReverse xs = xs.reverse := by
  generalize h : myReverse xs = r
  apply Id.of_run_eq_wp h
  vcgen invariants
  · fun pref _ ys => ys = pref.reverse
  with grind

-- 不変条件を渡さないとどうなるか
theorem a2 (xs : List α) : myReverse xs = xs.reverse := by
  generalize h : myReverse xs = r
  apply Id.of_run_eq_wp h
  vcgen
  trace_state
  all_goals sorry

-- 間違った不変条件
theorem a3 (xs : List α) : myReverse xs = xs.reverse := by
  generalize h : myReverse xs = r
  apply Id.of_run_eq_wp h
  vcgen invariants
  · fun pref _ ys => ys = pref
  with finish

-- apply Id.of_run_eq_wp を飛ばして vcgen を呼ぶ
theorem a4 (xs : List α) : myReverse xs = xs.reverse := by
  vcgen invariants
  · fun pref _ ys => ys = pref.reverse
  with finish
