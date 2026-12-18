import Std.WP
open Std.WP
set_option experimental.vcgen true

def myReverse (xs : List α) : List α := Id.run do
  let mut ys := []
  for x in xs do
    ys := x :: ys
  return ys

-- 1. do 記法の中身
#print myReverse

theorem myReverse_spec (xs : List α) : myReverse xs = xs.reverse := by
  generalize h : myReverse xs = r
  trace_state
  apply Id.of_run_eq_wp h
  trace_state
  vcgen invariants
  · fun pref _ ys => ys = pref.reverse
  trace_state
  all_goals sorry
