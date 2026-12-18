import Std.WP
open Std.WP
set_option experimental.vcgen true

def myReverse (xs : List α) : List α := Id.run do
  let mut ys := []
  for x in xs do
    ys := x :: ys
  return ys

theorem s0 (xs : List α) : myReverse xs = xs.reverse := by
  generalize h : myReverse xs = r
  apply Id.of_run_eq_wp h
  vcgen (stepLimit := some 0) invariants
  · fun pref _ ys => ys = pref.reverse
  trace_state
  all_goals sorry

theorem s1 (xs : List α) : myReverse xs = xs.reverse := by
  generalize h : myReverse xs = r
  apply Id.of_run_eq_wp h
  vcgen (stepLimit := some 1) invariants
  · fun pref _ ys => ys = pref.reverse
  trace_state
  all_goals sorry

theorem s2 (xs : List α) : myReverse xs = xs.reverse := by
  generalize h : myReverse xs = r
  apply Id.of_run_eq_wp h
  vcgen (stepLimit := some 2) invariants
  · fun pref _ ys => ys = pref.reverse
  trace_state
  all_goals sorry

theorem s3 (xs : List α) : myReverse xs = xs.reverse := by
  generalize h : myReverse xs = r
  apply Id.of_run_eq_wp h
  vcgen (stepLimit := some 3) invariants
  · fun pref _ ys => ys = pref.reverse
  trace_state
  all_goals sorry

theorem s4 (xs : List α) : myReverse xs = xs.reverse := by
  generalize h : myReverse xs = r
  apply Id.of_run_eq_wp h
  vcgen (stepLimit := some 4) invariants
  · fun pref _ ys => ys = pref.reverse
  trace_state
  all_goals sorry

theorem s5 (xs : List α) : myReverse xs = xs.reverse := by
  generalize h : myReverse xs = r
  apply Id.of_run_eq_wp h
  vcgen (stepLimit := some 5) invariants
  · fun pref _ ys => ys = pref.reverse
  trace_state
  all_goals sorry

theorem s6 (xs : List α) : myReverse xs = xs.reverse := by
  generalize h : myReverse xs = r
  apply Id.of_run_eq_wp h
  vcgen (stepLimit := some 6) invariants
  · fun pref _ ys => ys = pref.reverse
  trace_state
  all_goals sorry
