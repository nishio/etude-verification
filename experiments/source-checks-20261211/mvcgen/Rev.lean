import Std.WP
open Std.WP
set_option experimental.vcgen true
set_option experimental.intrinsic true

def myReverse (xs : List α) : List α := Id.run do
  let mut ys := []
  for x in xs do
    ys := x :: ys
  return ys

theorem myReverse_spec (xs : List α) : myReverse xs = xs.reverse := by
  generalize h : myReverse xs = r
  apply Id.of_run_eq_wp h
  vcgen invariants
  · fun pref _ ys => ys = pref.reverse
  with finish

-- intrinsic
def myReverse2 (xs : List α) : Id (List α)
    ensures r => r = xs.reverse := do
  let mut ys := []
  for x in xs
    invariant pref suff => ys = pref.reverse do
    ys := x :: ys
  return ys
#print axioms myReverse2.spec
