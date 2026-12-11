import Std.WP
open Std.WP

def binaryExpo (root n : Nat) : Nat := Id.run do
  let mut x := root
  let mut y := 1
  let mut e := n
  while 0 < e do
    if e % 2 = 1 then
      y := x * y; e := e - 1
    else
      x := x * x; e := e / 2
  return y

-- slide 29 skeleton (with sorry)
theorem binaryExpo_spec0 (root n : Nat) :
    binaryExpo root n = root ^ n := by
  generalize h : binaryExpo root n = r
  apply Id.of_run_eq_wp h
  vcgen invariants
  · sorry
  · sorry
  with sorry

-- slide 35: final
theorem binaryExpo_spec (root n : Nat) :
    binaryExpo root n = root ^ n := by
  generalize h : binaryExpo root n = r
  apply Id.of_run_eq_wp h
  vcgen invariants
  · fun
    | false, (x, y, e) => y * x ^ e = root ^ n
    | true, (_, y, _) => y = root ^ n
  · Variant.ofMeasure fun (_, _, e) => e
  with finish
