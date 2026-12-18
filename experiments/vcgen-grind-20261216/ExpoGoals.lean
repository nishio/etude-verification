import Std.WP
open Std.WP
set_option experimental.vcgen true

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

-- do 記法をほどいた形
#print binaryExpo

-- vcgen の前と後のゴールを見る（with を付けない）
theorem binaryExpo_goals (root n : Nat) :
    binaryExpo root n = root ^ n := by
  generalize h : binaryExpo root n = r
  apply Id.of_run_eq_wp h
  trace_state
  vcgen invariants
  · fun
    | false, (x, y, e) => y * x ^ e = root ^ n
    | true, (_, y, _) => y = root ^ n
  · Variant.ofMeasure fun (_, _, e) => e
  trace_state
  all_goals sorry
