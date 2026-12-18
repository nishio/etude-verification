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

-- 動きを追う: 周ごとの (x, y, e, y * x ^ e)
def trace (root n : Nat) : List (Nat × Nat × Nat × Nat) := Id.run do
  let mut x := root
  let mut y := 1
  let mut e := n
  let mut log := [(x, y, e, y * x ^ e)]
  while 0 < e do
    if e % 2 = 1 then
      y := x * y; e := e - 1
    else
      x := x * x; e := e / 2
    log := log ++ [(x, y, e, y * x ^ e)]
  return log

#eval trace 3 5
#eval binaryExpo 3 5

-- 停止の尺度を渡さないとどうなるか（不変条件だけ渡す）
theorem no_measure (root n : Nat) :
    binaryExpo root n = root ^ n := by
  generalize h : binaryExpo root n = r
  apply Id.of_run_eq_wp h
  vcgen invariants
  · fun
    | false, (x, y, e) => y * x ^ e = root ^ n
    | true, (_, y, _) => y = root ^ n
  trace_state
  all_goals sorry
