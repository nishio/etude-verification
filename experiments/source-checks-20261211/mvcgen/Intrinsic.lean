import Std.WP
open Std.WP
set_option experimental.vcgen true
set_option experimental.intrinsic true

theorem pow_odd_step (x e : Nat) (h : 0 < e) : x * x ^ (e - 1) = x ^ e := by
  cases e with
  | zero => omega
  | succ k => simp [Nat.pow_succ, Nat.mul_comm]

theorem pow_even_step (x e : Nat) (h : e % 2 = 0) : (x * x) ^ (e / 2) = x ^ e := by
  rw [← Nat.pow_two, ← Nat.pow_mul]
  congr 1
  omega

theorem pow_exit (x e : Nat) (h : ¬ 0 < e) : x ^ e = 1 := by
  have : e = 0 := by omega
  subst this; rfl

theorem odd_step2 (x y e : Nat) (h : 0 < e) : x * y * x ^ (e - 1) = y * x ^ e := by
  rw [← pow_odd_step x e h, Nat.mul_comm x y, Nat.mul_assoc]

attribute [grind =] odd_step2 pow_even_step pow_exit

def binaryExpo (root n : Nat) : Id Nat
    ensures r => r = root ^ n := do
  let mut x := root
  let mut y := 1
  let mut e := n
  while 0 < e
    invariant exit => if exit then y = root ^ n else y * x ^ e = root ^ n
    decreasing e do
    if e % 2 = 1 then
      y := x * y; e := e - 1
    else
      x := x * x; e := e / 2
  return y

#check @binaryExpo.spec
#print axioms binaryExpo.spec
