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

-- 検証条件を 1 つずつ、補題なしの grind に渡す
theorem each_without_lemmas (root n : Nat) :
    binaryExpo root n = root ^ n := by
  generalize h : binaryExpo root n = r
  apply Id.of_run_eq_wp h
  vcgen invariants
  · fun
    | false, (x, y, e) => y * x ^ e = root ^ n
    | true, (_, y, _) => y = root ^ n
  · Variant.ofMeasure fun (_, _, e) => e
  case vc1 => grind
  case vc2 => grind
  case vc3 => grind
  case vc4 => grind
  case vc5 => grind

-- 補題を 1 つずつ渡すと、どの検証条件も通る
theorem each_with_one_lemma (root n : Nat) :
    binaryExpo root n = root ^ n := by
  generalize h : binaryExpo root n = r
  apply Id.of_run_eq_wp h
  vcgen invariants
  · fun
    | false, (x, y, e) => y * x ^ e = root ^ n
    | true, (_, y, _) => y = root ^ n
  · Variant.ofMeasure fun (_, _, e) => e
  case vc1 => grind
  case vc2 => grind
  case vc3 => grind [pow_odd_step]
  case vc4 => grind [pow_even_step]
  case vc5 => grind [pow_exit]

-- スライドの形（with finish）。補題を 3 つとも渡す
theorem binaryExpo_spec (root n : Nat) :
    binaryExpo root n = root ^ n := by
  generalize h : binaryExpo root n = r
  apply Id.of_run_eq_wp h
  vcgen invariants
  · fun
    | false, (x, y, e) => y * x ^ e = root ^ n
    | true, (_, y, _) => y = root ^ n
  · Variant.ofMeasure fun (_, _, e) => e
  with finish [pow_odd_step, pow_even_step, pow_exit]

#print axioms each_with_one_lemma
#print axioms binaryExpo_spec
