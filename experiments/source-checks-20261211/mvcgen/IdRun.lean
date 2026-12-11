import Std.WP
open Std.WP
set_option experimental.vcgen true
set_option experimental.intrinsic true
-- 戻り値を Nat にして Id.run do で書くと、契約は付けられない
def countUp (n : Nat) : Nat
    ensures r => r = n := Id.run do
  let mut i := 0
  for _ in [0:n] do
    i := i + 1
  return i
