structure S where
  n : Nat
  deriving BEq, Repr
def f (x : Nat) : Except String S := if x = 0 then .error "zero" else .ok ⟨x⟩
#guard f 0 == .error "zero"
#guard match f 0 with | .error e => e == "zero" | _ => false
