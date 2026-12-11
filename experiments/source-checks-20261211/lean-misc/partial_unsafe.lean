partial def f (n : Nat) : Nat := f n
#print f
example : f 0 = 0 := by unfold f
partial def bad : (A : Type) → A := fun A => bad A
unsafe def g (n : Nat) : Nat := g n
def h (n : Nat) : Nat := if n = 0 then 0 else h (n / 2)
termination_by n
decreasing_by omega
