def myAdd : Nat → Nat → Nat
  | a, 0 => a
  | a, n + 1 => myAdd a n + 1

example : myAdd 0 100 = 100 := by decide
example : myAdd 0 100 = 100 := rfl
