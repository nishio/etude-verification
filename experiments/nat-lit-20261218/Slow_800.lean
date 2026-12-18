def myAdd : Nat → Nat → Nat
  | a, 0 => a
  | a, n + 1 => myAdd a n + 1

example : myAdd 0 800 = 800 := by decide
example : myAdd 0 800 = 800 := rfl
