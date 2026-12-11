def d1 : True := True.intro
def d2 : ∀ (n : Nat), n = n := fun n => rfl
def IsZero (n : Nat) : Prop := n = 0
abbrev d3 : True := True.intro
example : True := True.intro
theorem t1 : True := True.intro
theorem t2 : Nat := 3
set_option linter.defProp false in
def d4 : True := True.intro
instance : Inhabited Nat := ⟨0⟩
def d5 (n : Nat) : n = n := rfl
