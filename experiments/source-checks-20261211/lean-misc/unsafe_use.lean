unsafe def g (n : Nat) : Nat := g n
def useG (n : Nat) : Nat := g n
theorem loop : False := loop
