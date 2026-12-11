example (P Q : Prop) (hp : P) (hq : Q) : P ∧ Q := ⟨hp, hq⟩
example (P Q : Prop) (hp : P) (hq : Q) : P ∧ Q := And.intro hp hq
example (P Q : Prop) (hp : P) (hq : Q) : P ∧ Q := <hp, hq>
