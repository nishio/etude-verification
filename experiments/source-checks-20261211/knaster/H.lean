-- ℕ ∪ {ω} : none = ω. lim needs infinitely many premises; not reached at any finite stage of F^n(∅)
inductive R : Option Nat → Prop where
  | zero : R (some 0)
  | succ : ∀ (n : Nat), R (some n) → R (some (n+1))
  | lim  : (∀ (n : Nat), R (some n)) → R none
theorem allR : ∀ x, R x := by
  have h : ∀ n, R (some n) := by
    intro n; induction n with
    | zero => exact R.zero
    | succ n ih => exact R.succ n ih
  intro x; cases x with
  | none => exact R.lim h
  | some n => exact h n
#check @R.rec
#print axioms allR
