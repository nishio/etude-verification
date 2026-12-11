inductive State | a | b | c | d | e | f deriving DecidableEq
open State
inductive Step : State → State → Prop
  | ab : Step a b | ac : Step a c | bd : Step b d | cd : Step c d | ef : Step e f | ff : Step f f
inductive Reachable : State → Prop where
  | init : Reachable a
  | step : ∀ (s t : State), Reachable s → Step s t → Reachable t
#print axioms Reachable.rec
def ReachF (t : State) : Prop := t = a ∨ ∃ s, ReachF s ∧ Step s t
  inductive_fixpoint
#print ReachF
#check @ReachF.strong_induct
set_option pp.all false in
#check (inferInstance : Lean.Order.CompleteLattice (State → Prop))
-- equivalence of the two
theorem same (t : State) : Reachable t ↔ ReachF t := by
  constructor
  · intro h; induction h with
    | init => rw [ReachF]; exact Or.inl rfl
    | step s t _ hst ih => rw [ReachF]; exact Or.inr ⟨s, ih, hst⟩
  · intro h
    refine ReachF.induct (fun t => Reachable t) ?_ t h
    intro t ht
    rcases ht with rfl | ⟨s, hs, hst⟩
    · exact Reachable.init
    · exact Reachable.step s t hs hst
#print axioms same
-- negative occurrence: rejected by inductive, and by inductive_fixpoint?
def Bad (x : State) : Prop := ¬ Bad x
  inductive_fixpoint
