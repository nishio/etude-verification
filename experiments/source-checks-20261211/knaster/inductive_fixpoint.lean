axiom State : Type
axiom a : State
axiom Step : State → State → Prop
def ReachF (t : State) : Prop := t = a ∨ ∃ s, ReachF s ∧ Step s t
inductive_fixpoint
#check @ReachF.induct
#print axioms ReachF.induct
inductive Reachable : State → Prop
  | init : Reachable a
  | step (s t : State) : Reachable s → Step s t → Reachable t
#print axioms Reachable.rec
inductive NN : Prop | mk : ((NN → False) → False) → NN
def NN2 (n : Nat) : Prop := (NN2 n → False) → False
inductive_fixpoint
#check @NN2.induct
