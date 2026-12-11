def NN (n : Nat) : Prop := (NN n → False) → False
  inductive_fixpoint
#check @NN.induct
