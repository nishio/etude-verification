-- positive but NOT strictly positive
inductive NN : Prop where
  | mk : ((NN → False) → False) → NN
