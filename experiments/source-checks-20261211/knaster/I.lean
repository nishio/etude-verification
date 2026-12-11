inductive State | a | b | c | d | e | f deriving DecidableEq
open State
inductive Step : State → State → Prop
  | ab : Step a b | ac : Step a c | bd : Step b d | cd : Step c d | ef : Step e f | ff : Step f f
inductive Reachable : State → Prop where
  | init : Reachable a
  | step : ∀ (s t : State), Reachable s → Step s t → Reachable t
#print axioms Reachable.rec
#print Reachable.rec
open Lean in #eval show MetaM Unit from do
  let some (.recInfo r) := (← getEnv).find? ``Reachable.rec | throwError "no"
  IO.println s!"recursor, numMotives={r.numMotives} k={r.k} rules={r.rules.length}"
