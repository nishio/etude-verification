-- 1: State as inductive, `a` NOT opened -> auto-bound?
inductive State | a | b | c | d | e | f
namespace V1
variable (Step : State → State → Prop)
inductive Reachable : State → Prop where
  | init : Reachable a
  | step : ∀ (s t : State), Reachable s → Step s t → Reachable t
#check @Reachable.init
#check @Reachable.rec
end V1
