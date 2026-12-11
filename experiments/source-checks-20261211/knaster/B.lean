inductive State | a | b | c | d | e | f deriving DecidableEq
open State
-- edges a→b, a→c, b→d, c→d ; e→f (unreachable)
inductive Step : State → State → Prop
  | ab : Step a b | ac : Step a c | bd : Step b d | cd : Step c d | ef : Step e f
inductive Reachable : State → Prop where
  | init : Reachable a
  | step : ∀ (s t : State), Reachable s → Step s t → Reachable t
set_option pp.proofs true in
#check @Reachable.rec
#check @Reachable.init
#print Reachable
-- non-dependent induction principle as on the slide
theorem rec' (P : State → Prop) : P a → (∀ (s t : State), Reachable s → Step s t → P s → P t) → ∀ {a_1 : State}, Reachable a_1 → P a_1 :=
  fun h0 h1 _ hr => Reachable.rec (motive := fun x _ => P x) h0 (fun s t hs hst ih => h1 s t hs hst ih) hr
-- use: e is not reachable
theorem e_unreach : ¬ Reachable e := by
  intro h
  have : ∀ x, Reachable x → x ≠ e ∧ x ≠ f := by
    intro x hx
    induction hx with
    | init => exact ⟨by decide, by decide⟩
    | step s t _ hst ih => cases hst <;> simp_all
  exact (this e h).1 rfl
#print axioms e_unreach
