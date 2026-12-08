From Stdlib Require Import List PeanoNat Permutation Sorted.
Import ListNotations.

Fixpoint sortDepth (depth : nat) (xs : list nat) : list nat :=
  match depth, xs with
  | S d, pivot :: rest =>
      let small := fun x => x <? pivot in
      sortDepth d (filter small rest) ++
        pivot :: sortDepth d (filter (fun x => negb (small x)) rest)
  | _, _ => []
  end.

Definition quickSort (xs : list nat) := sortDepth (length xs) xs.

Lemma split_perm (test : nat -> bool) (xs : list nat) :
  Permutation xs (filter test xs ++ filter (fun x => negb (test x)) xs).
Proof.
  induction xs as [|x xs IH]; simpl.
  - constructor.
  - destruct (test x); simpl.
    + now apply perm_skip.
    + now apply Permutation_cons_app.
Qed.

Lemma sorted_join (left right : list nat) (pivot : nat) :
  StronglySorted le left -> StronglySorted le right ->
  (forall x, In x left -> x <= pivot) ->
  (forall y, In y right -> pivot <= y) ->
  StronglySorted le (left ++ pivot :: right).
Proof.
  intros sortedL sortedR below above.
  induction sortedL as [|x tail sortedTail IH afterX]; simpl.
  - constructor; [exact sortedR | now apply Forall_forall].
  - constructor.
    + apply IH. intros y hy. apply below. now right.
    + apply Forall_app. split; [exact afterX |].
      assert (xp : x <= pivot) by (apply below; now left).
      constructor; [exact xp |].
      apply Forall_forall. intros y hy. exact (Nat.le_trans _ _ _ xp (above y hy)).
Qed.

Lemma depth_correct (depth : nat) : forall xs, length xs <= depth ->
  Permutation xs (sortDepth depth xs) /\ StronglySorted le (sortDepth depth xs).
Proof.
  induction depth as [|d IH]; intros xs bound; destruct xs as [|p rest].
  - split; constructor.
  - inversion bound.
  - split; constructor.
  - simpl in bound. apply Nat.succ_le_mono in bound.
    set (small := fun x => x <? p).
    set (large := fun x => negb (small x)).
    assert (fits : forall f : nat -> bool, length (filter f rest) <= d).
    { intro f. exact (Nat.le_trans _ _ _ (filter_length_le f rest) bound). }
    destruct (IH _ (fits small)) as [permL sortedL].
    destruct (IH _ (fits large)) as [permR sortedR].
    simpl. fold small large. split.
    + apply Permutation_cons_app.
      eapply Permutation_trans; [apply (split_perm small rest) |].
      now apply Permutation_app.
    + apply sorted_join; try assumption.
      * intros x hx. apply (Permutation_in _ (Permutation_sym permL)) in hx.
        apply filter_In in hx. destruct hx as [_ h]. apply Nat.lt_le_incl.
        now apply Nat.ltb_lt.
      * intros y hy. apply (Permutation_in _ (Permutation_sym permR)) in hy.
        apply filter_In in hy. destruct hy as [_ h]. unfold large, small in h.
        apply Bool.negb_true_iff in h. now apply Nat.ltb_ge.
Qed.

Theorem quickSort_correct (xs : list nat) :
  Permutation xs (quickSort xs) /\ StronglySorted le (quickSort xs).
Proof. exact (depth_correct (length xs) xs (Nat.le_refl _)). Qed.

Corollary quickSort_count (xs : list nat) (k : nat) :
  count_occ Nat.eq_dec (quickSort xs) k = count_occ Nat.eq_dec xs k.
Proof.
  symmetry. apply (proj1 (Permutation_count_occ Nat.eq_dec _ _)).
  exact (proj1 (quickSort_correct xs)).
Qed.

Example duplicate_pivot : quickSort [3; 1; 3] = [1; 3; 3].
Proof. reflexivity. Qed.
