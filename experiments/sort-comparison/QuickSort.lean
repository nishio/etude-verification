import Std

namespace SortComparison

/-- Return the sorted list together with both parts of its specification. -/
def quickSort (xs : List Nat) :
    {ys : List Nat // ys.Pairwise (· ≤ ·) ∧ ys.Perm xs} :=
  match xs with
  | [] => ⟨[], .nil, .nil⟩
  | pivot :: rest => by
    let smaller (x : Nat) := decide (x < pivot)
    let left := quickSort (rest.filter smaller)
    let right := quickSort (rest.filter (fun x => !smaller x))
    have below (x : Nat) (hx : x ∈ left.val) : x < pivot := by
      exact of_decide_eq_true (List.mem_filter.mp (left.property.2.mem_iff.mp hx)).2
    have above (x : Nat) (hx : x ∈ right.val) : pivot ≤ x := by
      have h := (List.mem_filter.mp (right.property.2.mem_iff.mp hx)).2
      simpa [smaller] using h
    refine ⟨left.val ++ pivot :: right.val, ?_, ?_⟩
    · apply List.pairwise_append.mpr
      refine ⟨left.property.1, List.pairwise_cons.mpr ⟨above, right.property.1⟩, ?_⟩
      intro a ha b hb
      have h := Nat.le_of_lt (below a ha)
      rcases List.mem_cons.mp hb with rfl | hb
      · exact h
      · exact Nat.le_trans h (above b hb)
    · exact (left.property.2.append (right.property.2.cons pivot)).trans
        (List.perm_middle.trans ((List.filter_append_perm smaller rest).cons pivot))
termination_by xs.length
decreasing_by all_goals exact Nat.lt_succ_of_le (List.length_filter_le ..)

#guard (quickSort [3, 1, 3]).val == [1, 3, 3]
example : ¬ ([1, 1, 3] : List Nat).Perm [3, 1, 3] := by decide

end SortComparison
