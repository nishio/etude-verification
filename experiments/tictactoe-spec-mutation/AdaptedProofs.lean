namespace TicTacToe
theorem initial_board_length : initialState.board.length = 9 := rfl
theorem other_involutive (p : Player) : p.other.other = p := by cases p <;> rfl
theorem other_ne_self (p : Player) : p.other ≠ p := by cases p <;> decide
theorem applyMove_rejects_finished_game (s : GameState) (pos : Nat)
    (hdone : s.status ≠ .ongoing) : applyMove s pos = .error "game_over" := by
  rcases s with ⟨b, t, st⟩
  cases st
  · exact absurd rfl hdone
  · rfl
  · rfl
theorem applyMove_rejects_out_of_bounds (s : GameState) (pos : Nat)
    (hongoing : s.status = .ongoing) (hge : pos ≥ 9) : applyMove s pos = .error "out_of_bounds" := by
  rcases s with ⟨b, t, st⟩
  cases hongoing
  unfold applyMove
  have e : ((GameStatus.ongoing != GameStatus.ongoing) = true) = False := by decide
  simp only [e, if_false, hge, if_true]
theorem applyMove_preserves_board_length (s s' : GameState) (pos : Nat)
    (h : applyMove s pos = .ok s') : s'.board.length = s.board.length := by
  unfold applyMove at h
  dsimp only at h
  repeat' split at h
  all_goals first | (cases h; done) | (cases h; simp)
#guard match playMoves [0, 3, 1, 4, 2] with | .ok s => s.status == .won .X | .error _ => false
#guard match playMoves [0, 1, 2, 4, 3, 5, 7, 6, 8] with | .ok s => s.status == .draw | .error _ => false
#guard match playMoves [0, 0] with | .error e => e == "cell_occupied" | _ => false
#guard match playMoves [0, 3, 1, 4, 2, 5] with | .error e => e == "game_over" | _ => false
end TicTacToe
