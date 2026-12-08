/-!
三目並べを手番の交代の状態機械として書き、6 つの性質を「着ける全ての状態で成り立つ」定理として示す（Lean 4.36.0、Mathlib なし）。
../quint-tictactoe/tictactoe.qnt と同じモデル・同じ性質。形は ../dafny-tictactoe/TicTacToe.dfy と同じ帰納法:
性質 P ごとに、P を含む J を選び、J が初期状態で成り立ち、J が成り立つ状態から 1 手打っても J が成り立ち、J なら P。
1 手の義務は、全部の盤（長さ 9 の列 3^9 通り）× 手番 × 状態 × 手（0..9）を列挙して計算で確かめる（native_decide）。
列挙が全部の状態を覆うことと、計算の結果から定理を出すところは証明で示す。
run.py はモデルの勝ち筋 LINES を 1 本ずつ消すなどの変異を入れ、どの定理が通らなくなるかを見る。
-/

namespace TTT

inductive Player | X | O
  deriving DecidableEq, Repr

inductive Cell | empty | mark (p : Player)
  deriving DecidableEq, Repr

inductive Status | playing | won (p : Player) | draw
  deriving DecidableEq, Repr

structure State where
  board : List Cell
  turn : Player
  status : Status
  deriving DecidableEq, Repr

/-- モデルが勝ちの判定に使う勝ち筋 -/
def LINES : List (Nat × Nat × Nat) := [
  (0, 1, 2), (3, 4, 5), (6, 7, 8),
  (0, 3, 6), (1, 4, 7), (2, 5, 8),
  (0, 4, 8), (2, 4, 6)
]

def other : Player → Player
  | .X => .O
  | .O => .X

def cellAt (b : List Cell) (k : Nat) : Cell := b.getD k .empty

def fullOf (b : List Cell) (l : Nat × Nat × Nat) (p : Player) : Bool :=
  cellAt b l.1 == .mark p && cellAt b l.2.1 == .mark p && cellAt b l.2.2 == .mark p

def wins (b : List Cell) (p : Player) : Bool := LINES.any (fullOf b · p)

def full (b : List Cell) : Bool := b.all (· != .empty)

def count (b : List Cell) (c : Cell) : Nat := b.countP (· == c)

def init : State := ⟨List.replicate 9 .empty, .X, .playing⟩

def canPlay (s : State) (i : Nat) : Bool :=
  decide (i < 9) && s.status == .playing && cellAt s.board i == .empty

def play (s : State) (i : Nat) : State :=
  let b2 := s.board.set i (.mark s.turn)
  ⟨b2, other s.turn,
    if wins b2 s.turn then .won s.turn
    else if full b2 then .draw
    else .playing⟩

/-- 着ける状態。終わった後の足踏み（Quint の finished）は状態を変えないので入れていない -/
inductive Reachable : State → Prop
  | init : Reachable init
  | step {s : State} {i : Nat} : Reachable s → canPlay s i = true → Reachable (play s i)

/-! ## 性質（tictactoe.qnt と同じ 6 つ） -/

def countsOk (s : State) : Bool :=
  let nx := count s.board (.mark .X)
  let no := count s.board (.mark .O)
  nx == no || nx == no + 1

def wonImpliesWins (s : State) : Bool :=
  match s.status with
  | .won p => wins s.board p
  | _ => true

def playingImpliesNoWin (s : State) : Bool :=
  s.status != .playing || !(wins s.board .X || wins s.board .O)

def drawImpliesFull (s : State) : Bool :=
  s.status != .draw || (full s.board && !(wins s.board .X || wins s.board .O))

def fullImpliesOver (s : State) : Bool := !full s.board || s.status != .playing

/-- LINES を使わず、行・列・斜めを式で作った勝ち筋 -/
def SPEC_LINES : List (Nat × Nat × Nat) :=
  (List.range 3).map (fun r => (3 * r, 3 * r + 1, 3 * r + 2)) ++
  (List.range 3).map (fun c => (c, c + 3, c + 6)) ++
  [(0, 4, 8), (2, 4, 6)]

def specWins (b : List Cell) (p : Player) : Bool := SPEC_LINES.any (fullOf b · p)

def noMissedWin (s : State) : Bool :=
  s.status != .playing || !(specWins s.board .X || specWins s.board .O)

/-! ## 帰納法で回すための強め（Dafny と同じ） -/

/-- 手数の性質を、手番と数の関係まで強めたもの -/
def countsRel (s : State) : Bool :=
  let nx := count s.board (.mark .X)
  let no := count s.board (.mark .O)
  (s.turn == .X && nx == no) || (s.turn == .O && nx == no + 1)

/-- 引き分けの性質に、対局中の性質を添えたもの -/
def drawJ (s : State) : Bool := drawImpliesFull s && playingImpliesNoWin s

/-! ## 全部の状態の列挙と、計算の結果から定理を出す道具 -/

def allLists : Nat → List (List Cell)
  | 0 => [[]]
  | n + 1 => (allLists n).flatMap fun l => [Cell.empty :: l, .mark .X :: l, .mark .O :: l]

theorem mem_allLists : ∀ l : List Cell, l ∈ allLists l.length
  | [] => by simp [allLists]
  | c :: l => by
    simp only [allLists, List.length_cons, List.mem_flatMap]
    refine ⟨l, mem_allLists l, ?_⟩
    cases c with
    | empty => simp
    | mark p => cases p <;> simp

def allStatuses : List Status := [.playing, .won .X, .won .O, .draw]

def allStates : List State :=
  (allLists 9).flatMap fun b => [Player.X, .O].flatMap fun t => allStatuses.map fun st => ⟨b, t, st⟩

theorem mem_allStates (s : State) (h : s.board.length = 9) : s ∈ allStates := by
  obtain ⟨b, t, st⟩ := s
  simp only at h
  simp only [allStates, List.mem_flatMap, List.mem_map]
  refine ⟨b, h ▸ mem_allLists b, t, by cases t <;> simp, st, ?_, rfl⟩
  cases st with
  | playing => simp [allStatuses]
  | draw => simp [allStatuses]
  | won p => cases p <;> simp [allStatuses]

theorem canPlay_lt {s : State} {i : Nat} (h : canPlay s i = true) : i < 10 := by
  unfold canPlay at h
  simp at h
  omega

theorem length_play (s : State) (i : Nat) : (play s i).board.length = s.board.length := by
  simp [play]

theorem Reachable.length {s : State} (h : Reachable s) : s.board.length = 9 := by
  induction h with
  | init => rfl
  | step _ _ ih => rw [length_play]; exact ih

/-- 1 手の義務を全部の状態と手について計算する -/
def stepCheck (J : State → Bool) : Bool :=
  allStates.all fun s => !J s || (List.range 10).all fun i => !canPlay s i || J (play s i)

/-- J なら P、を全部の状態について計算する -/
def implCheck (J P : State → Bool) : Bool := allStates.all fun s => !J s || P s

theorem step_of_check {J : State → Bool} (hc : stepCheck J = true) {s : State} {i : Nat}
    (hl : s.board.length = 9) (hJ : J s = true) (hp : canPlay s i = true) : J (play s i) = true := by
  have h := List.all_eq_true.mp hc s (mem_allStates s hl)
  simp only [hJ, Bool.not_true, Bool.false_or, List.all_eq_true, List.mem_range] at h
  have := h i (canPlay_lt hp)
  simpa [hp] using this

/-- 3 つの計算から、着ける全ての状態で P が成り立つことを出す -/
theorem prop_of_checks (J P : State → Bool) (h0 : J init = true) (hs : stepCheck J = true)
    (hi : implCheck J P = true) : ∀ s, Reachable s → P s = true := by
  intro s hr
  have hJ : J s = true := by
    induction hr with
    | init => exact h0
    | step hr' hp ih => exact step_of_check hs hr'.length ih hp
  have h := List.all_eq_true.mp hi s (mem_allStates s hr.length)
  simpa [hJ] using h

/-! ## 6 つの定理 -/

theorem countsOk_reachable : ∀ s, Reachable s → countsOk s = true :=
  prop_of_checks countsRel countsOk (by native_decide) (by native_decide) (by native_decide)

theorem wonImpliesWins_reachable : ∀ s, Reachable s → wonImpliesWins s = true :=
  prop_of_checks wonImpliesWins wonImpliesWins (by native_decide) (by native_decide) (by native_decide)

theorem playingImpliesNoWin_reachable : ∀ s, Reachable s → playingImpliesNoWin s = true :=
  prop_of_checks playingImpliesNoWin playingImpliesNoWin (by native_decide) (by native_decide) (by native_decide)

theorem drawImpliesFull_reachable : ∀ s, Reachable s → drawImpliesFull s = true :=
  prop_of_checks drawJ drawImpliesFull (by native_decide) (by native_decide) (by native_decide)

theorem fullImpliesOver_reachable : ∀ s, Reachable s → fullImpliesOver s = true :=
  prop_of_checks fullImpliesOver fullImpliesOver (by native_decide) (by native_decide) (by native_decide)

theorem noMissedWin_reachable : ∀ s, Reachable s → noMissedWin s = true :=
  prop_of_checks noMissedWin noMissedWin (by native_decide) (by native_decide) (by native_decide)

end TTT

#print axioms TTT.noMissedWin_reachable
