/-
並行制御の連載の最初の段（2026-12-11）。Lean 4.36.0、Mathlib なし。

段 0: 「2 回 1 を足せば 2」は、並行に動かすと偽になる（counter_can_be_one）
段 1: Lamport「Teaching Concurrency」の例。示したい性質そのものは帰納的でなく
      （naive_not_inductive）、強めた不変条件 Inv で N 個のどれでも示す（some_y）
-/

/-! ## 段 0: 2 つのスレッドが「読んで 1 足して書く」 -/

namespace Counter

inductive PC | start | read | done
  deriving DecidableEq, Repr

/-- 2 つのスレッド。tmp は各スレッドが読んだ値 -/
structure S where
  x   : Nat
  pc  : Bool → PC
  tmp : Bool → Nat

def upd {α} (f : Bool → α) (i : Bool) (v : α) : Bool → α :=
  fun j => if j = i then v else f j

inductive Step : S → S → Prop
  | read  (s i) (h : s.pc i = .start) :
      Step s { s with pc := upd s.pc i .read, tmp := upd s.tmp i s.x }
  | write (s i) (h : s.pc i = .read) :
      Step s { s with pc := upd s.pc i .done, x := s.tmp i + 1 }

def init : S := ⟨0, fun _ => .start, fun _ => 0⟩

inductive Reach : S → Prop
  | init : Reach init
  | step {s t} : Reach s → Step s t → Reach t

/-- 両方が読んでから両方が書くと、2 回足したのに 1 -/
theorem counter_can_be_one :
    ∃ s, Reach s ∧ s.pc true = .done ∧ s.pc false = .done ∧ s.x = 1 := by
  refine ⟨_, .step (.step (.step (.step .init
    (.read _ true rfl)) (.read _ false rfl)) (.write _ true rfl)) (.write _ false rfl),
    rfl, rfl, rfl⟩

end Counter

/-! ## 段 1: Lamport の例 -/

namespace Lamport

inductive PC | a | b | done
  deriving DecidableEq, Repr

/-- プロセスは Fin (n+1)。少なくとも 1 つある -/
structure S (n : Nat) where
  pc : Fin (n+1) → PC
  x  : Fin (n+1) → Bool
  y  : Fin (n+1) → Bool

/-- 1 つ前のプロセス（0 の前は n） -/
def prev {n} (i : Fin (n+1)) : Fin (n+1) :=
  ⟨(i.val + n) % (n+1), Nat.mod_lt _ (Nat.succ_pos _)⟩

def upd {α n} (f : Fin (n+1) → α) (i : Fin (n+1)) (v : α) : Fin (n+1) → α :=
  fun j => if j = i then v else f j

/-- a: x[i] := 1、b: y[i] := x[i-1]。1 つの文が 1 歩 -/
inductive Step {n} : S n → S n → Prop
  | a (s i) (h : s.pc i = .a) :
      Step s { s with pc := upd s.pc i .b, x := upd s.x i true }
  | b (s i) (h : s.pc i = .b) :
      Step s { s with pc := upd s.pc i .done, y := upd s.y i (s.x (prev i)) }

def init (n) : S n := ⟨fun _ => .a, fun _ => false, fun _ => false⟩

inductive Reach {n} : S n → Prop
  | init : Reach (init n)
  | step {s t} : Reach s → Step s t → Reach t

/-- 示したい性質: 全員が終わったら、どれかの y が 1 -/
def Goal {n} (s : S n) : Prop :=
  (∀ i, s.pc i = .done) → ∃ i, s.y i = true

/-- Goal は帰納的でない: Goal を満たす状態から 1 歩で Goal を破る。
    その状態（b にいるのに x が 0）は到達できない -/
theorem naive_not_inductive :
    ∃ (s t : S 0), Goal s ∧ Step s t ∧ ¬ Goal t := by
  refine ⟨⟨fun _ => .b, fun _ => false, fun _ => false⟩, _, ?_, .b _ 0 rfl, ?_⟩
  · intro h; exact absurd (h 0) (by decide)
  · intro h
    have one : ∀ i : Fin 1, i = 0 := fun i => Fin.ext (by have := i.isLt; omega)
    have ⟨i, hi⟩ := h (by intro i; rw [one i]; simp [upd])
    rw [one i] at hi
    simp [upd] at hi

/-- 強めた不変条件: a を過ぎたプロセスは x が 1。それと Goal -/
def Inv {n} (s : S n) : Prop :=
  (∀ i, s.pc i ≠ .a → s.x i = true) ∧ Goal s

theorem inv_init (n) : Inv (init n) := by
  refine ⟨fun i h => absurd rfl h, fun h => ?_⟩
  exact absurd (h 0) (by simp [init])

theorem inv_step {n} {s t : S n} (hs : Inv s) (st : Step s t) : Inv t := by
  have ⟨hx, _⟩ := hs
  cases st with
  | a i h =>
    refine ⟨fun j hj => ?_, fun hall => ?_⟩
    · by_cases e : j = i
      · simp [upd, e]
      · simp [upd, e] at hj ⊢; exact hx j hj
    · have := hall i; simp [upd] at this
  | b i h =>
    -- 先に前半を示し、後半はそれを b の後の状態に使う
    have hx' : ∀ j, (if j = i then PC.done else s.pc j) ≠ .a → s.x j = true := by
      intro j hj
      by_cases e : j = i
      · subst e; exact hx j (by simp [h])
      · simp [e] at hj; exact hx j hj
    refine ⟨fun j hj => hx' j hj, fun hall => ⟨i, ?_⟩⟩
    simp only [upd]
    exact hx' (prev i) (by have := hall (prev i); simp only [upd] at this; rw [this]; decide)

theorem inv_reach {n} {s : S n} (r : Reach s) : Inv s := by
  induction r with
  | init => exact inv_init n
  | step _ st ih => exact inv_step ih st

/-- どの n でも、全員が終わったら、どれかの y が 1 -/
theorem some_y {n} {s : S n} (r : Reach s) (h : ∀ i, s.pc i = .done) :
    ∃ i, s.y i = true :=
  (inv_reach r).2 h

end Lamport

#print axioms Counter.counter_can_be_one
#print axioms Lamport.naive_not_inductive
#print axioms Lamport.some_y
