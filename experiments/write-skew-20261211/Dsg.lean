/-
write skew のモデル（WriteSkew.lean）で、直列化可能性を Adya の依存のグラフ（DSG）の形で証明する（2026-12-12）。

Adya の定義: 確定したトランザクションを点にし、次の 3 種の辺を張る。直列化可能（PL-3）は、このグラフに輪が無いこと。
- 書き込みの依存（ww）: t が書いた値の、後の版を u が書いた
- 読みの依存（wr）: t が書いた版を、u が読んだ
- 反依存（rw）: t が読んだ版より後の版を、u が書いた
Adya は ww と rw を「すぐ次の版」の間だけに張る。ここでは「後の版」全部に張る。足した辺は、すぐ次の版の辺をつないだ道と同じ所を結ぶので、輪があるかどうかは変わらない。

履歴: Adya のグラフは、実行の記録（どのトランザクションがどの版を読み、どの版を書いたか）から作る。
モデルの状態にはその記録が無いので、記録 Ghost を足した ReachH を作った。
ReachH の状態の部分は Reach とちょうど同じ（reachH_reach と reach_reachH、両向き）。
- rv t k: t が始まったときの、値 k の最後の書き手の番号（t が読んだ k の版。0 は初期値）
- w t k: t が確定して k を書いたか
- ver t: t が書いた版の番号（確定したときの clock + 1）
- pos t: t が確定した順番（輪が無いことを示すための番号で、グラフの辺には使わない）

示したこと
- ser_dsg_acyclic・promote_dsg_acyclic: どの実行でも、確定したトランザクションの依存のグラフに輪が無い
  どの辺も確定の順番を前に進めるから（dep_pos）
- si_dsg_cycle: SI では、H5 の 4 歩の実行で、T1 → T2 → T1 の輪ができる。2 本とも反依存
  （Cerone・Gotsman の「SI の輪は隣り合う反依存 2 本を含む」の形）

使い方:
  lean -o WriteSkew.olean WriteSkew.lean
  LEAN_PATH=. lean Dsg.lean
-/
import WriteSkew

def updF {T α : Type} [DecidableEq T] (f : T → α) (t : T) (a : α) : T → α :=
  fun u => if u = t then a else f u

theorem updF_self {T α : Type} [DecidableEq T] (f : T → α) (t : T) (a : α) : updF f t a t = a := by
  simp [updF]

theorem updF_other {T α : Type} [DecidableEq T] (f : T → α) (t u : T) (a : α) (h : u ≠ t) :
    updF f t a u = f u := by
  simp [updF, h]

/-- 実行の記録（Adya の履歴にあたる） -/
structure Ghost (T : Type) where
  rv : T → Key → Nat
  w : T → Key → Bool
  ver : T → Nat
  pos : T → Nat
  n : Nat

def ghost0 {T : Type} : Ghost T :=
  { rv := fun _ _ => 0, w := fun _ _ => false, ver := fun _ => 0, pos := fun _ => 0, n := 0 }

/-- 1 歩で記録をどう足すか。t は、その歩で状態の変わったトランザクション
- 始まった: t の読む版を、今の各値の最後の書き手の番号にする
- 書いて確定した（clock が進んだ）: t が書いた値（writeSet）、版の番号、確定の順番を記録する
- 書かずに確定した: 書いた値は無し、確定の順番を記録する
- 取りやめた: 何も足さない -/
def gnext {T : Type} [DecidableEq T] (p : Policy) (app : App T) (s s' : State T) (t : T) (g : Ghost T) :
    Ghost T :=
  if (s'.txs t).st = .active then { g with rv := updF g.rv t s.lastWrite }
  else if (s'.txs t).st = .committed then
    if s'.clock = s.clock + 1 then
      { g with w := updF g.w t (writeSet p app t), ver := updF g.ver t (s.clock + 1),
               pos := updF g.pos t g.n, n := g.n + 1 }
    else { g with w := updF g.w t (fun _ => false), pos := updF g.pos t g.n, n := g.n + 1 }
  else g

/-- Reach に記録を足したもの。歩は元のモデルの Step そのもので、記録は gnext で足す -/
inductive ReachH {T : Type} [DecidableEq T] (p : Policy) (app : App T) (v : Key → Int) :
    State T → Ghost T → Prop where
  | init : ReachH p app v (initState v) ghost0
  | step {s s' : State T} {g : Ghost T} (t : T) :
      ReachH p app v s g → Step p app s s' → (s'.txs t).st ≠ (s.txs t).st →
      ReachH p app v s' (gnext p app s s' t g)

/-- 記録つきの実行は、元のモデルの実行 -/
theorem reachH_reach {T : Type} [DecidableEq T] {p : Policy} {app : App T} {v : Key → Int}
    {s : State T} {g : Ghost T} (hr : ReachH p app v s g) : Reach p app v s := by
  induction hr with
  | init => exact .init
  | step _ _ hstep _ ih => exact .step ih hstep

/-- 元のモデルのどの実行にも、記録がつけられる -/
theorem reach_reachH {T : Type} [DecidableEq T] {p : Policy} {app : App T} {v : Key → Int}
    {s : State T} (hr : Reach p app v s) : ∃ g, ReachH p app v s g := by
  induction hr with
  | init => exact ⟨_, .init⟩
  | step _ hstep ih =>
    obtain ⟨g, hg⟩ := ih
    cases hstep with
    | begin t h => exact ⟨_, .step t hg (.begin _ t h) (by simp [upd, h])⟩
    | abort t h hc => exact ⟨_, .step t hg (.abort _ t h hc) (by simp [upd, h])⟩
    | refuse t h hc hw => exact ⟨_, .step t hg (.refuse _ t h hc hw) (by simp [upd, h])⟩
    | write t h hc hw => exact ⟨_, .step t hg (.write _ t h hc hw) (by simp [upd, h])⟩

/-- 1 歩で状態が変わるトランザクションは 1 つだけ -/
theorem changed_eq {T : Type} [DecidableEq T] {f : T → Tx} {t t' : T} {x : Tx}
    (h : (upd f t x t').st ≠ (f t').st) : t' = t := by
  by_cases e : t' = t
  · exact e
  · simp [upd, e] at h

theorem gnext_begin {T : Type} [DecidableEq T] (p : Policy) (app : App T) (s : State T) (t : T) (g : Ghost T) :
    gnext p app s { s with txs := upd s.txs t { st := .active, snapVer := s.clock, snap := s.store } } t g =
      { g with rv := updF g.rv t s.lastWrite } := by
  simp [gnext, upd]

theorem gnext_abort {T : Type} [DecidableEq T] (p : Policy) (app : App T) (s : State T) (t : T) (g : Ghost T) :
    gnext p app s { s with txs := upd s.txs t { s.txs t with st := .aborted } } t g = g := by
  simp [gnext, upd]

theorem gnext_refuse {T : Type} [DecidableEq T] (p : Policy) (app : App T) (s : State T) (t : T) (g : Ghost T) :
    gnext p app s { s with txs := upd s.txs t { s.txs t with st := .committed } } t g =
      { g with w := updF g.w t (fun _ => false), pos := updF g.pos t g.n, n := g.n + 1 } := by
  have hc : ¬ s.clock = s.clock + 1 := Nat.ne_of_lt (Nat.lt_succ_self _)
  have ha : ¬ Status.committed = Status.active := by decide
  unfold gnext
  simp only [upd, ite_true, ha, hc, ite_false]

theorem gnext_write {T : Type} [DecidableEq T] (p : Policy) (app : App T) (s : State T) (t : T) (g : Ghost T)
    (store' : Key → Int) (lw' : Key → Nat) (wd' : Int) :
    gnext p app s
        { store := store',
          lastWrite := lw',
          clock := s.clock + 1,
          txs := upd s.txs t { s.txs t with st := .committed },
          withdrawn := wd' } t g =
      { g with w := updF g.w t (writeSet p app t), ver := updF g.ver t (s.clock + 1),
               pos := updF g.pos t g.n, n := g.n + 1 } := by
  simp [gnext, upd]

/-! ## 依存のグラフ -/

def Committed {T : Type} (s : State T) (t : T) : Prop := (s.txs t).st = .committed

/-- 書き込みの依存: t と u が同じ値を書き、u の版が後 -/
def WW {T : Type} (g : Ghost T) (t u : T) : Prop :=
  ∃ k, g.w t k = true ∧ g.w u k = true ∧ g.ver t < g.ver u

/-- 読みの依存: u が、t の書いた版を読んだ -/
def WR {T : Type} (g : Ghost T) (t u : T) : Prop :=
  ∃ k, g.w t k = true ∧ g.rv u k = g.ver t

/-- 反依存: t が読んだ版より後の版を、u が書いた -/
def RW {T : Type} (g : Ghost T) (t u : T) : Prop :=
  ∃ k, g.w u k = true ∧ g.rv t k < g.ver u

/-- 依存のグラフの辺（確定したトランザクションの間だけ） -/
def Dep {T : Type} (s : State T) (g : Ghost T) (t u : T) : Prop :=
  Committed s t ∧ Committed s u ∧ t ≠ u ∧ (WW g t u ∨ WR g t u ∨ RW g t u)

/-- 辺をたどる道 -/
inductive Path {T : Type} (E : T → T → Prop) : T → T → Prop where
  | one {a b : T} : E a b → Path E a b
  | cons {a b c : T} : E a b → Path E b c → Path E a c

def Acyclic {T : Type} (E : T → T → Prop) : Prop := ∀ t, ¬ Path E t t

/-! ## 不変条件 -/

/-- どの検査でも成り立つ記録の性質 -/
structure DInv {T : Type} (s : State T) (g : Ghost T) : Prop where
  lw_clock : ∀ k, s.lastWrite k ≤ s.clock
  rv_snap : ∀ t, (s.txs t).st = .active → ∀ k, g.rv t k ≤ (s.txs t).snapVer
  rv_lw : ∀ t, (s.txs t).st = .active → ∀ k, s.lastWrite k ≤ (s.txs t).snapVer → s.lastWrite k = g.rv t k
  pos_lt : ∀ t, Committed s t → g.pos t < g.n
  pos_ne : ∀ t u, Committed s t → Committed s u → t ≠ u → g.pos t ≠ g.pos u
  rv_clock : ∀ t, Committed s t → ∀ k, g.rv t k ≤ s.clock
  ver_lw : ∀ t, Committed s t → ∀ k, g.w t k = true → g.ver t ≤ s.lastWrite k
  ww_order : ∀ t u, Committed s t → Committed s u → g.pos t < g.pos u →
    ∀ k k', g.w t k = true → g.w u k' = true → g.ver t < g.ver u
  wr_order : ∀ t u, Committed s t → Committed s u → g.pos t < g.pos u →
    ∀ k k', g.w u k' = true → g.rv t k < g.ver u

/-- 全部の値を確定のときに調べる検査で成り立つ性質: 先に確定した書き手の版は、後に確定したものが読んだ版に含まれる -/
def SerInv {T : Type} (s : State T) (g : Ghost T) : Prop :=
  ∀ t u, Committed s t → Committed s u → g.pos t < g.pos u →
    ∀ k, g.w t k = true → g.ver t ≤ g.rv u k

theorem committed_upd {T : Type} [DecidableEq T] (f : T → Tx) (t u : T) (x : Tx) (hu : u ≠ t) :
    (upd f t x u).st = .committed ↔ (f u).st = .committed := by
  simp [upd, hu]

theorem dinv_reach {T : Type} [DecidableEq T] {p : Policy} {app : App T} {v : Key → Int}
    {s : State T} {g : Ghost T} (hr : ReachH p app v s g) : DInv s g := by
  induction hr with
  | init =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [initState, Committed]
  | @step s s' g t' hr' hstep hne ih =>
    cases hstep with
    | begin t h =>
      obtain rfl : t = t' := (changed_eq hne).symm
      rw [gnext_begin]
      have hnt : ∀ u, Committed { s with txs := upd s.txs t { st := .active, snapVer := s.clock, snap := s.store } } u →
          u ≠ t ∧ Committed s u := by
        intro u hu
        by_cases hut : u = t
        · subst hut; simp [Committed, upd] at hu
        · exact ⟨hut, (committed_upd _ _ _ _ hut).1 hu⟩
      refine ⟨ih.lw_clock, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro u hu k
        by_cases hut : u = t
        · subst hut; simp [upd, updF]; exact ih.lw_clock k
        · simp [upd, updF, hut] at hu ⊢; exact ih.rv_snap u hu k
      · intro u hu k hk
        by_cases hut : u = t
        · subst hut; simp [updF]
        · simp [upd, updF, hut] at hu hk ⊢; exact ih.rv_lw u hu k hk
      · intro u hu; exact ih.pos_lt u (hnt u hu).2
      · intro a b ha hb hab; exact ih.pos_ne a b (hnt a ha).2 (hnt b hb).2 hab
      · intro u hu k
        obtain ⟨hut, hc⟩ := hnt u hu
        simp only [updF_other _ _ _ _ hut]; exact ih.rv_clock u hc k
      · intro u hu k hk; exact ih.ver_lw u (hnt u hu).2 k hk
      · intro a b ha hb hab k k' hka hkb
        exact ih.ww_order a b (hnt a ha).2 (hnt b hb).2 hab k k' hka hkb
      · intro a b ha hb hab k k' hkb
        obtain ⟨hat, hca⟩ := hnt a ha
        simp only [updF_other _ _ _ _ hat]
        exact ih.wr_order a b hca (hnt b hb).2 hab k k' hkb
    | abort t h hc =>
      obtain rfl : t = t' := (changed_eq hne).symm
      rw [gnext_abort]
      have hnt : ∀ u, Committed { s with txs := upd s.txs t { s.txs t with st := .aborted } } u →
          u ≠ t ∧ Committed s u := by
        intro u hu
        by_cases hut : u = t
        · subst hut; simp [Committed, upd] at hu
        · exact ⟨hut, (committed_upd _ _ _ _ hut).1 hu⟩
      refine ⟨ih.lw_clock, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro u hu k
        by_cases hut : u = t
        · subst hut; simp [upd] at hu
        · simp [upd, hut] at hu ⊢; exact ih.rv_snap u hu k
      · intro u hu k hk
        by_cases hut : u = t
        · subst hut; simp [upd] at hu
        · simp [upd, hut] at hu hk ⊢; exact ih.rv_lw u hu k hk
      · intro u hu; exact ih.pos_lt u (hnt u hu).2
      · intro a b ha hb hab; exact ih.pos_ne a b (hnt a ha).2 (hnt b hb).2 hab
      · intro u hu k; exact ih.rv_clock u (hnt u hu).2 k
      · intro u hu k hk; exact ih.ver_lw u (hnt u hu).2 k hk
      · intro a b ha hb hab k k' hka hkb
        exact ih.ww_order a b (hnt a ha).2 (hnt b hb).2 hab k k' hka hkb
      · intro a b ha hb hab k k' hkb
        exact ih.wr_order a b (hnt a ha).2 (hnt b hb).2 hab k k' hkb
    | refuse t h hc hw =>
      obtain rfl : t = t' := (changed_eq hne).symm
      rw [gnext_refuse]
      have hti := inv_reach p app v (reachH_reach hr')
      have hsv := (hti.2 t h).1
      have hct : ¬ Committed s t := by simp [Committed, h]
      have hcm : ∀ u, (upd s.txs t { s.txs t with st := .committed } u).st = .committed ↔
          u = t ∨ (u ≠ t ∧ Committed s u) := by
        intro u
        by_cases hut : u = t
        · subst hut; simp [Committed, upd]
        · simp [Committed, upd, hut]
      have hpos_old : ∀ u, Committed s u → g.pos u < g.n := ih.pos_lt
      refine ⟨ih.lw_clock, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro u hu k
        by_cases hut : u = t
        · subst hut; simp [upd] at hu
        · simp [upd, hut] at hu ⊢; exact ih.rv_snap u hu k
      · intro u hu k hk
        by_cases hut : u = t
        · subst hut; simp [upd] at hu
        · simp [upd, hut] at hu hk ⊢; exact ih.rv_lw u hu k hk
      · intro u hu
        rcases (hcm u).1 hu with rfl | ⟨hut, hcu⟩
        · simp [updF]
        · simp only [updF_other _ _ _ _ hut]; have := hpos_old u hcu; omega
      · intro a b ha hb hab
        rcases (hcm a).1 ha with rfl | ⟨hat, hca⟩ <;> rcases (hcm b).1 hb with rfl | ⟨hbt, hcb⟩
        · exact absurd rfl hab
        · simp only [updF_self, updF_other _ _ _ _ hbt]; have := hpos_old b hcb; omega
        · simp only [updF_self, updF_other _ _ _ _ hat]; have := hpos_old a hca; omega
        · simp only [updF_other _ _ _ _ hat, updF_other _ _ _ _ hbt]; exact ih.pos_ne a b hca hcb hab
      · intro u hu k
        rcases (hcm u).1 hu with rfl | ⟨hut, hcu⟩
        · have := ih.rv_snap u h k; dsimp only; omega
        · exact ih.rv_clock u hcu k
      · intro u hu k hk
        rcases (hcm u).1 hu with rfl | ⟨hut, hcu⟩
        · simp [updF] at hk
        · simp only [updF_other _ _ _ _ hut] at hk ⊢; exact ih.ver_lw u hcu k hk
      · intro a b ha hb hab k k' hka hkb
        rcases (hcm a).1 ha with rfl | ⟨hat, hca⟩ <;> rcases (hcm b).1 hb with rfl | ⟨hbt, hcb⟩
        · omega
        · simp only [updF_self, updF_other _ _ _ _ hbt] at hab; have := hpos_old b hcb; omega
        · simp [updF] at hkb
        · simp only [updF_other _ _ _ _ hat, updF_other _ _ _ _ hbt] at hab hka hkb ⊢
          exact ih.ww_order a b hca hcb hab k k' hka hkb
      · intro a b ha hb hab k k' hkb
        rcases (hcm a).1 ha with rfl | ⟨hat, hca⟩ <;> rcases (hcm b).1 hb with rfl | ⟨hbt, hcb⟩
        · omega
        · simp only [updF_self, updF_other _ _ _ _ hbt] at hab; have := hpos_old b hcb; omega
        · simp [updF] at hkb
        · simp only [updF_other _ _ _ _ hat, updF_other _ _ _ _ hbt] at hab hkb ⊢
          exact ih.wr_order a b hca hcb hab k k' hkb
    | write t h hc hw =>
      obtain rfl : t = t' := (changed_eq hne).symm
      rw [gnext_write]
      have hti := inv_reach p app v (reachH_reach hr')
      have hsv := (hti.2 t h).1
      have hcm : ∀ u, (upd s.txs t { s.txs t with st := .committed } u).st = .committed ↔
          u = t ∨ (u ≠ t ∧ Committed s u) := by
        intro u
        by_cases hut : u = t
        · subst hut; simp [Committed, upd]
        · simp [Committed, upd, hut]
      have hpos_old : ∀ u, Committed s u → g.pos u < g.n := ih.pos_lt
      have hlw_le : ∀ k, s.lastWrite k ≤ s.clock := ih.lw_clock
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro k; dsimp only; split <;> (have := hlw_le k; omega)
      · intro u hu k
        by_cases hut : u = t
        · subst hut; simp [upd] at hu
        · simp [upd, hut] at hu ⊢; exact ih.rv_snap u hu k
      · intro u hu k hk
        by_cases hut : u = t
        · subst hut; simp [upd] at hu
        · simp [upd, hut] at hu hk ⊢
          have hsu := (hti.2 u hu).1
          by_cases hwk : writeSet p app t k = true
          · simp [hwk] at hk; omega
          · simp [hwk] at hk ⊢; exact ih.rv_lw u hu k hk
      · intro u hu
        rcases (hcm u).1 hu with rfl | ⟨hut, hcu⟩
        · simp [updF]
        · simp only [updF_other _ _ _ _ hut]; have := hpos_old u hcu; omega
      · intro a b ha hb hab
        rcases (hcm a).1 ha with rfl | ⟨hat, hca⟩ <;> rcases (hcm b).1 hb with rfl | ⟨hbt, hcb⟩
        · exact absurd rfl hab
        · simp only [updF_self, updF_other _ _ _ _ hbt]; have := hpos_old b hcb; omega
        · simp only [updF_self, updF_other _ _ _ _ hat]; have := hpos_old a hca; omega
        · simp only [updF_other _ _ _ _ hat, updF_other _ _ _ _ hbt]; exact ih.pos_ne a b hca hcb hab
      · intro u hu k
        rcases (hcm u).1 hu with rfl | ⟨hut, hcu⟩
        · have := ih.rv_snap u h k; dsimp only; omega
        · have := ih.rv_clock u hcu k; dsimp only; omega
      · intro u hu k hk
        rcases (hcm u).1 hu with rfl | ⟨hut, hcu⟩
        · simp [updF] at hk ⊢; simp [hk]
        · simp only [updF_other _ _ _ _ hut] at hk ⊢
          have h1 := ih.ver_lw u hcu k hk
          have h2 := hlw_le k
          split <;> omega
      · intro a b ha hb hab k k' hka hkb
        rcases (hcm a).1 ha with rfl | ⟨hat, hca⟩ <;> rcases (hcm b).1 hb with rfl | ⟨hbt, hcb⟩
        · omega
        · simp only [updF_self, updF_other _ _ _ _ hbt] at hab; have := hpos_old b hcb; omega
        · simp only [updF_self, updF_other _ _ _ _ hat] at hka ⊢
          have h1 := ih.ver_lw a hca k hka
          have h2 := hlw_le k
          omega
        · simp only [updF_other _ _ _ _ hat, updF_other _ _ _ _ hbt] at hab hka hkb ⊢
          exact ih.ww_order a b hca hcb hab k k' hka hkb
      · intro a b ha hb hab k k' hkb
        rcases (hcm a).1 ha with rfl | ⟨hat, hca⟩ <;> rcases (hcm b).1 hb with rfl | ⟨hbt, hcb⟩
        · omega
        · simp only [updF_self, updF_other _ _ _ _ hbt] at hab; have := hpos_old b hcb; omega
        · simp only [updF_self] at hkb ⊢
          have := ih.rv_clock a hca k
          omega
        · simp only [updF_other _ _ _ _ hat, updF_other _ _ _ _ hbt] at hab hkb ⊢
          exact ih.wr_order a b hca hcb hab k k' hkb

/-- 全部の値を確定のときに調べる検査なら、先に確定した書き手の版は、後に確定したものが読んだ版に含まれる -/
theorem serinv_reach {T : Type} [DecidableEq T] {p : Policy} {app : App T} {v : Key → Int}
    (hfull : ∀ t k, checkSet p app t k = true)
    {s : State T} {g : Ghost T} (hr : ReachH p app v s g) : SerInv s g := by
  induction hr with
  | init => intro a b ha; simp [initState, Committed] at ha
  | @step s s' g t' hr' hstep hne ih =>
    cases hstep with
    | begin t h =>
      obtain rfl : t = t' := (changed_eq hne).symm
      rw [gnext_begin]
      intro a b ha hb hab k hk
      have hat : a ≠ t := by intro e; subst e; simp [Committed, upd] at ha
      have hbt : b ≠ t := by intro e; subst e; simp [Committed, upd] at hb
      simp only [Committed, committed_upd _ _ _ _ hat, committed_upd _ _ _ _ hbt] at ha hb
      simp only [updF_other _ _ _ _ hbt]
      exact ih a b ha hb hab k hk
    | abort t h hc =>
      obtain rfl : t = t' := (changed_eq hne).symm
      rw [gnext_abort]
      intro a b ha hb hab k hk
      have hat : a ≠ t := by intro e; subst e; simp [Committed, upd] at ha
      have hbt : b ≠ t := by intro e; subst e; simp [Committed, upd] at hb
      simp only [Committed, committed_upd _ _ _ _ hat, committed_upd _ _ _ _ hbt] at ha hb
      exact ih a b ha hb hab k hk
    | refuse t h hc hw =>
      obtain rfl : t = t' := (changed_eq hne).symm
      rw [gnext_refuse]
      have hd := dinv_reach hr'
      intro a b ha hb hab k hk
      by_cases hat : a = t
      · subst hat; simp [updF] at hk
      · simp only [Committed, committed_upd _ _ _ _ hat] at ha
        simp only [updF_other _ _ _ _ hat] at hab hk ⊢
        by_cases hbt : b = t
        · subst hbt
          -- 新しく確定した b は、全部の値を調べたので、読んだ版は今の最後の書き手と同じ
          have hlw := hd.rv_lw b h k (hc k (hfull b k))
          have := hd.ver_lw a ha k hk
          omega
        · simp only [Committed, committed_upd _ _ _ _ hbt] at hb
          simp only [updF_other _ _ _ _ hbt] at hab ⊢
          exact ih a b ha hb hab k hk
    | write t h hc hw =>
      obtain rfl : t = t' := (changed_eq hne).symm
      rw [gnext_write]
      have hd := dinv_reach hr'
      intro a b ha hb hab k hk
      by_cases hat : a = t
      · subst hat
        by_cases hbt : b = a
        · subst hbt; omega
        · simp only [Committed, committed_upd _ _ _ _ hbt] at hb
          simp only [updF_self, updF_other _ _ _ _ hbt] at hab
          have := hd.pos_lt b hb
          omega
      · simp only [Committed, committed_upd _ _ _ _ hat] at ha
        simp only [updF_other _ _ _ _ hat] at hab hk ⊢
        by_cases hbt : b = t
        · subst hbt
          have hlw := hd.rv_lw b h k (hc k (hfull b k))
          have := hd.ver_lw a ha k hk
          omega
        · simp only [Committed, committed_upd _ _ _ _ hbt] at hb
          simp only [updF_other _ _ _ _ hbt] at hab ⊢
          exact ih a b ha hb hab k hk

/-! ## 輪が無いこと -/

/-- どの辺も、確定の順番を前に進める -/
theorem dep_pos {T : Type} {s : State T} {g : Ghost T} (hd : DInv s g) (hs : SerInv s g)
    {t u : T} (e : Dep s g t u) : g.pos t < g.pos u := by
  obtain ⟨ct, cu, hne, he⟩ := e
  have hneq := hd.pos_ne t u ct cu hne
  rcases Nat.lt_or_ge (g.pos t) (g.pos u) with hlt | hge
  · exact hlt
  exfalso
  have hut : g.pos u < g.pos t := by omega
  rcases he with ⟨k, hkt, hku, hv⟩ | ⟨k, hkt, hr⟩ | ⟨k, hku, hr⟩
  · have := hd.ww_order u t cu ct hut k k hku hkt; omega
  · have := hd.wr_order u t cu ct hut k k hkt; omega
  · have := hs u t cu ct hut k hku; omega

theorem path_pos {T : Type} {s : State T} {g : Ghost T} (hd : DInv s g) (hs : SerInv s g)
    {a b : T} (hp : Path (Dep s g) a b) : g.pos a < g.pos b := by
  induction hp with
  | one e => exact dep_pos hd hs e
  | cons e _ ih => have := dep_pos hd hs e; omega

theorem dsg_acyclic_reach {T : Type} [DecidableEq T] (p : Policy) (app : App T) (v : Key → Int)
    (hfull : ∀ t k, checkSet p app t k = true)
    {s : State T} {g : Ghost T} (hr : ReachH p app v s g) : Acyclic (Dep s g) := by
  intro t hp
  have := path_pos (dinv_reach hr) (serinv_reach hfull hr) hp
  omega

/-- ser: どの実行でも、依存のグラフに輪が無い -/
theorem ser_dsg_acyclic {T : Type} [DecidableEq T] (app : App T) (v : Key → Int)
    {s : State T} {g : Ghost T} (hr : ReachH .ser app v s g) : Acyclic (Dep s g) :=
  dsg_acyclic_reach .ser app v (fun _ _ => rfl) hr

/-- promote: どの実行でも、依存のグラフに輪が無い -/
theorem promote_dsg_acyclic {T : Type} [DecidableEq T] (app : App T) (v : Key → Int)
    {s : State T} {g : Ghost T} (hr : ReachH .promote app v s g) : Acyclic (Dep s g) :=
  dsg_acyclic_reach .promote app v (fun _ _ => rfl) hr

/-- 元のモデルの言葉で: ser で到達できるどの状態にも、輪の無い依存のグラフを持つ記録がある -/
theorem ser_reach_dsg_acyclic {T : Type} [DecidableEq T] (app : App T) (v : Key → Int)
    {s : State T} (hr : Reach .ser app v s) : ∃ g, ReachH .ser app v s g ∧ Acyclic (Dep s g) := by
  obtain ⟨g, hg⟩ := reach_reachH hr
  exact ⟨g, hg, ser_dsg_acyclic app v hg⟩

/-! ## SI では輪ができる -/

/-- 2 本の辺が行き来すれば、輪がある -/
theorem not_acyclic_of_two {T : Type} {s : State T} {g : Ghost T} {a b : T}
    (d1 : Dep s g a b) (d2 : Dep s g b a) : ¬ Acyclic (Dep s g) :=
  fun hac => hac a (.cons d1 (.one d2))

/-- SI の H5 の 4 歩で、T1 → T2 → T1 の輪ができる。2 本とも反依存（T1 が読んだ x の後の版を T2 が書き、T2 が読んだ y の後の版を T1 が書いた） -/
theorem si_dsg_cycle :
    ∃ s g, ReachH .si h5 v50 s g ∧ RW g .t1 .t2 ∧ RW g .t2 .t1 ∧
      Dep s g .t1 .t2 ∧ Dep s g .t2 .t1 := by
  -- 1. T2 が始まる  2. T1 が始まる  3. T1 が y を書いて確定  4. T2 が x を書いて確定
  let s0 : State H5Tx := initState v50
  let s1 : State H5Tx := { s0 with txs := upd s0.txs .t2 { st := .active, snapVer := s0.clock, snap := s0.store } }
  let s2 : State H5Tx := { s1 with txs := upd s1.txs .t1 { st := .active, snapVer := s1.clock, snap := s1.store } }
  have r1 : ReachH .si h5 v50 s1 _ :=
    ReachH.step H5Tx.t2 ReachH.init (Step.begin s0 .t2 rfl) (by simp [s1, s0, upd, initState])
  have r2 : ReachH .si h5 v50 s2 _ :=
    ReachH.step H5Tx.t1 r1 (Step.begin s1 .t1 rfl) (by simp [s2, s1, s0, upd, initState])
  have c3 : noConflict .si h5 s2 .t1 := by
    intro k _; simp [s2, s1, s0, initState, upd]
  have w3 : sum (s2.txs .t1).snap - h5.amount .t1 > 0 := by
    simp [s2, s1, s0, initState, upd, sum, h5, v50]
  have r3 := ReachH.step H5Tx.t1 r2 (Step.write s2 .t1 (by simp [s2, upd]) c3 w3) (by simp [s2, s1, upd])
  have r4 := ReachH.step H5Tx.t2 r3 (Step.write _ .t2 ?h4 ?c4 ?w4) (by simp [s2, s1, upd])
  case h4 => simp [s2, s1, upd]
  case c4 =>
    intro k hk
    simp [writeSet, checkSet, h5] at hk
    subst hk
    simp [s2, s1, s0, initState, upd, writeSet, h5]
  case w4 => simp [s2, s1, s0, initState, upd, sum, h5, v50]
  refine ⟨_, _, r4, ⟨.x, ?_, ?_⟩, ⟨.y, ?_, ?_⟩,
    ⟨?_, ?_, by decide, Or.inr (Or.inr ⟨.x, ?_, ?_⟩)⟩, ⟨?_, ?_, by decide, Or.inr (Or.inr ⟨.y, ?_, ?_⟩)⟩⟩ <;>
    simp [gnext, updF, writeSet, h5, Committed, upd, s2, s1, s0, initState, ghost0]

theorem si_dsg_not_acyclic :
    ∃ s g, ReachH .si h5 v50 s g ∧ ¬ Acyclic (Dep s g) := by
  obtain ⟨s, g, hr, -, -, d12, d21⟩ := si_dsg_cycle
  exact ⟨s, g, hr, not_acyclic_of_two d12 d21⟩

#print axioms reachH_reach
#print axioms reach_reachH
#print axioms ser_dsg_acyclic
#print axioms promote_dsg_acyclic
#print axioms ser_reach_dsg_acyclic
#print axioms si_dsg_cycle
#print axioms si_dsg_not_acyclic
