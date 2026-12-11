/- 変異「格上げした値の番号を進めず、受け持ちだけを調べる」で、定理は真のまま落ちた 2 本の証明を直したもの（2026-12-11）。
   ser_safe: 共通の補題 inv_step を、受け持ちだけを書く検査（前提 hone）についての形にした。ser はこの変異で何も変わらない。
   promote_safe: promote は全部の値を書くので、書いた後の値は「書いた写しから受け持ちの分を引いたもの」そのもの。
   和は確定の前に写しで確かめた「引いても正」と同じなので、帰納法の不変条件なしに示した。
   no_lost_update は、この変異では定理が偽（Quint が反例を出した）ので sorry のまま。 -/
/-
write skew（Berenson ら「A Critique of ANSI SQL Isolation Levels」1995 の H5）を Lean で書いたもの。
writeskew.qnt と同じ状態機械で、確定のときの検査（Policy）を 3 通りにした。

  si      : 書く値を、写しの後に他の確定が書いていなければ確定（first-committer-wins）。Snapshot Isolation
  ser     : 読んだ値（x と y の両方）を、写しの後に他の確定が書いていなければ確定。楽観的な検査で直列化可能
  promote : SI のまま、受け持ちでない方の値も写しの値で書く（読みを書き込みに格上げ。SELECT ... FOR UPDATE に当たる）

Quint の版と違うのは、トランザクションの型 T・受け持ち・引く量・初期値を任意にしたこと。
no_lost_update は、3 つの検査のどれでも、引いた量が全部確定した値に残る（更新の消失が起きない）ことを言う。
ser_safe と promote_safe は、何個のトランザクションがどう交錯しても、x + y > 0 が保たれることを言う。
si_write_skew は、H5 の 2 つのトランザクションで x + y = -80 に着く実行があることを言う。
Berenson らの「SI は更新の消失（P4）を防ぐが write skew（A5B）は防がない」を、この 2 つで言い直した。

使い方: lean WriteSkew.lean（Lean 4.36.0、Mathlib は使わない）
-/

inductive Key where
  | x
  | y
  deriving DecidableEq, Repr

inductive Policy where
  | si
  | ser
  | promote
  deriving DecidableEq, Repr

inductive Status where
  | idle
  | active
  | committed
  | aborted
  deriving DecidableEq, Repr

structure Tx where
  st : Status
  snapVer : Nat
  snap : Key → Int

/-- アプリ: トランザクションごとの受け持ちの値と、引く量 -/
structure App (T : Type) where
  target : T → Key
  amount : T → Int

structure State (T : Type) where
  store : Key → Int      -- 確定した値
  lastWrite : Key → Nat  -- その値を最後に書いた確定の番号（0 は初期値）
  clock : Nat            -- これまでに書き込みのあった確定の数
  txs : T → Tx
  withdrawn : Int        -- 書いて確定したトランザクションが引いた量の合計（確かめるためだけの記録）

def sum (m : Key → Int) : Int := m .x + m .y

def upd {T : Type} [DecidableEq T] (f : T → Tx) (t : T) (v : Tx) : T → Tx :=
  fun u => if u = t then v else f u

/-- 確定のときに書く値 -/
def writeSet {T : Type} (p : Policy) (app : App T) (t : T) (k : Key) : Bool :=
  match p with
  | .promote => true
  | _ => k == app.target t

/-- 確定のときにぶつかりを調べる値 -/
def checkSet {T : Type} (p : Policy) (app : App T) (t : T) (k : Key) : Bool :=
  match p with
  | .ser => true
  | _ => k == app.target t

/-- 写しの後に、調べる値を誰も書いていない -/
def noConflict {T : Type} (p : Policy) (app : App T) (s : State T) (t : T) : Prop :=
  ∀ k, checkSet p app t k = true → s.lastWrite k ≤ (s.txs t).snapVer

def initState {T : Type} (v : Key → Int) : State T :=
  { store := v, lastWrite := fun _ => 0, clock := 0,
    txs := fun _ => { st := .idle, snapVer := 0, snap := v }, withdrawn := 0 }

inductive Step {T : Type} [DecidableEq T] (p : Policy) (app : App T) : State T → State T → Prop where
  | begin (s : State T) (t : T) (h : (s.txs t).st = .idle) :
      Step p app s { s with txs := upd s.txs t { st := .active, snapVer := s.clock, snap := s.store } }
  | abort (s : State T) (t : T) (h : (s.txs t).st = .active) (hc : ¬ noConflict p app s t) :
      Step p app s { s with txs := upd s.txs t { s.txs t with st := .aborted } }
  /-- 写しで確かめると決まりが破れるので、何も書かずに確定する -/
  | refuse (s : State T) (t : T) (h : (s.txs t).st = .active) (hc : noConflict p app s t)
      (hw : ¬ sum (s.txs t).snap - app.amount t > 0) :
      Step p app s { s with txs := upd s.txs t { s.txs t with st := .committed } }
  /-- 写しで確かめて、受け持ちの値から引いて書く -/
  | write (s : State T) (t : T) (h : (s.txs t).st = .active) (hc : noConflict p app s t)
      (hw : sum (s.txs t).snap - app.amount t > 0) :
      Step p app s
        { store := fun j =>
            if j = app.target t then (s.txs t).snap j - app.amount t
            else if writeSet p app t j = true then (s.txs t).snap j
            else s.store j,
          lastWrite := fun j => if j = app.target t then s.clock + 1 else s.lastWrite j,
          clock := s.clock + 1,
          txs := upd s.txs t { s.txs t with st := .committed },
          withdrawn := s.withdrawn + app.amount t }

inductive Reach {T : Type} [DecidableEq T] (p : Policy) (app : App T) (v : Key → Int) : State T → Prop where
  | init : Reach p app v (initState v)
  | step {s s' : State T} : Reach p app v s → Step p app s s' → Reach p app v s'

/-! ## どの検査でも、更新は消えない -/

/-- 帰納法で使う不変条件（3 つの検査に共通）。
1. 確定した値の和は、初期値の和から、書いて確定したトランザクションが引いた量の合計を引いたもの（更新が消えない）
2. 動いているトランザクションの写しは、その値を写しの後に誰も書いていなければ、確定した値と同じ -/
def TxInv {T : Type} (v : Key → Int) (s : State T) : Prop :=
  sum s.store = sum v - s.withdrawn ∧
  ∀ t, (s.txs t).st = .active →
    (s.txs t).snapVer ≤ s.clock ∧
    ∀ k, s.lastWrite k ≤ (s.txs t).snapVer → (s.txs t).snap k = s.store k

theorem upd_self {T : Type} [DecidableEq T] (f : T → Tx) (t : T) (v : Tx) : upd f t v t = v := by
  simp [upd]

theorem upd_other {T : Type} [DecidableEq T] (f : T → Tx) (t u : T) (v : Tx) (h : u ≠ t) :
    upd f t v u = f u := by
  simp [upd, h]

theorem target_mem {T : Type} (p : Policy) (app : App T) (t : T) :
    writeSet p app t (app.target t) = true := by
  cases p <;> simp [writeSet]

theorem sum_sub (m : Key → Int) (k : Key) (a : Int) :
    sum (fun j => if j = k then m j - a else m j) = sum m - a := by
  cases k <;> simp [sum] <;> omega

/-- 書く値の写しが確定した値と同じなら、書いた後の値は「受け持ちから引いただけ」 -/
theorem write_store_eq {T : Type} (p : Policy) (app : App T) (s : State T) (t : T)
    (hsnap : ∀ j, writeSet p app t j = true → (s.txs t).snap j = s.store j) :
    (fun j => if j = app.target t then (s.txs t).snap j - app.amount t
      else if writeSet p app t j = true then (s.txs t).snap j else s.store j)
    = (fun j => if j = app.target t then s.store j - app.amount t else s.store j) := by
  funext j
  by_cases hj : j = app.target t
  · subst hj; simp [hsnap _ (target_mem p app t)]
  · by_cases hw : writeSet p app t j = true
    · simp [hj, hw, hsnap j hw]
    · simp [hj, hw]

theorem inv_step {T : Type} [DecidableEq T] (p : Policy) (app : App T) (v : Key → Int)
    (hone : ∀ t k, writeSet p app t k = true → k = app.target t)
    {s s' : State T} (hs : TxInv v s) (hstep : Step p app s s') : TxInv v s' := by
  obtain ⟨hsum, hact⟩ := hs
  cases hstep with
  | begin t h =>
    refine ⟨hsum, ?_⟩
    intro u hu
    by_cases hut : u = t
    · subst hut
      simp [upd_self]
    · simp only [upd_other _ _ _ _ hut] at hu ⊢
      exact hact u hu
  | abort t h hc =>
    refine ⟨hsum, ?_⟩
    intro u hu
    by_cases hut : u = t
    · subst hut; simp [upd_self] at hu
    · simp only [upd_other _ _ _ _ hut] at hu ⊢
      exact hact u hu
  | refuse t h hc hw =>
    refine ⟨hsum, ?_⟩
    intro u hu
    by_cases hut : u = t
    · subst hut; simp [upd_self] at hu
    · simp only [upd_other _ _ _ _ hut] at hu ⊢
      exact hact u hu
  | write t h hc hw =>
    -- t が書く値は、写しの後に誰も書いていない（ぶつかりを調べたので）。だから写しは確定した値と同じ
    have hsnap : ∀ j, writeSet p app t j = true → (s.txs t).snap j = s.store j :=
      fun j hj => (hact t h).2 j (hc j (by rw [hone t j hj]; cases p <;> simp [checkSet]))
    refine ⟨?_, ?_⟩
    · dsimp only
      rw [write_store_eq p app s t hsnap, sum_sub]
      omega
    · intro u hu
      by_cases hut : u = t
      · subst hut; simp [upd_self] at hu
      · simp only [upd_other _ _ _ _ hut] at hu ⊢
        obtain ⟨hle, hk⟩ := hact u hu
        refine ⟨by omega, ?_⟩
        intro k hlw
        by_cases hkt : k = app.target t
        · simp [hkt] at hlw
          omega
        · have hwk : ¬ writeSet p app t k = true := fun h => hkt (hone t k h)
          simp [hkt] at hlw
          simp [hkt, hwk]
          exact hk k hlw

theorem inv_reach {T : Type} [DecidableEq T] (p : Policy) (app : App T) (v : Key → Int)
    (hone : ∀ t k, writeSet p app t k = true → k = app.target t)
    {s : State T} (hr : Reach p app v s) : TxInv v s := by
  induction hr with
  | init =>
    refine ⟨by simp [initState], ?_⟩
    intro t ht
    simp [initState] at ht
  | step _ hstep ih => exact inv_step p app v hone ih hstep

/-- si・ser・promote のどれでも、引いた量は全部確定した値に残る（更新の消失 P4 は起きない） -/
theorem no_lost_update {T : Type} [DecidableEq T] (p : Policy) (app : App T) (v : Key → Int)
    {s : State T} (hr : Reach p app v s) : sum s.store = sum v - s.withdrawn :=
  sorry -- この変異では定理が偽（Quint が反例を出した）

/-! ## 読んだ値を全部調べる検査なら、決まりは保たれる -/

/-- 調べる値が全部の値なら（ser と promote）、1 歩で x + y > 0 が保たれる -/
theorem safe_step {T : Type} [DecidableEq T] (p : Policy) (app : App T) (v : Key → Int)
    (hfull : ∀ t k, checkSet p app t k = true)
    {s s' : State T} (hinv : TxInv v s) (hpos : sum s.store > 0) (hstep : Step p app s s') :
    sum s'.store > 0 := by
  cases hstep with
  | begin t h => exact hpos
  | abort t h hc => exact hpos
  | refuse t h hc hw => exact hpos
  | write t h hc hw =>
    -- 調べる値が全部なので、写しの x と y はどちらも確定した値と同じ
    have hall : ∀ j, (s.txs t).snap j = s.store j :=
      fun j => (hinv.2 t h).2 j (hc j (hfull t j))
    have hsnap : ∀ j, writeSet p app t j = true → (s.txs t).snap j = s.store j :=
      fun j _ => hall j
    dsimp only
    rw [write_store_eq p app s t hsnap, sum_sub]
    have : sum (s.txs t).snap = sum s.store := by simp [sum, hall]
    omega

theorem safe_reach {T : Type} [DecidableEq T] (p : Policy) (app : App T) (v : Key → Int)
    (hfull : ∀ t k, checkSet p app t k = true) (hv : sum v > 0)
    (hone : ∀ t k, writeSet p app t k = true → k = app.target t)
    {s : State T} (hr : Reach p app v s) : sum s.store > 0 := by
  induction hr with
  | init => exact hv
  | @step s s' hr' hstep ih => exact safe_step p app v hfull (inv_reach p app v hone hr') ih hstep

/-- ser: どんなアプリ・初期値・交錯でも、x + y > 0 が保たれる -/
theorem ser_safe {T : Type} [DecidableEq T] (app : App T) (v : Key → Int) (hv : sum v > 0)
    {s : State T} (hr : Reach .ser app v s) : sum s.store > 0 :=
  safe_reach .ser app v (fun _ _ => rfl) hv (fun t k h => by simpa [writeSet] using h) hr

/-- promote: 読みを書き込みに格上げすれば、SI のままでも x + y > 0 が保たれる -/
theorem promote_safe {T : Type} [DecidableEq T] (app : App T) (v : Key → Int) (hv : sum v > 0)
    {s : State T} (hr : Reach .promote app v s) : sum s.store > 0 := by
  -- promote は全部の値を書くので、書いた後の値は書いた写しから引いたものそのもの
  induction hr with
  | init => exact hv
  | step _ hstep ih =>
    cases hstep with
    | begin => exact ih
    | abort => exact ih
    | refuse => exact ih
    | write t h hc hw =>
      rename_i s0 _
      show sum (fun j => if j = app.target t then (s0.txs t).snap j - app.amount t
        else if writeSet .promote app t j = true then (s0.txs t).snap j else s0.store j) > 0
      simp only [writeSet, if_true]
      rw [sum_sub]
      exact hw

/-! ## SI では H5 の実行で決まりが破れる -/

inductive H5Tx where
  | t1
  | t2
  deriving DecidableEq, Repr

/-- H5: T1 は y から、T2 は x から 90 を引く -/
def h5 : App H5Tx where
  target := fun | .t1 => .y | .t2 => .x
  amount := fun _ => 90

def v50 : Key → Int := fun _ => 50

/-- SI で、T1 と T2 が同じ写し（50, 50）を読み、別々の値を書いて両方確定し、x + y = -80 に着く -/
theorem si_write_skew :
    ∃ s : State H5Tx, Reach .si h5 v50 s ∧ sum s.store = -80 := by
  -- 1. T2 が始まる  2. T1 が始まる  3. T1 が y を書いて確定  4. T2 が x を書いて確定
  let s0 : State H5Tx := initState v50
  let s1 : State H5Tx := { s0 with txs := upd s0.txs .t2 { st := .active, snapVer := s0.clock, snap := s0.store } }
  let s2 : State H5Tx := { s1 with txs := upd s1.txs .t1 { st := .active, snapVer := s1.clock, snap := s1.store } }
  have r1 : Reach .si h5 v50 s1 := .step .init (.begin s0 .t2 rfl)
  have r2 : Reach .si h5 v50 s2 := .step r1 (.begin s1 .t1 rfl)
  have c3 : noConflict .si h5 s2 .t1 := by
    intro k _; simp [s2, s1, s0, initState, upd]
  have w3 : sum (s2.txs .t1).snap - h5.amount .t1 > 0 := by
    simp [s2, s1, s0, initState, upd, sum, h5, v50]
  have r3 := Reach.step r2 (Step.write s2 .t1 (by simp [s2, upd]) c3 w3)
  refine ⟨_, Reach.step r3 (Step.write _ .t2 ?_ ?_ ?_), ?_⟩
  · simp [s2, s1, upd]
  · -- T1 が書いたのは y で、T2 が書く x は写しの後に誰も書いていない
    intro k hk
    simp [writeSet, checkSet, h5] at hk
    subst hk
    simp [s2, s1, s0, initState, upd, writeSet, h5]
  · simp [s2, s1, s0, initState, upd, sum, h5, v50]
  · simp [s2, s1, s0, initState, upd, sum, h5, v50, writeSet]

/-- 確かめ: ser で「引いて書く確定」は起きる（ser_safe が、何も書けないから通ったのではない） -/
theorem ser_can_write : ∃ s : State H5Tx, Reach .ser h5 v50 s ∧ s.clock = 1 := by
  let s0 : State H5Tx := initState v50
  let s1 : State H5Tx := { s0 with txs := upd s0.txs .t1 { st := .active, snapVer := s0.clock, snap := s0.store } }
  have r1 : Reach .ser h5 v50 s1 := .step .init (.begin s0 .t1 rfl)
  refine ⟨_, Reach.step r1 (Step.write s1 .t1 ?_ ?_ ?_), rfl⟩
  · simp [s1, upd]
  · intro k _; simp [s1, s0, initState, upd]
  · simp [s1, s0, initState, upd, sum, h5, v50]

#print axioms no_lost_update
#print axioms ser_safe
#print axioms promote_safe
#print axioms si_write_skew
#print axioms ser_can_write
