/-
write skew のモデル（WriteSkew.lean）で、直列化可能性そのものを証明する（2026-12-12）。

直列化可能の定義（教科書の「ある順に 1 つずつ実行したのと同じ」）:
確定したトランザクションを並べた列 order があって、
  1. order には確定したトランザクションがちょうど 1 回ずつ並ぶ
  2. order の i 番目のトランザクションが読んだ写しは、order の前の i 個を 1 つずつ実行した後の値と同じ
  3. 確定した値は、order の全部を 1 つずつ実行した後の値と同じ
2 があるので、各トランザクションの判断（引いても正か）も、1 つずつ実行したときと同じになる。
取りやめた（abort した）トランザクションと、動いている途中のトランザクションは並べない。

示したこと
- serializable_reach: 読んだ値（x と y の全部）を確定のときに調べる検査なら、到達できる全部の状態が直列化可能。
  順は確定した順。ser と promote がこれに当たる（ser_serializable・promote_serializable）
- si_not_serializable: SI では、H5 の 4 歩で着く状態は直列化可能でない（どの順に 1 つずつ実行しても x + y は正のまま）

使い方:
  lean -o WriteSkew.olean WriteSkew.lean
  LEAN_PATH=. lean Serializable.lean
-/
import WriteSkew

/-- 1 つずつ実行するときの 1 歩: 今の値を読み、受け持ちから引いても和が正なら引く。正でなければ何もしない -/
def serialStep {T : Type} (app : App T) (m : Key → Int) (t : T) : Key → Int :=
  if sum m - app.amount t > 0 then (fun j => if j = app.target t then m j - app.amount t else m j) else m

/-- order の順に 1 つずつ実行した後の値 -/
def serialRun {T : Type} (app : App T) (v : Key → Int) (order : List T) : Key → Int :=
  order.foldl (serialStep app) v

/-- 状態 s は直列化可能: 確定したトランザクションを、ある順に 1 つずつ実行したのと同じ -/
def Serializable {T : Type} (app : App T) (v : Key → Int) (s : State T) : Prop :=
  ∃ order : List T,
    order.Nodup ∧
    (∀ t, t ∈ order ↔ (s.txs t).st = .committed) ∧
    (∀ (i : Nat) (h : i < order.length), (s.txs order[i]).snap = serialRun app v (order.take i)) ∧
    s.store = serialRun app v order

theorem serialRun_append_one {T : Type} (app : App T) (v : Key → Int) (order : List T) (t : T) :
    serialRun app v (order ++ [t]) = serialStep app (serialRun app v order) t := by
  simp [serialRun, List.foldl_append]

/-- 列に足すトランザクションは、まだ確定していない（だから列に無い） -/
theorem not_mem_of_not_committed {T : Type} {order : List T} {s : State T} {t : T}
    (hmem : ∀ u, u ∈ order ↔ (s.txs u).st = .committed) (h : (s.txs t).st ≠ .committed) :
    t ∉ order := fun ht => h ((hmem t).1 ht)

/-- 列の中のトランザクションは、確定していないトランザクション t とは別 -/
theorem ne_of_mem_order {T : Type} {order : List T} {s : State T} {t : T}
    (hmem : ∀ u, u ∈ order ↔ (s.txs u).st = .committed) (h : (s.txs t).st ≠ .committed)
    (i : Nat) (hi : i < order.length) : order[i] ≠ t := by
  intro e
  exact not_mem_of_not_committed hmem h (e ▸ List.getElem_mem hi)

/-- 確定していない t の状態だけを書き換えても、直列化可能のままで、同じ順が使える -/
theorem serializable_upd_uncommitted {T : Type} [DecidableEq T] (app : App T) (v : Key → Int)
    (s : State T) (t : T) (x : Tx) (h : (s.txs t).st ≠ .committed) (hx : x.st ≠ .committed)
    (order : List T) (hnd : order.Nodup)
    (hmem : ∀ u, u ∈ order ↔ (s.txs u).st = .committed)
    (hsnap : ∀ (i : Nat) (hi : i < order.length), (s.txs order[i]).snap = serialRun app v (order.take i))
    (hst : s.store = serialRun app v order) :
    Serializable app v { s with txs := upd s.txs t x } := by
  refine ⟨order, hnd, ?_, ?_, hst⟩
  · intro u
    by_cases hut : u = t
    · subst hut
      simp only [upd_self]
      exact ⟨fun hu => absurd ((hmem u).1 hu) h, fun hc => absurd hc hx⟩
    · simp only [upd_other _ _ _ _ hut]
      exact hmem u
  · intro i hi
    simp only [upd_other _ _ _ _ (ne_of_mem_order hmem h i hi)]
    exact hsnap i hi

/-- 確定するトランザクション t を列の後ろに足す。t の写しが今の確定した値と同じなら、直列化可能のまま -/
theorem serializable_commit {T : Type} [DecidableEq T] (app : App T) (v : Key → Int)
    (s : State T) (t : T) (store' : Key → Int)
    (h : (s.txs t).st = .active)
    (hsnapt : (s.txs t).snap = s.store)
    (hstore' : store' = serialStep app s.store t)
    (order : List T) (hnd : order.Nodup)
    (hmem : ∀ u, u ∈ order ↔ (s.txs u).st = .committed)
    (hsnap : ∀ (i : Nat) (hi : i < order.length), (s.txs order[i]).snap = serialRun app v (order.take i))
    (hst : s.store = serialRun app v order) :
    ∃ order' : List T,
      order'.Nodup ∧
      (∀ u, u ∈ order' ↔ (upd s.txs t { s.txs t with st := .committed } u).st = .committed) ∧
      (∀ (i : Nat) (hi : i < order'.length),
        (upd s.txs t { s.txs t with st := .committed } order'[i]).snap = serialRun app v (order'.take i)) ∧
      store' = serialRun app v order' := by
  have hnc : (s.txs t).st ≠ .committed := by rw [h]; decide
  have htn : t ∉ order := not_mem_of_not_committed hmem hnc
  refine ⟨order ++ [t], ?_, ?_, ?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨hnd, List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩, ?_⟩
    intro a ha b hb e
    simp at hb
    subst hb; subst e
    exact htn ha
  · intro u
    by_cases hut : u = t
    · subst hut
      simp [upd_self]
    · simp only [upd_other _ _ _ _ hut, List.mem_append, List.mem_singleton, hut, or_false]
      exact hmem u
  · intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hlt : i < order.length
    · rw [List.getElem_append_left hlt, List.take_append_of_le_length (Nat.le_of_lt hlt),
        upd_other _ _ _ _ (ne_of_mem_order hmem hnc i hlt)]
      exact hsnap i hlt
    · have hi' : i = order.length := by omega
      subst hi'
      rw [List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero, upd_self, List.take_append_of_le_length (Nat.le_refl _),
        List.take_length]
      rw [hsnapt, hst]
  · rw [serialRun_append_one, ← hst, hstore']

/-- 読んだ値を全部、確定のときに調べる検査なら、到達できる全部の状態が直列化可能（順は確定した順） -/
theorem serializable_reach {T : Type} [DecidableEq T] (p : Policy) (app : App T) (v : Key → Int)
    (hfull : ∀ t k, checkSet p app t k = true)
    {s : State T} (hr : Reach p app v s) : Serializable app v s := by
  induction hr with
  | init =>
    refine ⟨[], List.nodup_nil, ?_, ?_, rfl⟩
    · intro u; simp [initState]
    · intro i hi; simp at hi
  | @step s s' hr' hstep ih =>
    obtain ⟨order, hnd, hmem, hsnap, hst⟩ := ih
    have hinv := inv_reach p app v hr'
    cases hstep with
    | begin t h =>
      exact serializable_upd_uncommitted app v s t _ (by rw [h]; decide) (by simp)
        order hnd hmem hsnap hst
    | abort t h hc =>
      exact serializable_upd_uncommitted app v s t _ (by rw [h]; decide) (by simp)
        order hnd hmem hsnap hst
    | refuse t h hc hw =>
      -- 全部の値を調べたので、写しは今の確定した値と同じ
      have hsnapt : (s.txs t).snap = s.store :=
        funext fun k => (hinv.2 t h).2 k (hc k (hfull t k))
      exact serializable_commit app v s t s.store h hsnapt
        (by rw [hsnapt] at hw; unfold serialStep; rw [ite_eq_right hw]) order hnd hmem hsnap hst
    | write t h hc hw =>
      have hsnapt : (s.txs t).snap = s.store :=
        funext fun k => (hinv.2 t h).2 k (hc k (hfull t k))
      refine serializable_commit app v s t _ h hsnapt ?_ order hnd hmem hsnap hst
      rw [hsnapt] at hw ⊢
      unfold serialStep
      rw [ite_eq_left hw]
      funext j
      by_cases hj : j = app.target t
      · simp [hj]
      · by_cases hwj : writeSet p app t j = true <;> simp [hj, hwj]

/-- ser: 読んだ x と y の両方を確定のときに調べる。到達できる全部の状態が直列化可能 -/
theorem ser_serializable {T : Type} [DecidableEq T] (app : App T) (v : Key → Int)
    {s : State T} (hr : Reach .ser app v s) : Serializable app v s :=
  serializable_reach .ser app v (fun _ _ => rfl) hr

/-- promote: 読みを書き込みに格上げした SI。到達できる全部の状態が直列化可能 -/
theorem promote_serializable {T : Type} [DecidableEq T] (app : App T) (v : Key → Int)
    {s : State T} (hr : Reach .promote app v s) : Serializable app v s :=
  serializable_reach .promote app v (fun _ _ => rfl) hr

/-! ## SI は直列化可能でない -/

/-- 1 つずつ実行すれば、x + y > 0 は保たれる（各歩が今の値で確かめるので） -/
theorem serialRun_pos {T : Type} (app : App T) (order : List T) :
    ∀ (v : Key → Int), sum v > 0 → sum (serialRun app v order) > 0 := by
  induction order with
  | nil => intro v hv; exact hv
  | cons t ts ih =>
    intro v hv
    show sum (List.foldl (serialStep app) (serialStep app v t) ts) > 0
    apply ih
    unfold serialStep
    by_cases hw : sum v - app.amount t > 0
    · rw [ite_eq_left hw, sum_sub]
      exact hw
    · rw [ite_eq_right hw]
      exact hv

/-- SI: H5 の 4 歩で着く状態（x + y = -80）は、どの順に 1 つずつ実行したのとも同じにならない -/
theorem si_not_serializable :
    ∃ s : State H5Tx, Reach .si h5 v50 s ∧ ¬ Serializable h5 v50 s := by
  obtain ⟨s, hr, hsum⟩ := si_write_skew
  refine ⟨s, hr, ?_⟩
  rintro ⟨order, -, -, -, hst⟩
  have hpos := serialRun_pos h5 order v50 (by decide)
  rw [← hst, hsum] at hpos
  exact absurd hpos (by decide)

/-- 確かめ: 直列化可能は、それだけで x + y > 0 を出す（ser_safe の別の証明になる） -/
theorem ser_safe' {T : Type} [DecidableEq T] (app : App T) (v : Key → Int) (hv : sum v > 0)
    {s : State T} (hr : Reach .ser app v s) : sum s.store > 0 := by
  obtain ⟨order, -, -, -, hst⟩ := ser_serializable app v hr
  rw [hst]
  exact serialRun_pos app order v hv

#print axioms ser_serializable
#print axioms promote_serializable
#print axioms si_not_serializable
#print axioms ser_safe'
