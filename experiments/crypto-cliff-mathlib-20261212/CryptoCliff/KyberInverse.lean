/-
候補 B の段 5 の続き: ML-KEM（FIPS 203）の NTT⁻¹（Algorithm 10）と、NTT が全単射であること。

`KyberNtt.lean` で示したのは「NTT の成分ごとに掛け算が BaseCaseMultiply になる」ことまで。
ここで示すのは:
- `intt_ntt`・`ntt_intt`: Algorithm 10 を書き写した `intt` は、Algorithm 9 の `ntt` の左右の逆（0..255 の位置で）
- `nttEquiv`: 長さ 256 の配列の上で NTT は全単射
- `eq_4_9`: 式 (4.9) f ×_{R_q} g = NTT⁻¹(NTT(f) ×_{T_q} NTT(g)) を、係数の配列についてそのまま
- `rqEquiv`: 式 (4.11) の環の同型 Z_q[X]/(X^256+1) ≃ ⨁ Z_q[X]/(X^2 − γ_i)
-/
import CryptoCliff.KyberNtt

open Polynomial QuadraticAlgebra

section General
variable {R : Type*} [CommRing R]

/-- Algorithm 10 の 1 段（len = L）。`layer` と同じく、各位置の新しい値を古い値から決める関数として書いた。
前半 f[j] ← f[j] + f[j+len]、後半 f[j+len] ← zeta·(f[j+len] − f[j])（右辺は古い値）。 -/
def invLayer (z : ℕ → R) (L : ℕ) (f : ℕ → R) (j : ℕ) : R :=
  if j % (2 * L) < L then f j + f (j + L)
  else z (j / (2 * L)) * (f j - f (j - L))

theorem decomp (L j : ℕ) (hL : 0 < L) : ∃ p r, r < 2 * L ∧ j = 2 * p * L + r :=
  ⟨j / (2 * L), j % (2 * L), Nat.mod_lt _ (by omega), by
    have := Nat.div_add_mod j (2 * L); linarith⟩

/-- Algorithm 10 の 1 段は、同じブロックの zeta の積が −1 なら、Algorithm 9 の 1 段を 2 倍を除いて戻す。 -/
theorem invLayer_layer (z z' : ℕ → R) (L : ℕ) (hL : 0 < L) (f : ℕ → R) (j : ℕ)
    (hz : z' (j / (2 * L)) * z (j / (2 * L)) = -1) :
    invLayer z' L (layer z L f) j = 2 * f j := by
  obtain ⟨p, r, hr, rfl⟩ := decomp L j hL
  obtain ⟨h1, h2⟩ := idx p L r hr
  rw [h2] at hz
  by_cases hlo : r < L
  · obtain ⟨h3, h4⟩ := idx p L (r + L) (by omega)
    have e1 : 2 * p * L + r + L = 2 * p * L + (r + L) := by ring
    have e2 : 2 * p * L + (r + L) - L = 2 * p * L + r := by omega
    have hn : ¬ (r + L < L) := by omega
    simp only [invLayer, layer, e1, e2, h1, h2, h3, h4, hlo, hn, ↓reduceIte]
    ring
  · obtain ⟨h3, h4⟩ := idx p L (r - L) (by omega)
    have e1 : 2 * p * L + r - L = 2 * p * L + (r - L) := by omega
    have e2 : 2 * p * L + (r - L) + L = 2 * p * L + r := by omega
    have hl : r - L < L := by omega
    simp only [invLayer, layer, e1, e2, h1, h2, h3, h4, hlo, hl, ↓reduceIte]
    linear_combination (-2 * f (2 * p * L + r)) * hz

/-- 逆の順: Algorithm 9 の 1 段は、Algorithm 10 の 1 段を 2 倍を除いて戻す。 -/
theorem layer_invLayer (z z' : ℕ → R) (L : ℕ) (hL : 0 < L) (f : ℕ → R) (j : ℕ)
    (hz : z' (j / (2 * L)) * z (j / (2 * L)) = -1) :
    layer z L (invLayer z' L f) j = 2 * f j := by
  obtain ⟨p, r, hr, rfl⟩ := decomp L j hL
  obtain ⟨h1, h2⟩ := idx p L r hr
  rw [h2] at hz
  by_cases hlo : r < L
  · obtain ⟨h3, h4⟩ := idx p L (r + L) (by omega)
    have e1 : 2 * p * L + r + L = 2 * p * L + (r + L) := by ring
    have e2 : 2 * p * L + (r + L) - L = 2 * p * L + r := by omega
    have hn : ¬ (r + L < L) := by omega
    simp only [invLayer, layer, e1, e2, h1, h2, h3, h4, hlo, hn, ↓reduceIte]
    linear_combination (f (2 * p * L + (r + L)) - f (2 * p * L + r)) * hz
  · obtain ⟨h3, h4⟩ := idx p L (r - L) (by omega)
    have e1 : 2 * p * L + r - L = 2 * p * L + (r - L) := by omega
    have e2 : 2 * p * L + (r - L) + L = 2 * p * L + r := by omega
    have hl : r - L < L := by omega
    simp only [invLayer, layer, e1, e2, h1, h2, h3, hlo, hl, ↓reduceIte]
    linear_combination (f (2 * p * L + (r - L)) - f (2 * p * L + r)) * hz

theorem layer_smul (z : ℕ → R) (L : ℕ) (c : R) (f : ℕ → R) :
    layer z L (fun j => c * f j) = fun j => c * layer z L f j := by
  funext j; unfold layer; split_ifs <;> ring

theorem invLayer_smul (z : ℕ → R) (L : ℕ) (c : R) (f : ℕ → R) :
    invLayer z L (fun j => c * f j) = fun j => c * invLayer z L f j := by
  funext j; unfold invLayer; split_ifs <;> ring

end General

/-! ## 添字: 256 未満の位置は 256 未満の位置だけを読む -/

/-- 位置 0..255 で値が一致する。 -/
def Agree (f g : ℕ → Zq) : Prop := ∀ j < 256, f j = g j

theorem pos_L (k : ℕ) (hk : k < 7) : 0 < 128 / 2 ^ k := by interval_cases k <;> decide

theorem stays (k : ℕ) (hk : k < 7) (j : ℕ) (hj : j < 256) :
    (j % (2 * (128 / 2 ^ k)) < 128 / 2 ^ k → j + 128 / 2 ^ k < 256) ∧ j / (2 * (128 / 2 ^ k)) < 2 ^ k := by
  interval_cases k <;> norm_num <;> omega

theorem layer_congr (z : ℕ → Zq) (k : ℕ) (hk : k < 7) (f g : ℕ → Zq) (h : Agree f g) :
    Agree (layer z (128 / 2 ^ k) f) (layer z (128 / 2 ^ k) g) := by
  intro j hj
  have := (stays k hk j hj).1
  unfold layer; split_ifs with c
  · rw [h j hj, h _ (this c)]
  · rw [h j hj, h _ (lt_of_le_of_lt (Nat.sub_le _ _) hj)]

theorem invLayer_congr (z : ℕ → Zq) (k : ℕ) (hk : k < 7) (f g : ℕ → Zq) (h : Agree f g) :
    Agree (invLayer z (128 / 2 ^ k) f) (invLayer z (128 / 2 ^ k) g) := by
  intro j hj
  have := (stays k hk j hj).1
  unfold invLayer; split_ifs with c
  · rw [h j hj, h _ (this c)]
  · rw [h j hj, h _ (lt_of_le_of_lt (Nat.sub_le _ _) hj)]

/-! ## Algorithm 10 -/

/-- Algorithm 10 で k 段目（len = 128/2^k、k = 6, 5, …, 0 の順に回る）のブロック p が使う zeta。
Algorithm 10 の i は 127 から 1 つずつ減るので、len = 128/2^k のブロック p では 2^(k+1) − 1 − p。 -/
def zsInv (k p : ℕ) : Zq := ζ ^ br7 (2 ^ (k + 1) - 1 - p)

/-- 同じブロックで Algorithm 9 と 10 が使う zeta の積は −1（127 個の計算）。 -/
theorem zs_inv : ∀ k < 7, ∀ p < 2 ^ k, zsInv k p * zs k p = -1 := by decide +kernel

theorem inv128 : (3303 : Zq) * 2 ^ 7 = 1 := by decide

/-- Algorithm 10 の、k 段目から 0 段目まで（len = 128/2^(k−1), …, 128）。 -/
def invUpto : ℕ → (ℕ → Zq) → (ℕ → Zq)
  | 0, g => g
  | k + 1, g => invUpto k (invLayer (zsInv k) (128 / 2 ^ k) g)

/-- Algorithm 10 NTT⁻¹（7 段、len = 2, 4, …, 128、最後に 3303 = 128⁻¹ を掛ける）。 -/
def intt (g : ℕ → Zq) (j : ℕ) : Zq := 3303 * invUpto 7 g j

theorem nttUpto_smul (c : Zq) : ∀ k (f : ℕ → Zq), nttUpto k (fun j => c * f j) = fun j => c * nttUpto k f j
  | 0, _ => rfl
  | k + 1, f => by simp only [nttUpto, nttUpto_smul c k f, layer_smul]

theorem invUpto_smul (c : Zq) : ∀ k (f : ℕ → Zq), invUpto k (fun j => c * f j) = fun j => c * invUpto k f j
  | 0, _ => rfl
  | k + 1, f => by simp only [invUpto, invLayer_smul, invUpto_smul c k]

theorem nttUpto_congr : ∀ k ≤ 7, ∀ f g : ℕ → Zq, Agree f g → Agree (nttUpto k f) (nttUpto k g)
  | 0, _, _, _, h => h
  | k + 1, hk, f, g, h => layer_congr _ k (by omega) _ _ (nttUpto_congr k (by omega) f g h)

theorem invUpto_congr : ∀ k ≤ 7, ∀ f g : ℕ → Zq, Agree f g → Agree (invUpto k f) (invUpto k g)
  | 0, _, _, _, h => h
  | k + 1, hk, f, g, h => invUpto_congr k (by omega) _ _ (invLayer_congr _ k (by omega) f g h)

theorem inv_after (k : ℕ) (hk : k < 7) (f : ℕ → Zq) :
    Agree (invLayer (zsInv k) (128 / 2 ^ k) (layer (zs k) (128 / 2 ^ k) f)) (fun j => 2 * f j) :=
  fun j hj => invLayer_layer _ _ _ (pos_L k hk) f j (zs_inv k hk _ (stays k hk j hj).2)

theorem after_inv (k : ℕ) (hk : k < 7) (f : ℕ → Zq) :
    Agree (layer (zs k) (128 / 2 ^ k) (invLayer (zsInv k) (128 / 2 ^ k) f)) (fun j => 2 * f j) :=
  fun j hj => layer_invLayer _ _ _ (pos_L k hk) f j (zs_inv k hk _ (stays k hk j hj).2)

theorem invUpto_nttUpto : ∀ k ≤ 7, ∀ f : ℕ → Zq, Agree (invUpto k (nttUpto k f)) (fun j => 2 ^ k * f j)
  | 0, _, f => fun j _ => by simp [invUpto, nttUpto]
  | k + 1, hk, f => fun j hj => by
    simp only [invUpto, nttUpto]
    rw [invUpto_congr k (by omega) _ _ (inv_after k (by omega) _) j hj, invUpto_smul]
    dsimp only
    rw [invUpto_nttUpto k (by omega) f j hj]
    ring

theorem nttUpto_invUpto : ∀ k ≤ 7, ∀ g : ℕ → Zq, Agree (nttUpto k (invUpto k g)) (fun j => 2 ^ k * g j)
  | 0, _, g => fun j _ => by simp [invUpto, nttUpto]
  | k + 1, hk, g => fun j hj => by
    simp only [invUpto, nttUpto]
    rw [layer_congr _ k (by omega) _ _ (nttUpto_invUpto k (by omega) _) j hj, layer_smul]
    dsimp only
    rw [after_inv k (by omega) g j hj]
    ring

/-- Algorithm 10 は Algorithm 9 を戻す: 0..255 の位置で NTT⁻¹(NTT(f)) = f。 -/
theorem intt_ntt (f : ℕ → Zq) : Agree (intt (ntt f)) f := fun j hj => by
  rw [intt, ntt, invUpto_nttUpto 7 le_rfl f j hj, ← mul_assoc, inv128, one_mul]

/-- Algorithm 9 は Algorithm 10 を戻す: 0..255 の位置で NTT(NTT⁻¹(g)) = g。 -/
theorem ntt_intt (g : ℕ → Zq) : Agree (ntt (intt g)) g := fun j hj => by
  show nttUpto 7 (fun j => (3303 : Zq) * invUpto 7 g j) j = g j
  rw [nttUpto_smul]; dsimp only; rw [nttUpto_invUpto 7 le_rfl g j hj, ← mul_assoc, inv128, one_mul]

theorem ntt_congr (f g : ℕ → Zq) (h : Agree f g) : Agree (ntt f) (ntt g) := nttUpto_congr 7 le_rfl f g h

theorem intt_congr (f g : ℕ → Zq) (h : Agree f g) : Agree (intt f) (intt g) := fun j hj => by
  unfold intt; rw [invUpto_congr 7 le_rfl f g h j hj]

/-! ## 全単射 -/

/-- 長さ 256 の配列を ℕ 上の関数に（256 以上は 0）。 -/
def ext (f : Fin 256 → Zq) (n : ℕ) : Zq := if h : n < 256 then f ⟨n, h⟩ else 0

theorem ext_agree (f : ℕ → Zq) : Agree (ext (fun j : Fin 256 => f j)) f := fun j hj => by simp [ext, hj]

/-- NTT は長さ 256 の配列の上の全単射で、逆は Algorithm 10。 -/
def nttEquiv : (Fin 256 → Zq) ≃ (Fin 256 → Zq) where
  toFun f j := ntt (ext f) j
  invFun g j := intt (ext g) j
  left_inv f := funext fun j => by
    show intt (ext fun j => ntt (ext f) j) j = f j
    rw [intt_congr _ _ (ext_agree _) j j.2, intt_ntt _ j j.2]; simp [ext]
  right_inv g := funext fun j => by
    show ntt (ext fun j => intt (ext g) j) j = g j
    rw [ntt_congr _ _ (ext_agree _) j j.2, ntt_intt _ j j.2]; simp [ext]

theorem ntt_bijective : Function.Bijective nttEquiv := nttEquiv.bijective

/-! ## 式 (4.9) をそのまま -/

/-- Algorithm 11 MultiplyNTTs: 成分 b ごとに BaseCaseMultiply を γ_b で。 -/
def multiplyNTTs (fh gh : ℕ → Zq) (j : ℕ) : Zq :=
  let r := baseCaseMultiply (fh (2 * (j / 2))) (fh (2 * (j / 2) + 1)) (gh (2 * (j / 2)))
    (gh (2 * (j / 2) + 1)) (γ (j / 2))
  if j % 2 = 0 then r.1 else r.2

/-- 式 (4.9): 次数 256 未満の f, g について、X^256 + 1 を法とする積の係数は
NTT⁻¹(MultiplyNTTs(NTT(f), NTT(g)))（Algorithm 9・10・11 を書き写した関数で）。 -/
theorem eq_4_9 (F G : Zq[X]) (hF : F.natDegree < 256) (hG : G.natDegree < 256) :
    Agree ((F * G) %ₘ (X ^ 256 + 1)).coeff (intt (multiplyNTTs (ntt F.coeff) (ntt G.coeff))) := by
  intro j hj
  rw [← intt_ntt ((F * G) %ₘ (X ^ 256 + 1)).coeff j hj]
  refine intt_congr _ _ (fun i hi => ?_) j hj
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' i
  · have hm := ntt_mul F G hF hG m (by omega)
    have d1 : 2 * m / 2 = m := by omega
    have d2 : 2 * m % 2 = 0 := by omega
    simp only [multiplyNTTs, d1, d2, ↓reduceIte]; rw [← hm]
  · have hm := ntt_mul F G hF hG m (by omega)
    have d1 : (2 * m + 1) / 2 = m := by omega
    have d2 : (2 * m + 1) % 2 = 1 := by omega
    simp only [multiplyNTTs, d1, d2, one_ne_zero, ↓reduceIte]; rw [← hm]

/-! ## 式 (4.11): 環の同型 R_q ≃ T_q -/

abbrev Rq := Zq[X] ⧸ Ideal.span {(X ^ 256 + 1 : Zq[X])}

/-- T_q: 128 個の Z_q[X]/(X^2 − γ_i)。各成分は ω^2 = γ_i の環。 -/
abbrev Tq := ∀ i : Fin 128, QuadraticAlgebra Zq (γ i) 0

theorem omega_256 (i : ℕ) (hi : i < 128) : (ω : QuadraticAlgebra Zq (γ i) 0) ^ 256 = -1 := by
  rw [show 256 = 2 * 128 by norm_num, pow_mul, omega_sq, ← map_pow, γ_pow i hi, map_neg, map_one]

/-- 多項式 F を、各 i で ω_i を代入した値の組に送る。 -/
noncomputable def evAll : Zq[X] →ₐ[Zq] Tq := AlgHom.pi fun i => aeval (ω : QuadraticAlgebra Zq (γ i) 0)

/-- 式 (4.12): F mod (X^256+1) を 128 個の X^2 − γ_i で割った余りの組に送る写像。 -/
noncomputable def toTq : Rq →ₐ[Zq] Tq :=
  Ideal.Quotient.liftₐ _ evAll fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    funext i
    simp [evAll, omega_256 i i.2]

theorem toTq_mk (F : Zq[X]) (i : Fin 128) :
    toTq (Ideal.Quotient.mk _ F) i = aeval (ω : QuadraticAlgebra Zq (γ i) 0) F := rfl

theorem natDegree_mod (F : Zq[X]) : (F %ₘ (X ^ 256 + 1)).natDegree < 256 := by
  have := natDegree_modByMonic_lt F monic_q (by
    intro h; have := congrArg natDegree h; rw [natDegree_q, natDegree_one] at this; omega)
  rwa [natDegree_q] at this

/-- toTq の第 i 成分は、Algorithm 9 の出力の 2i・2i+1 番目。 -/
theorem toTq_ntt (F : Zq[X]) (i : Fin 128) :
    toTq (Ideal.Quotient.mk _ F) i =
      ⟨ntt (F %ₘ (X ^ 256 + 1)).coeff (2 * i), ntt (F %ₘ (X ^ 256 + 1)).coeff (2 * i + 1)⟩ := by
  rw [toTq_mk, ntt_component _ i i.2, ev_coeff _ (natDegree_mod F), aeval_mod F _ (omega_256 i i.2)]

theorem toTq_injective : Function.Injective toTq := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective x
  set H := F %ₘ (X ^ 256 + 1)
  have hz : Agree (ntt H.coeff) (fun _ => 0) := fun j hj => by
    have := congrArg (fun t => t ⟨j / 2, by omega⟩) hx
    simp only [toTq_ntt, Pi.zero_apply] at this
    rcases Nat.mod_two_eq_zero_or_one j with h | h
    · have := congrArg re this; simp only [re_zero] at this
      rwa [show 2 * (j / 2) = j by omega] at this
    · have := congrArg im this; simp only [im_zero] at this
      rwa [show 2 * (j / 2) + 1 = j by omega] at this
  have hH : H = 0 := by
    ext j
    by_cases hj : j < 256
    · rw [← intt_ntt H.coeff j hj, intt_congr _ _ hz j hj, intt]
      have := invUpto_smul (0 : Zq) 7 (fun _ => 0)
      simp only [zero_mul] at this
      simp [this]
    · have h' : H.natDegree < 256 := natDegree_mod F
      exact coeff_eq_zero_of_natDegree_lt (by omega)
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact (modByMonic_eq_zero_iff_dvd monic_q).mp hH

/-- 配列 f の 0..255 番目を係数とする多項式。 -/
noncomputable def poly (f : ℕ → Zq) : Zq[X] := ∑ j ∈ Finset.range 256, C (f j) * X ^ j

theorem poly_mod (f : ℕ → Zq) : Agree (poly f %ₘ (X ^ 256 + 1)).coeff f := fun j hj => by
  have hd : (poly f).natDegree < 256 := by
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := 255) fun i hi => ?_) (by norm_num)
    have := Finset.mem_range.mp hi
    exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  rw [(modByMonic_eq_self_iff monic_q).mpr (degree_lt_degree (by rw [natDegree_q]; exact hd)), poly,
    finsetSum_coeff]
  simp [hj]

theorem tq_at (t : Tq) (k : ℕ) (hk : k < 128) (i : Fin 128) (h : k = i) :
    (t ⟨k, hk⟩).re = (t i).re ∧ (t ⟨k, hk⟩).im = (t i).im := by
  subst h; exact ⟨rfl, rfl⟩

theorem toTq_surjective : Function.Surjective toTq := by
  intro t
  let g : ℕ → Zq := fun j => if h : j < 256 then
    (if j % 2 = 0 then (t ⟨j / 2, by omega⟩).re else (t ⟨j / 2, by omega⟩).im) else 0
  refine ⟨Ideal.Quotient.mk _ (poly (intt g)), funext fun i => ?_⟩
  have hn : Agree (ntt (poly (intt g) %ₘ (X ^ 256 + 1)).coeff) g := fun j hj => by
    rw [ntt_congr _ _ (poly_mod _) j hj, ntt_intt g j hj]
  rw [toTq_ntt, hn _ (by omega), hn _ (by omega)]
  ext <;> simp [g, show (2 * i.val) < 256 by omega, show (2 * i.val + 1) < 256 by omega,
    Nat.mul_mod_right, Nat.add_mod]
  · exact (tq_at t _ _ i (by omega)).1
  · exact (tq_at t _ _ i (by omega)).2

/-- 式 (4.11): R_q = Z_q[X]/(X^256+1) は T_q = ⨁ Z_q[X]/(X^2 − γ_i) と、環として（Z_q 代数として）同型。
写像は各成分への剰余で、その値は Algorithm 9 の出力（`toTq_ntt`）。 -/
noncomputable def rqEquiv : Rq ≃ₐ[Zq] Tq := AlgEquiv.ofBijective toTq ⟨toTq_injective, toTq_surjective⟩

#print axioms intt_ntt
#print axioms eq_4_9
#print axioms rqEquiv
