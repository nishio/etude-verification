/-
候補 B の段 5: ML-KEM（FIPS 203）の NTT で掛け算ができること。

FIPS 203 の §4.3（p.24–27）の主張は「NTT は R_q = Z_q[X]/(X^256+1) から 128 個の Z_q[X]/(X^2−γ_i) の
直和 T_q への同型で、f ×_{R_q} g = NTT⁻¹(NTT(f) ×_{T_q} NTT(g))」（式 (4.9)）。
ここで示すのはその成分ごとの形: Algorithm 9（NTT）を書き写した関数 `ntt` について、
X^256+1 を法とする積 h の NTT の第 i 成分は、f と g の NTT の第 i 成分を Algorithm 12
（BaseCaseMultiply）に渡した結果に等しい（`ntt_mul`）。逆変換（Algorithm 10）と、NTT が全単射で
あること（式 (4.10) の分解と中国剰余定理）は扱っていない。

X^2 − γ を法とする 1 次の剰余 c0 + c1 X は、Mathlib の `QuadraticAlgebra R γ 0`（ω^2 = γ）の元 ⟨c0, c1⟩
として持つ。
-/
import Mathlib

open Polynomial QuadraticAlgebra

section General
variable {R : Type*} [CommRing R]

/-- Algorithm 12 BaseCaseMultiply（FIPS 203 p.27）。 -/
def baseCaseMultiply (a0 a1 b0 b1 γ : R) : R × R := (a0 * b0 + a1 * b1 * γ, a0 * b1 + a1 * b0)

/-- BaseCaseMultiply は、ω^2 = γ の環での掛け算と同じ式（FIPS 203 (4.14)）。 -/
theorem baseCase_eq_mul (a0 a1 b0 b1 γ : R) :
    (⟨a0, a1⟩ * ⟨b0, b1⟩ : QuadraticAlgebra R γ 0) =
      ⟨(baseCaseMultiply a0 a1 b0 b1 γ).1, (baseCaseMultiply a0 a1 b0 b1 γ).2⟩ := by
  ext <;> simp [baseCaseMultiply]; ring

variable {S : Type*} [CommRing S] [Algebra R S]

/-- 配列 f の s 番目から L 個を係数とする多項式を x で評価した値。 -/
def ev (f : ℕ → R) (s L : ℕ) (x : S) : S := ∑ j ∈ Finset.range L, algebraMap R S (f (s + j)) * x ^ j

/-- Algorithm 9 の 1 段（len = L）。j を含む 2L 個のブロックの番号 j / (2L) で zeta を選ぶ。
in place の 2 重ループを、各位置の新しい値を古い値から決める関数として書いた。 -/
def layer (z : ℕ → R) (L : ℕ) (f : ℕ → R) (j : ℕ) : R :=
  if j % (2 * L) < L then f j + z (j / (2 * L)) * f (j + L)
  else f (j - L) - z (j / (2 * L)) * f j

theorem idx (p L j : ℕ) (hj : j < 2 * L) : (2 * p * L + j) % (2 * L) = j ∧ (2 * p * L + j) / (2 * L) = p := by
  have h : 2 * p * L + j = 2 * L * p + j := by ring
  rw [h, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega), Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]
  simp

/-- バタフライ演算の前半: x^L = z なら、前半の L 個を評価した値は、もとの 2L 個を評価した値に等しい。 -/
theorem butterfly_lo (z : ℕ → R) (L p : ℕ) (f : ℕ → R) (x : S) (hx : x ^ L = algebraMap R S (z p)) :
    ev (layer z L f) (2 * p * L) L x = ev f (2 * p * L) (2 * L) x := by
  unfold ev
  rw [two_mul L, Finset.sum_range_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj := Finset.mem_range.mp hj
  obtain ⟨h1, h2⟩ := idx p L j (by omega)
  simp only [layer, h1, hj, ↓reduceIte, h2]
  rw [pow_add, hx]
  simp only [map_add, map_mul]
  rw [show 2 * p * L + (L + j) = 2 * p * L + j + L by ring]
  ring

/-- バタフライ演算の後半: x^L = −z なら、後半の L 個を評価した値は、もとの 2L 個を評価した値に等しい。 -/
theorem butterfly_hi (z : ℕ → R) (L p : ℕ) (f : ℕ → R) (x : S) (hx : x ^ L = - algebraMap R S (z p)) :
    ev (layer z L f) ((2 * p + 1) * L) L x = ev f (2 * p * L) (2 * L) x := by
  unfold ev
  rw [two_mul L, Finset.sum_range_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj := Finset.mem_range.mp hj
  obtain ⟨h1, h2⟩ := idx p L (L + j) (by omega)
  have e : (2 * p + 1) * L + j = 2 * p * L + (L + j) := by ring
  have hn : ¬ (L + j < L) := by omega
  rw [e]
  simp only [layer, h1, hn, ↓reduceIte, h2]
  rw [pow_add, hx]
  simp only [map_sub, map_mul]
  rw [show 2 * p * L + (L + j) - L = 2 * p * L + j by omega]
  ring

end General

/-! ## ML-KEM の定数（FIPS 203 §4.3）-/

abbrev Zq := ZMod 3329

instance : Fact (1 < 3329) := ⟨by norm_num⟩

/-- BitRev7（FIPS 203 p.11）: 7 ビットの i = r0 + 2r1 + ⋯ + 64r6 を r6 + 2r5 + ⋯ + 64r0 に。 -/
def br7 (i : ℕ) : ℕ := (List.range 7).foldl (fun acc t => acc * 2 + i / 2 ^ t % 2) 0

def ζ : Zq := 17

/-- 付録 A（FIPS 203 p.44）の表 ζ^BitRev7(i) mod q, i = 0..127（PDF から写した）。 -/
def tableA : List ℕ := [1, 1729, 2580, 3289, 2642, 630, 1897, 848, 1062, 1919, 193, 797, 2786, 3260, 569, 1746, 296, 2447, 1339, 1476, 3046, 56, 2240, 1333, 1426, 2094, 535, 2882, 2393, 2879, 1974, 821, 289, 331, 3253, 1756, 1197, 2304, 2277, 2055, 650, 1977, 2513, 632, 2865, 33, 1320, 1915, 2319, 1435, 807, 452, 1438, 2868, 1534, 2402, 2647, 2617, 1481, 648, 2474, 3110, 1227, 910, 17, 2761, 583, 2649, 1637, 723, 2288, 1100, 1409, 2662, 3281, 233, 756, 2156, 3015, 3050, 1703, 1651, 2789, 1789, 1847, 952, 1461, 2687, 939, 2308, 2437, 2388, 733, 2337, 268, 641, 1584, 2298, 2037, 3220, 375, 2549, 2090, 1645, 1063, 319, 2773, 757, 2099, 561, 2466, 2594, 2804, 1092, 403, 1026, 1143, 2150, 2775, 886, 1722, 1212, 1874, 1029, 2110, 2935, 885, 2154]

/-- 書き写した br7 と ζ が付録 A の表と一致する。 -/
theorem tableA_ok : ∀ i < 128, ζ ^ br7 i = ((tableA.getD i 0 : ℕ) : Zq) := by decide +kernel

/-- k 段目（k = 0..6、len = 128 / 2^k）のブロック p で使う zeta。Algorithm 9 の i は 2^k + p。 -/
def zs (k p : ℕ) : Zq := ζ ^ br7 (2 ^ k + p)

/-- Algorithm 9 NTT の、最初の k 段。 -/
def nttUpto : ℕ → (ℕ → Zq) → (ℕ → Zq)
  | 0, f => f
  | k + 1, f => layer (zs k) (128 / 2 ^ k) (nttUpto k f)

/-- Algorithm 9 NTT（7 段、len = 128, 64, …, 2）。 -/
def ntt (f : ℕ → Zq) : ℕ → Zq := nttUpto 7 f

/-- X^2 − γ_i の γ_i = ζ^(2 BitRev7(i) + 1)（式 (4.10)〜(4.12)）。 -/
def γ (i : ℕ) : Zq := ζ ^ (2 * br7 i + 1)

/-- k 段目のあとのブロック b が担う法 X^(256/2^k) − c k b の c。 -/
def c : ℕ → ℕ → Zq
  | 0, _ => -1
  | k + 1, b => if b % 2 = 0 then zs k (b / 2) else - zs k (b / 2)

/-- 段をつなぐ条件: 子の zeta の 2 乗が親の c（127 個の計算）。 -/
theorem zs_sq : ∀ k < 7, ∀ p < 2 ^ k, zs k p ^ 2 = c k p := by decide +kernel

/-- 最後の段のブロック b の c は γ_b（128 個の計算）。 -/
theorem c_last : ∀ b < 128, c 7 b = γ b := by decide +kernel

/-- γ_b^128 = −1。X^256 + 1 が X^2 − γ_b を法として 0 になる理由（128 個の計算）。 -/
theorem γ_pow : ∀ b < 128, γ b ^ 128 = -1 := by decide +kernel

/-! ## 7 段を通す（Cooley–Tukey の帰納法）-/

section Main
variable {S : Type*} [CommRing S] [Algebra Zq S]

theorem len_succ (k : ℕ) (hk : k < 7) :
    256 / 2 ^ (k + 1) = 128 / 2 ^ k ∧ 256 / 2 ^ k = 2 * (128 / 2 ^ k) := by
  interval_cases k <;> decide

/-- k 段のあと、ブロック b（長さ 256/2^k）は、x^(256/2^k) = c k b となるどの x で評価しても、
入力全体（256 個）を評価した値と同じ。 -/
theorem invariant (f : ℕ → Zq) : ∀ k ≤ 7, ∀ b < 2 ^ k, ∀ x : S,
    x ^ (256 / 2 ^ k) = algebraMap Zq S (c k b) →
    ev (nttUpto k f) (b * (256 / 2 ^ k)) (256 / 2 ^ k) x = ev f 0 256 x := by
  intro k
  induction k with
  | zero =>
    intro _ b hb x _
    obtain rfl : b = 0 := by simpa using hb
    simp [nttUpto]
  | succ k ih =>
    intro hk b hb x hx
    obtain ⟨e1, e2⟩ := len_succ k (by omega)
    rw [e1] at hx ⊢
    have hp : b / 2 < 2 ^ k := by rw [pow_succ] at hb; omega
    have hpar : x ^ (256 / 2 ^ k) = algebraMap Zq S (c k (b / 2)) := by
      rw [e2, mul_comm, pow_mul, hx, ← map_pow, ← zs_sq k (by omega) (b / 2) hp]
      congr 1
      have hc : c (k + 1) b = zs k (b / 2) ∨ c (k + 1) b = - zs k (b / 2) := by
        simp only [c]; split <;> simp
      rcases hc with h | h <;> rw [h]; rw [neg_sq]
    have ih' := ih (by omega) (b / 2) hp x hpar
    rw [e2] at ih'
    rcases Nat.even_or_odd' b with ⟨p, rfl | rfl⟩
    · have hp2 : 2 * p / 2 = p := by omega
      rw [hp2, show p * (2 * (128 / 2 ^ k)) = 2 * p * (128 / 2 ^ k) by ring] at ih'
      refine (butterfly_lo (zs k) _ p _ x ?_).trans ih'
      rw [hx]; simp [c, hp2]
    · have hp2 : (2 * p + 1) / 2 = p := by omega
      rw [hp2, show p * (2 * (128 / 2 ^ k)) = 2 * p * (128 / 2 ^ k) by ring] at ih'
      refine (butterfly_hi (zs k) _ p _ x ?_).trans ih'
      rw [hx]; simp [c, hp2, Nat.add_mod]

/-- 式 (4.12)・(4.13): Algorithm 9 の出力の 2b・2b+1 番目は、入力の多項式を X^2 − γ_b で割った余り。
余り c0 + c1 X を ω^2 = γ_b の環の ⟨c0, c1⟩ として、入力を ω で評価した値と等しいことで書く。 -/
theorem omega_sq (b : ℕ) :
    (ω : QuadraticAlgebra Zq (γ b) 0) ^ 2 = algebraMap Zq _ (γ b) := by
  rw [omega_pow_two_eq_add, zero_smul, add_zero, Algebra.algebraMap_eq_smul_one]

theorem ntt_component (f : ℕ → Zq) (b : ℕ) (hb : b < 128) :
    (⟨ntt f (2 * b), ntt f (2 * b + 1)⟩ : QuadraticAlgebra Zq (γ b) 0) = ev f 0 256 ω := by
  have h := invariant (S := QuadraticAlgebra Zq (γ b) 0) f 7 le_rfl b (by norm_num; omega) ω (by
    rw [show 256 / 2 ^ 7 = 2 by norm_num, c_last b hb, omega_sq])
  rw [← h]
  ext <;> simp [ev, Finset.sum_range_succ, ntt, mul_comm b 2]

theorem ev_coeff (F : Zq[X]) (hF : F.natDegree < 256) (x : S) : ev F.coeff 0 256 x = aeval x F := by
  rw [aeval_eq_sum_range' hF]; simp [ev, Algebra.smul_def, mul_comm]

theorem monic_q : (X ^ 256 + 1 : Zq[X]).Monic := monic_X_pow_add (by rw [degree_one]; norm_num)

theorem natDegree_q : (X ^ 256 + 1 : Zq[X]).natDegree = 256 := by
  rw [← C_1, natDegree_X_pow_add_C]

/-- x^256 = −1 なら、X^256 + 1 で割った余りを x で評価しても値は変わらない。 -/
theorem aeval_mod (F : Zq[X]) (x : S) (hx : x ^ 256 = -1) :
    aeval x (F %ₘ (X ^ 256 + 1)) = aeval x F := by
  conv_rhs => rw [← modByMonic_add_div F (X ^ 256 + 1)]
  simp [hx]

/-- 式 (4.9) の成分ごとの形。次数 256 未満の f, g について、X^256 + 1 を法とする積 h の NTT
（Algorithm 9）の第 b 成分は、f と g の NTT の第 b 成分を BaseCaseMultiply（Algorithm 12）に
γ_b と渡した結果に等しい。b = 0..127 で並べたものが MultiplyNTTs（Algorithm 11）。 -/
theorem ntt_mul (F G : Zq[X]) (hF : F.natDegree < 256) (hG : G.natDegree < 256)
    (b : ℕ) (hb : b < 128) :
    let H := (F * G) %ₘ (X ^ 256 + 1)
    (ntt H.coeff (2 * b), ntt H.coeff (2 * b + 1)) =
      baseCaseMultiply (ntt F.coeff (2 * b)) (ntt F.coeff (2 * b + 1))
        (ntt G.coeff (2 * b)) (ntt G.coeff (2 * b + 1)) (γ b) := by
  intro H
  have hω : (ω : QuadraticAlgebra Zq (γ b) 0) ^ 256 = -1 := by
    rw [show 256 = 2 * 128 by norm_num, pow_mul, omega_sq, ← map_pow, γ_pow b hb, map_neg, map_one]
  have hH : H.natDegree < 256 := by
    have := natDegree_modByMonic_lt (F * G) monic_q (by
      intro h; have := congrArg natDegree h; rw [natDegree_q, natDegree_one] at this; omega)
    rwa [natDegree_q] at this
  have key := (ntt_component H.coeff b hb).trans <| (ev_coeff H hH ω).trans <|
    (aeval_mod (F * G) ω hω).trans (by
      rw [map_mul, ← ev_coeff F hF, ← ev_coeff G hG, ← ntt_component F.coeff b hb,
        ← ntt_component G.coeff b hb, baseCase_eq_mul])
  exact Prod.ext (congrArg re key) (congrArg im key)

end Main

#print axioms ntt_mul
