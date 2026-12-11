/-
候補 A の崖を越える段（2026-12-12）。Lean 4.36.0 + Mathlib v4.36.0。
鍵を伸ばす関数 G : K → M（M は足し算の群。xor なら (ZMod 2)^n）で、暗号化は enc k m = G k + m。
「効率のよい敵には見分けられない」を漸近の言葉で書く代わりに、
敵 A から PRG を見分ける敵 D を具体的に作り、advantage の不等式を示す（concrete security）。
確率は、有限の型の上の一様な分布で true になる割合として、実数で書く（Mathlib の PMF は使っていない）。
-/
import Mathlib

open Finset

/-- 一様に選んだ x で f x = true になる確率 -/
noncomputable def prob {X : Type} [Fintype X] (f : X → Bool) : ℝ :=
  (∑ x, if f x then (1 : ℝ) else 0) / Fintype.card X

variable {K M : Type} [Fintype K] [Fintype M] [AddCommGroup M]

def enc (G : K → M) (k : K) (m : M) : M := G k + m

/-- 1 回の暗号化を見分ける advantage: 平文 m0 と m1 の暗号文で、A が true を返す確率の差 -/
noncomputable def advEnc (G : K → M) (A : M → Bool) (m0 m1 : M) : ℝ :=
  |prob (fun k => A (enc G k m0)) - prob (fun k => A (enc G k m1))|

/-- PRG を見分ける advantage: G k（k は一様）と、一様な列 u で、D が true を返す確率の差 -/
noncomputable def advPRG (G : K → M) (D : M → Bool) : ℝ :=
  |prob (fun k => D (G k)) - prob (fun u : M => D u)|

/-- 還元: 列 y を受け取り、y + m を A に渡すだけの D。A を 1 回呼んで足し算を 1 回する -/
def red (A : M → Bool) (m : M) : M → Bool := fun y => A (y + m)

/-- 一様な u に m を足しても一様: D_m が一様な列に true を返す確率は m によらない -/
theorem red_uniform (A : M → Bool) (m : M) :
    prob (fun u : M => red A m u) = prob A := by
  unfold prob red
  congr 1
  exact Fintype.sum_equiv (Equiv.addRight m) _ _ (fun _ => rfl)

/-- 主定理: どの G・どの敵 A・どの平文 m0 m1 でも、
    暗号を見分ける advantage ≤ D_{m0} の PRG の advantage + D_{m1} の PRG の advantage -/
theorem reduction (G : K → M) (A : M → Bool) (m0 m1 : M) :
    advEnc G A m0 m1 ≤ advPRG G (red A m0) + advPRG G (red A m1) := by
  unfold advEnc advPRG
  rw [red_uniform, red_uniform]
  set P := prob A
  have e : ∀ m, prob (fun k => A (enc G k m)) = prob (fun k => red A m (G k)) := fun _ => rfl
  rw [e, e]
  calc |prob (fun k => red A m0 (G k)) - prob (fun k => red A m1 (G k))|
      = |(prob (fun k => red A m0 (G k)) - P) - (prob (fun k => red A m1 (G k)) - P)| := by ring_nf
    _ ≤ |prob (fun k => red A m0 (G k)) - P| + |prob (fun k => red A m1 (G k)) - P| := abs_sub _ _

/-- 系: G が「どの D にも advantage ε 以下」なら、暗号はどの A にも advantage 2ε 以下 -/
theorem secure_of_prg (G : K → M) (ε : ℝ) (hG : ∀ D : M → Bool, advPRG G D ≤ ε)
    (A : M → Bool) (m0 m1 : M) : advEnc G A m0 m1 ≤ 2 * ε := by
  have := reduction G A m0 m1
  linarith [hG (red A m0), hG (red A m1)]

omit [AddCommGroup M] in
/-- 鍵を全部試す D: y が G の像に入るか。鍵が列より少ないと、advantage は 1 - |K|/|M| 以上。
    だから鍵が短いとき、上の系の仮定「どの D にも ε 以下」は ε < 1 - |K|/|M| では満たせず、
    系は空虚に真になる。仮定に入れてよいのは「効率のよい D」だけで、そこが崖の場所 -/
theorem brute_force [DecidableEq M] [Nonempty K] (G : K → M) :
    1 - (Fintype.card K : ℝ) / Fintype.card M
      ≤ advPRG G (fun y => decide (y ∈ Finset.univ.image G)) := by
  unfold advPRG prob
  have hK : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have hM : (0 : ℝ) < Fintype.card M := by
    have : Nonempty M := ⟨G (Classical.arbitrary K)⟩
    exact_mod_cast Fintype.card_pos
  -- G k はいつも像に入る: 確率 1
  have h1 : (∑ k : K, if decide (G k ∈ Finset.univ.image G) = true then (1 : ℝ) else 0)
      / Fintype.card K = 1 := by
    simp
  -- 一様な u が像に入る確率は |像| / |M| ≤ |K| / |M|
  have h2 : (∑ u : M, if decide (u ∈ Finset.univ.image G) = true then (1 : ℝ) else 0)
      = ((Finset.univ.image G).card : ℝ) := by
    simp [Finset.sum_boole]
  have h3 : ((Finset.univ.image G).card : ℝ) ≤ Fintype.card K := by
    exact_mod_cast Finset.card_image_le
  rw [h1, h2]
  have h4 : ((Finset.univ.image G).card : ℝ) / Fintype.card M ≤ (Fintype.card K : ℝ) / Fintype.card M :=
    div_le_div_of_nonneg_right h3 hM.le
  calc 1 - (Fintype.card K : ℝ) / Fintype.card M
      ≤ 1 - ((Finset.univ.image G).card : ℝ) / Fintype.card M := by linarith
    _ ≤ |1 - ((Finset.univ.image G).card : ℝ) / Fintype.card M| := le_abs_self _

#print axioms reduction
#print axioms brute_force
