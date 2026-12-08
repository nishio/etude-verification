/-
0 ≠ 1 を示すのに何が要るかを、Lean 4.36.0 で確かめる（2026-12-05）。
実行: lake env lean experiments/inductive-zero-ne-one/ZeroNeOne.lean
解説: https://scrapbox.io/etude-verification/%E5%B8%B0%E7%B4%8D%E7%9A%84%E6%A7%8B%E6%88%90%E3%81%AE%E8%A8%88%E7%AE%97 の「なぜ帰納型を足したか」
-/

/-! ## 1. 帰納型の Nat: 0 ≠ 1 は「Nat から Prop への関数」で示せる -/

-- Nat から Prop への関数。値が命題（型）なので、除去の行き先が Prop の宇宙（大きな除去）
def IsZero : Nat → Prop
  | 0 => True
  | _ + 1 => False

theorem zero_ne_one' : (0 : Nat) ≠ 1 :=
  fun h => (h ▸ (trivial : IsZero 0) : IsZero 1)

#print axioms zero_ne_one'

/-! ## 2. Church 数を Type に置く: X := Prop と取れるので、0 ≠ 1 が示せる
Lean では Prop : Type なので、「全ての X : Type について」の X に Prop を入れられる。
その代わり CNat の宇宙は 1 段上がる（Type 1）。 -/

def CNat : Type 1 := ∀ X : Type, (X → X) → X → X
def czero : CNat := fun _ _ z => z
def cone : CNat := fun _ s z => s z

def CIsZero (n : CNat) : Prop := n Prop (fun _ => False) True

theorem czero_ne_cone : czero ≠ cone :=
  fun h => (h ▸ (trivial : CIsZero czero) : CIsZero cone)

#print axioms czero_ne_cone

/-! ## 3. Church 数を impredicative な Prop に置く: 0 と 1 が区別できない
構成の計算の Church 数は、全ての命題・型の宇宙 * の上で量化し、自分も * に入る。
Lean で impredicative なのは Prop だけなので、そこに置いて試す。
Lean の Prop は証明を区別しない（定義の上での証明の無関係性）ので、0 = 1 が rfl で通ってしまう。
構成の計算の * にはこの規則が無いので、ここは構成の計算の再現ではない。 -/

def PCNat : Prop := ∀ P : Prop, (P → P) → P → P
theorem pczero : PCNat := fun _ _ z => z
theorem pcone : PCNat := fun _ s z => s z

theorem pczero_eq_pcone : pczero = pcone := rfl

-- PCNat から Prop への関数を、反復で書こうとすると X := Prop が要るが、Prop : Type であって Prop : Prop ではない
-- def PCIsZero (n : PCNat) : Prop := n Prop (fun _ => False) True   -- 型エラーになる（results.md の「型エラー」）

/-! ## 4. Prop に置いた帰納型は Prop にしか除去できない -/

inductive PNat : Prop
  | z : PNat
  | s : PNat → PNat

#check @PNat.rec   -- motive の行き先が Prop だけ
example : PNat.z = PNat.s PNat.z := rfl
