/-
候補 A（安全性の定義を強めていく）の次の段（2026-12-12）。Lean 4.36.0、Mathlib なし。
Joy of Cryptography の順では、秘密分散のあと「計算量の暗号」（4 章）に入り、PRG で短い鍵を伸ばす。
ここでは、その手前で「数え上げでは何が言えなくなるか」を定理にする。
-/

/-! ## 段 2.5: 2-out-of-2 の秘密分散（秘密 s を (r, s xor r) に分ける） -/

/-- どの秘密 s と、どの持ち分の値 v についても、片方の持ち分が v になる r はちょうど 1 つ。
    だから r を一様に選べば、片方だけからは s について何も分からない（4 ビットで全部数えた） -/
theorem share_hides :
    ∀ s v : BitVec 4,
      ((List.range 16).filter (fun r => BitVec.ofNat 4 r = v)).length = 1 ∧
      ((List.range 16).filter (fun r => s ^^^ BitVec.ofNat 4 r = v)).length = 1 := by
  decide

/-! ## 段 3: 鍵を伸ばす（鍵 1 ビット、平文 2 ビット）

  伸ばす関数 G : 鍵 → 平文と同じ長さの列（g0 = G 0, g1 = G 1）。暗号化は enc k m = G k xor m。 -/

def enc (g0 g1 : BitVec 2) (k : Bool) (m : BitVec 2) : BitVec 2 := (if k then g1 else g0) ^^^ m

/-- 正しさはどの G でも成り立つ -/
theorem dec_enc (g0 g1 : BitVec 2) (k : Bool) (m : BitVec 2) :
    (if k then g1 else g0) ^^^ enc g0 g1 k m = m := by
  cases k <;> simp [enc, ← BitVec.xor_assoc]

/-- どんな G を選んでも、完全秘匿にはならない: 平文 0 の暗号文 c = g0 について、
    どの鍵でも c にならない平文 m1 がある。敵「c が m=0 の暗号文になりうるか」は、
    平文 0 なら必ず 1、平文 m1 なら必ず 0 を返し、advantage は 1。
    鍵が平文より短い限り、数え上げの安全性（完全秘匿）は言えない -/
theorem short_key_not_perfect :
    ∀ g0 g1 : BitVec 2, ∃ m1 : BitVec 2, ∀ k : Bool, enc g0 g1 k m1 ≠ enc g0 g1 false 0 := by
  decide

/-! ## 崖: 次に要る定義

  「G(k) は一様な列と見分けられない」（PRG の安全性）は、敵を
  「効率のよい（確率的な多項式時間の）アルゴリズム」に限ったときにだけ成り立ちうる。
  上の敵は、鍵の全部（ここでは 2 通り）を試すだけで、どんな G でも勝つ。
  鍵が n ビットなら 2^n 回試す。この「試す回数が多すぎる」を言うには、
  敵の計算量と、n を大きくしたときの advantage の振る舞い（無視できる関数）の言葉が要り、
  数え上げの定理の形では書けない。ここが候補 A の崖（Mathlib の PMF や VCVio の道具立て）。 -/

#print axioms share_hides
#print axioms short_key_not_perfect
