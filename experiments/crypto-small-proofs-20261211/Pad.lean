import Std.Tactic.BVDecide
/-
設計の側の小さな例: 使い捨ての鍵（one-time pad）と Diffie–Hellman。
安全性の証明が「何を示すのか」を、確率を使わずに数え上げの形で書く。
-/

def enc (k m : BitVec n) : BitVec n := m ^^^ k
def dec (k c : BitVec n) : BitVec n := c ^^^ k

/-! ## 1. 正しさ: 復号すると元に戻る（機能の正しさ） -/
theorem dec_enc (k m : BitVec n) : dec k (enc k m) = m := by
  simp [enc, dec, BitVec.xor_assoc]

/-! ## 2. 完全秘匿: どの平文 m とどの暗号文 c についても、m を c に送る鍵はちょうど 1 つ
鍵を一様に選べば、暗号文の分布は平文によらない（Shannon の完全秘匿）。
確率の言葉を使わずに言うと「m ごとに、c を作る鍵の数が同じ（= 1）」。 -/
theorem unique_key (m c : BitVec n) : ∀ k, enc k m = c ↔ k = m ^^^ c := by
  intro k
  constructor
  · intro h; subst h; simp [enc, ← BitVec.xor_assoc]
  · intro h; subst h; simp [enc, ← BitVec.xor_assoc]

-- 4 ビットなら、鍵の数を本当に数えられる（16 × 16 通りの (m, c) で、どれも 1 個）
def countKeys (m c : BitVec 4) : Nat :=
  ((List.range 16).filter (fun i => enc (BitVec.ofNat 4 i) m == c)).length
theorem count_is_one : ∀ m c : BitVec 4, countKeys m c = 1 := by decide

/-! ## 3. 鍵を 2 回使うと破れる（two-time pad）
ゲームの形: 敵は 2 つの平文の組 (0,0) と (0,1)（8 ビット） を出し、片方が同じ鍵で暗号化されて返る。
敵の手: 2 つの暗号文の xor が 0 なら「組 0」と答える。どの鍵でも当たる（advantage 1）。 -/
def adversary (c₁ c₂ : BitVec n) : Bool := c₁ ^^^ c₂ == 0#n

theorem two_time_pad_leaks (k : BitVec 8) :
    adversary (enc k 0#8) (enc k 0#8) = true ∧
    adversary (enc k 0#8) (enc k 1#8) = false := by
  unfold adversary enc
  bv_decide

/-! ## 4. Diffie–Hellman: 2 人が同じ鍵に着く（正しさだけ。安全性は計算の難しさの仮定が要る） -/
theorem dh_agree (g p a b : Nat) : (g ^ a % p) ^ b % p = (g ^ b % p) ^ a % p := by
  rw [← Nat.pow_mod, ← Nat.pow_mod, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm]
