import Std.Tactic.BVDecide
/-
候補 B（実装の正しさ）の次の段: ML-KEM の参照実装の montgomery_reduce（2026-12-12）。Lean 4.36.0、Mathlib なし。
pq-crystals/kyber の ref/reduce.c（最後の変更 3edd5af599）:

  // Input: a in {-q2^15,...,q2^15-1}
  // Returns: integer in {-q+1,...,q-1} congruent to a * R^-1 modulo q.  (R = 2^16)
  int16_t montgomery_reduce(int32_t a) {
    int16_t t;
    t = (int16_t)a*QINV;                  // QINV = -3327 = q^-1 mod 2^16
    t = (a - (int32_t)t*KYBER_Q) >> 16;
    return t;
  }

C から BitVec への写しは手で書いた（検査していない）。int32 は BitVec 32、int16 は BitVec 16、
`>>` は符号つきの右シフト（sshiftRight）とした。
-/

def q32 : BitVec 32 := 3329
def qinv : BitVec 16 := -3327

/-- t = (int16_t)a * QINV の下位 16 ビット -/
def tOf (a : BitVec 32) : BitVec 16 := a.truncate 16 * qinv
/-- a - (int32_t)t * q -/
def diffOf (a : BitVec 32) : BitVec 32 := a - (tOf a).signExtend 32 * q32
/-- 結果（int16 に切る前の 32 ビット） -/
def mont (a : BitVec 32) : BitVec 32 := (diffOf a).sshiftRight 16

/-- 入力の前提: -q·2^15 ≤ a < q·2^15。符号つきの範囲を、ずらして符号なしで比べる -/
def pre (a : BitVec 32) : Prop := (a + 109084672#32).ult 218169344#32 = true   -- q·2^15 = 109084672

/-- 1. QINV は本当に q の逆数（mod 2^16） -/
theorem qinv_ok : (3329#16) * qinv = 1 := by decide

/-- 2. 割り切れる: a - t·q の下位 16 ビットは 0（前提なしで成り立つ） -/
theorem exact (a : BitVec 32) : (diffOf a).truncate 16 = 0 := by
  simp only [diffOf, tOf, qinv, q32]; bv_decide

/-- 3. 結果は {-q+1, …, q-1} に入る -/
theorem range (a : BitVec 32) (h : pre a) : (mont a + 3328#32).ult 6657#32 = true := by
  simp only [pre] at h; simp only [mont, diffOf, tOf, qinv, q32]; bv_decide

/-- 4. a = 結果·2^16 + t·q（32 ビットで）。前提の範囲では回り込まないので、整数としても成り立ち、
    結果·R ≡ a (mod q) になる（この持ち上げは Lean では示していない） -/
theorem decomp (a : BitVec 32) (h : pre a) :
    a = (mont a) <<< 16 + (tOf a).signExtend 32 * q32 := by
  simp only [pre] at h; simp only [mont, diffOf, tOf, qinv, q32]; bv_decide

/-- 4'. 64 ビットに符号拡張しても a = 結果·2^16 + t·q。どの項も絶対値が 2^40 未満なので 64 ビットでは
    回り込まず、これは整数としての等式（この最後の一言は Lean では示していない）。前提を外すと落ちる -/
theorem decomp64 (a : BitVec 32) (h : pre a) :
    a.signExtend 64 = ((mont a).signExtend 64) <<< 16 + (tOf a).signExtend 64 * 3329#64 := by
  simp only [pre] at h; simp only [mont, diffOf, tOf, qinv, q32]; bv_decide

/-- 5. 結果は int16 に切っても値が変わらない（上位 16 ビットは符号の繰り返し）。
    32 ビットを 16 ビット右にずらしたので、前提なしでも成り立つ -/
theorem fits16 (a : BitVec 32) (h : pre a) : ((mont a).truncate 16).signExtend 32 = mont a := by
  simp only [pre] at h; simp only [mont, diffOf, tOf, qinv, q32]; bv_decide

#print axioms range
#print axioms decomp64
