import Std.Tactic.BVDecide

/-
KyberSlash の直し（pq-crystals/kyber の commit dda29cc63a、2023-12-01）を Lean で確かめる。

C の元のコード（ref/poly.c の poly_tomsg、直す前）:
    t  = a->coeffs[8*i+j];                         // int16_t → uint16_t
    t += ((int16_t)t >> 15) & KYBER_Q;            // 負なら q を足して [0,q) に
    t  = (((t << 1) + KYBER_Q/2)/KYBER_Q) & 1;    // 割り算（秘密の値で DIV）
直した後（uint32_t t）:
    t  = a->coeffs[8*i+j];
    // t += ((int16_t)t >> 15) & KYBER_Q;         // ← この行も消えた
    t <<= 1; t += 1665; t *= 80635; t >>= 28; t &= 1;
uint32_t の演算は 2^32 で回るので BitVec 32 で写す。
-/

-- 仕様: FIPS 203 の Compress_1。x ∈ [0, q) を ⌈2x/q⌋ mod 2 に送る（q は奇数なのでちょうど半分にはならない）
def q : Nat := 3329
def compress1 (x : Nat) : Nat := ((4 * x + q) / (2 * q)) % 2

-- 直す前の式（[0,q) に直した後の t について）
def oldBit (t : BitVec 32) : BitVec 32 := (((t <<< 1) + 1664#32) / 3329#32) &&& 1#32
-- 直した後の式
def newBit (t : BitVec 32) : BitVec 32 := ((((t <<< 1) + 1665#32) * 80635#32) >>> 28) &&& 1#32

/-! ## 1. [0, q) の入力では、割り算の式と掛け算の式は同じ -/

-- SAT ソルバで 2^32 の入力の全部について（前提 t < q のもとで）。カーネルに加えてコンパイラを信じる
theorem new_eq_old (t : BitVec 32) (h : t < 3329#32) : newBit t = oldBit t := by
  unfold newBit oldBit
  bv_decide

-- 同じことを、カーネルだけで 3329 通り数え上げて確かめる（自然数で書き直した版）
def oldNat (x : Nat) : Nat := ((2 * x + 1664) / 3329) % 2
def newNat (x : Nat) : Nat := (((2 * x + 1665) * 80635 % 2^32) / 2^28) % 2
set_option maxRecDepth 100000 in
theorem new_eq_old_nat : ∀ x, x < 3329 → newNat x = oldNat x := by decide +kernel

-- 直す前の式は仕様どおり
set_option maxRecDepth 100000 in
theorem old_eq_spec : ∀ x, x < 3329 → oldNat x = compress1 x := by decide +kernel

/-! ## 2. 前提を外すと、どこで食い違うか -/

-- 前提 t < q を外すと成り立たない。反例を出させる
-- theorem new_eq_old_all (t : BitVec 32) : newBit t = oldBit t := by bv_decide
-- （コメントを外すと bv_decide が反例の t を出す）

/-! ## 3. 負の入力（barrett_reduce の出力は {-(q-1)/2, …, (q-1)/2}） -/

-- int16_t の v を uint32_t に入れると、C の規則で 2^32 を法として入る（= 符号拡張）
def newBitOfInt16 (v : BitVec 16) : BitVec 32 := newBit (v.signExtend 32)
-- 仕様の側: v を [0,q) の代表に直してから Compress_1
def specOfInt16 (v : BitVec 16) : BitVec 32 :=
  let t := v.signExtend 32
  oldBit (if t.slt 0#32 then t + 3329#32 else t)

theorem centered_ok (v : BitVec 16)
    (hlo : (-1664#16).sle v) (hhi : v.sle 1664#16) :
    newBitOfInt16 v = specOfInt16 v := by
  unfold newBitOfInt16 specOfInt16 newBit oldBit
  bv_decide

/-! ## 4. 前の関数 barrett_reduce の出力の範囲（ref/reduce.c）

    int16_t barrett_reduce(int16_t a) {
      int16_t t;
      const int16_t v = ((1l<<26) + KYBER_Q/2)/KYBER_Q;   // = 20159
      t  = ((int32_t)v*a + (1l<<25)) >> 26;
      t *= KYBER_Q;
      return a - t;
    }
-/

def barrett (a : BitVec 16) : BitVec 16 :=
  let t32 := (20159#32 * a.signExtend 32 + 33554432#32).sshiftRight 26   -- (1<<25) = 33554432
  let t := t32.truncate 16                                                -- int16_t t = …
  let tq := ((t.signExtend 32) * 3329#32).truncate 16                     -- t *= KYBER_Q
  a - tq

-- どの int16 の入力でも、出力は {-(q-1)/2, …, (q-1)/2} に入る（reduce.c のコメントの主張）
theorem barrett_range (a : BitVec 16) :
    (-1664#16).sle (barrett a) ∧ (barrett a).sle 1664#16 := by
  unfold barrett
  bv_decide

/-! ## 5. 2 つの関数をつなぐ: poly_reduce のあとの poly_tomsg は、どの int16 の入力でも仕様どおり -/

-- 仕様の側: a を q で割った余り（0 ≤ · < q）を Compress_1 に通す
def specOfAny (a : BitVec 16) : BitVec 32 := oldBit ((a.signExtend 32).smod 3329#32)

theorem reduce_then_tomsg (a : BitVec 16) :
    newBit ((barrett a).signExtend 32) = specOfAny a := by
  unfold newBit barrett specOfAny oldBit
  bv_decide
