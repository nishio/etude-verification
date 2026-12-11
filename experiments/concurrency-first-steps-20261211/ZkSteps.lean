/-
ZK の回路の段を、法 17 の数え上げから「任意の素数 p」へ（2026-12-12）。Lean 4.36.0、Mathlib なし。
体の元は p 未満の自然数で表し、制約は「両辺を p で割った余りが等しい」と書く。
-/

/-- 素数: 2 以上で、割り切るのは 1 と自分だけ -/
def IsPrime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

/-- ユークリッドの補題: 素数が積を割るなら、どちらかを割る。体に零因子が無いことの芯 -/
theorem euclid {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact .inl ha
  · right
    have hg : Nat.gcd p a = 1 := by
      rcases hp.2 _ (Nat.gcd_dvd_left p a) with e | e
      · exact e
      · exact absurd (e ▸ Nat.gcd_dvd_right p a) ha
    exact Nat.Coprime.dvd_of_dvd_mul_left hg h

/-- p 未満で p に割り切られるのは 0 だけ -/
theorem zero_of_dvd_lt {p x : Nat} (h : p ∣ x) (hx : x < p) : x = 0 := by
  rcases h with ⟨k, rfl⟩
  cases k with
  | zero => simp
  | succ k => exact absurd hx (by simp [Nat.mul_succ])

/-! ## IsZero（circomlib）
  out <== -in*inv + 1;   つまり out + in*inv ≡ 1
  in*out === 0;          つまり in*out ≡ 0          -/

theorem isZero_sound {p i inv out : Nat} (hp : IsPrime p)
    (hi : i < p) (ho : out < p)
    (c1 : (out + i * inv) % p = 1 % p) (c2 : (i * out) % p = 0) :
    out = if i = 0 then 1 else 0 := by
  have h1 : 1 % p = 1 := Nat.mod_eq_of_lt (by have := hp.1; omega)
  by_cases e : i = 0
  · subst e; simp [Nat.mod_eq_of_lt ho] at c1; simp [c1, h1]
  · simp only [e, ite_false]
    rcases euclid hp (Nat.dvd_of_mod_eq_zero c2) with h | h
    · exact absurd (zero_of_dvd_lt h hi) e
    · exact zero_of_dvd_lt h ho

/-! ## Num2Bits（circomlib）
  for i: out[i] * (out[i] - 1) === 0;   つまり b * (b + p - 1) ≡ 0
  Σ out[i] * 2^i === in;
  ビットは下位から並べたリスト。値は b0 + 2 * (b1 + 2 * (...)) -/

def val : List Nat → Nat
  | [] => 0
  | b :: bs => b + 2 * val bs

/-- b(b-1) ≡ 0 なら b は 0 か 1。ここで素数を使う -/
theorem bit_of_constraint {p b : Nat} (hp : IsPrime p) (hb : b < p)
    (c : (b * (b + p - 1)) % p = 0) : b = 0 ∨ b = 1 := by
  have h2 := hp.1
  rcases euclid hp (Nat.dvd_of_mod_eq_zero c) with h | h
  · exact .inl (zero_of_dvd_lt h hb)
  · -- p ∣ b + p - 1 で、p - 1 ≤ b + p - 1 < 2p - 1 なので b + p - 1 = p
    rcases h with ⟨k, hk⟩
    cases k with
    | zero => omega
    | succ k =>
      cases k with
      | zero => right; simp at hk; omega
      | succ k => simp [Nat.mul_succ] at hk; omega

/-- ビットだけのリストの値は 2^長さ 未満 -/
theorem val_lt {bs : List Nat} (h : ∀ b ∈ bs, b = 0 ∨ b = 1) : val bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [val]
  | cons b bs ih =>
    have hb := h b (by simp)
    have := ih (fun x hx => h x (by simp [hx]))
    simp [val, Nat.pow_succ]; omega

/-- 健全性: 2^n < p の素数 p の上で、制約を満たす出力はビットで、その値はちょうど入力 -/
theorem num2bits_sound {p x : Nat} {bs : List Nat} (hp : IsPrime p)
    (hn : 2 ^ bs.length < p) (hx : x < p) (hbs : ∀ b ∈ bs, b < p)
    (cbit : ∀ b ∈ bs, (b * (b + p - 1)) % p = 0)
    (csum : val bs % p = x % p) :
    (∀ b ∈ bs, b = 0 ∨ b = 1) ∧ val bs = x := by
  have bits : ∀ b ∈ bs, b = 0 ∨ b = 1 := fun b hb => bit_of_constraint hp (hbs b hb) (cbit b hb)
  refine ⟨bits, ?_⟩
  have := val_lt bits
  rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hx] at csum

/-- 2^n < p を外すと健全でない: p = 5 で 3 ビット（2^3 = 8 ≥ 5）にすると、
    ビット [1,1,1]（値 7）が入力 2 の制約を通る（7 ≡ 2 mod 5）。値が p を回り込む -/
theorem num2bits_wrap :
    let p := 5; let bs := [1, 1, 1]; let x := 2
    (∀ b ∈ bs, (b * (b + p - 1)) % p = 0) ∧ val bs % p = x % p ∧ val bs ≠ x := by
  decide

/-- ビットの制約を書き忘れると: 入力 3 を [3, 0] と分けても和の制約は通る -/
theorem num2bits_missing_bit :
    let p := 17; let bs := [3, 0]; let x := 3
    val bs % p = x % p ∧ ¬ (∀ b ∈ bs, b = 0 ∨ b = 1) := by
  decide

#print axioms isZero_sound
#print axioms num2bits_sound
#print axioms num2bits_wrap
