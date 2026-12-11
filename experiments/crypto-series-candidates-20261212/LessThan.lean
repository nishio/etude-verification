/-
候補 C（ZK の回路）の次の段: circomlib の LessThan(n)（2026-12-12）。Lean 4.36.0、Mathlib なし。
部品の Num2Bits の健全性は、../concurrency-first-steps-20261211/ZkSteps.lean から写した。

  template LessThan(n) {
      assert(n <= 252);
      signal input in[2]; signal output out;
      component n2b = Num2Bits(n+1);
      n2b.in <== in[0] + (1<<n) - in[1];
      out <== 1 - n2b.out[n];
  }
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


/-! ## LessThan -/

/-- 最上位のビットを後ろに足すと、値は 2^長さ × そのビット だけ増える -/
theorem val_append (lo : List Nat) (top : Nat) : val (lo ++ [top]) = val lo + 2 ^ lo.length * top := by
  induction lo with
  | nil => simp [val]
  | cons b bs ih => simp [val, ih, Nat.pow_succ]; rw [Nat.mul_add]; simp [Nat.mul_comm, Nat.mul_left_comm]; omega

/-- 健全性: 入力が n ビットに収まり、2^(n+1) < p の素数 p なら、制約を通る out は a < b の答え -/
theorem lessThan_sound {p n a b out top : Nat} {lo : List Nat} (hp : IsPrime p)
    (hlen : lo.length = n) (ha : a < 2 ^ n) (hb : b < 2 ^ n) (hn : 2 ^ (n+1) < p)
    (hbits : ∀ x ∈ lo ++ [top], x < p) (ho : out < p)
    (cbit : ∀ x ∈ lo ++ [top], (x * (x + p - 1)) % p = 0)
    (csum : val (lo ++ [top]) % p = (a + 2 ^ n + p - b) % p)
    (cout : (out + top) % p = 1 % p) :
    out = if a < b then 1 else 0 := by
  have hpn : 2 ^ (n+1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  -- 引き算は回り込まない: (a + 2^n + p - b) % p = a + 2^n - b
  have hx : (a + 2 ^ n + p - b) % p = a + 2 ^ n - b := by
    have : a + 2 ^ n + p - b = (a + 2 ^ n - b) + p := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hlen' : (lo ++ [top]).length = n + 1 := by simp [hlen]
  rw [hx, ← Nat.mod_eq_of_lt (show a + 2 ^ n - b < p by omega)] at csum
  have ⟨bits, hv⟩ := num2bits_sound hp (by rw [hlen']; exact hn) (show a + 2 ^ n - b < p by omega) hbits cbit csum
  rw [val_append, hlen] at hv
  have hlo := val_lt (bs := lo) (fun x hx => bits x (List.mem_append_left _ hx))
  rw [hlen] at hlo
  have htop := bits top (by simp)
  have h1 : 1 % p = 1 := Nat.mod_eq_of_lt (by have := hp.1; omega)
  rcases htop with h | h <;> subst h
  · -- 最上位が 0: a + 2^n - b < 2^n、つまり a < b。out = 1
    simp at cout; rw [Nat.mod_eq_of_lt ho, h1] at cout
    simp at hv; simp [cout]; omega
  · -- 最上位が 1: a ≥ b。out + 1 ≡ 1 なので out = 0
    have : out = 0 := by
      have e : (out + 1) % p = 1 := by rw [cout, h1]
      by_cases hz : out + 1 < p
      · rw [Nat.mod_eq_of_lt hz] at e; omega
      · have hp1 : out + 1 = p := by omega
        rw [hp1, Nat.mod_self] at e; omega
    simp [this]; omega

/-- 入力の範囲を確かめないと: p = 17・n = 2 で a = 16, b = 0 が「16 < 0」として通る -/
theorem lessThan_unchecked :
    let p := 17; let n := 2; let a := 16; let b := 0; let lo := [1, 1]; let top := 0; let out := 1
    (∀ x ∈ lo ++ [top], (x * (x + p - 1)) % p = 0) ∧ val (lo ++ [top]) % p = (a + 2 ^ n + p - b) % p
      ∧ (out + top) % p = 1 % p ∧ out = 1 ∧ ¬ (a < b) := by
  decide

/-- 2^(n+1) < p を外すと: p = 7・n = 2 で a = 3, b = 0 が「3 < 0」として通る（3 + 4 ≡ 0） -/
theorem lessThan_wrap :
    let p := 7; let n := 2; let a := 3; let b := 0; let lo := [0, 0]; let top := 0; let out := 1
    (∀ x ∈ lo ++ [top], (x * (x + p - 1)) % p = 0) ∧ val (lo ++ [top]) % p = (a + 2 ^ n + p - b) % p
      ∧ (out + top) % p = 1 % p ∧ out = 1 ∧ ¬ (a < b) := by
  decide

#print axioms lessThan_sound
#print axioms lessThan_unchecked
