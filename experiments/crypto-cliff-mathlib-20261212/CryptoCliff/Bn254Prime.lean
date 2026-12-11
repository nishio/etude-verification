/-
候補 C の残った壁: circom が使う BN254 のスカラー体の位数 r が素数であること。

`../crypto-series-candidates-20261212` と `../concurrency-first-steps-20261211/ZkSteps.lean` の
回路の健全性は「どの素数 p でも」の定理だった。本物の r が素数であることを Mathlib の
Lucas の判定法（`lucas_primality`）で示す。p−1 の素因数分解と、各素因数がまた素数であることを
渡す Pratt 証明書になる。大きな数の累乗の余りは、2 進の繰り返し 2 乗（`powMod`）を kernel に
計算させる（`decide +kernel`。コンパイラは信頼しない）。

証明書（底 a と p−1 の分解）は sympy で探した。探し方は信頼の外にあり、正しさは Lean が確かめる。
-/
import Mathlib

/-- 繰り返し 2 乗で a^b % m を計算する。f は回数の上限（b ≤ f なら足りる）。 -/
def pm : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | f + 1, a, b, m =>
    if b = 0 then 1 % m
    else
      let r := pm f (a * a % m) (b / 2) m
      if b % 2 = 0 then r else r * a % m

theorem pm_eq (m : ℕ) : ∀ f a b, b ≤ f → pm f a b m = a ^ b % m
  | 0, a, b, h => by
    obtain rfl : b = 0 := by omega
    simp [pm]
  | f + 1, a, b, h => by
    unfold pm
    by_cases hb : b = 0
    · subst hb; simp
    simp only [hb, ite_false]
    rw [pm_eq m f _ _ (by omega), ← Nat.pow_mod, ← pow_two, ← pow_mul]
    have hsplit := Nat.div_add_mod b 2
    split
    · next h2 => rw [h2] at hsplit; rw [← hsplit]; simp
    · next h2 =>
      have h1 : b % 2 = 1 := by omega
      conv_rhs => rw [← hsplit, h1, pow_add, pow_one]
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

/-- a^b % m。 -/
def powMod (a b m : ℕ) : ℕ := pm b a b m

theorem powMod_eq (a b m : ℕ) : powMod a b m = a ^ b % m := pm_eq m b a b le_rfl

/-- Lucas の判定法を、自然数の計算で確かめられる形にしたもの。
p − 1 = ∏ q^e（l の各 q は素数）で、a^(p−1) ≡ 1、どの q でも a^((p−1)/q) ≢ 1 なら、p は素数。 -/
theorem lucas_nat (p a : ℕ) (l : List (ℕ × ℕ)) (hp : 1 < p)
    (hl : l.Forall (fun x => Nat.Prime x.1))
    (hprod : (l.map fun x => x.1 ^ x.2).prod = p - 1)
    (h1 : powMod a (p - 1) p = 1)
    (h2 : (l.all fun x => powMod a ((p - 1) / x.1) p != 1) = true) : Nat.Prime p := by
  rw [List.forall_iff_forall_mem] at hl
  rw [List.all_eq_true] at h2
  apply lucas_primality p (a : ZMod p)
  · rw [← Nat.cast_pow, ← ZMod.natCast_mod, ← powMod_eq, h1, Nat.cast_one]
  · intro q hq hdvd heq
    rw [← hprod, (Nat.prime_iff.mp hq).dvd_prod_iff] at hdvd
    obtain ⟨_, hx, hqx⟩ := hdvd
    obtain ⟨x, hxl, rfl⟩ := List.mem_map.mp hx
    have hqx1 : q = x.1 :=
      (Nat.prime_dvd_prime_iff_eq hq (hl x hxl)).mp (hq.dvd_of_dvd_pow hqx)
    subst hqx1
    have := h2 x hxl
    rw [← Nat.cast_pow, show (1 : ZMod p) = ((1 : ℕ) : ZMod p) from Nat.cast_one.symm,
      ZMod.natCast_eq_natCast_iff' _ _ p,
      Nat.one_mod_eq_one.mpr (by omega), ← powMod_eq] at heq
    simp [heq] at this

/-- circom の既定の素数（BN254 のスカラー体の位数）。circomlib の回路はこの p の上の制約。 -/
def r : ℕ := 21888242871839275222246405745257275088548364400416034343698204186575808495617

theorem prime_405928799 : Nat.Prime 405928799 :=
  lucas_nat _ 22 [(2, 1), (11, 1), (3691, 1), (4999, 1)] (by norm_num [r]) ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prime_12048837557 : Nat.Prime 12048837557 :=
  lucas_nat _ 2 [(2, 2), (7, 2), (661, 1), (93001, 1)] (by norm_num [r]) ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prime_5156902474397 : Nat.Prime 5156902474397 :=
  lucas_nat _ 2 [(2, 2), (107, 1), (12048837557, 1)] (by norm_num [r]) ⟨by norm_num, by norm_num, prime_12048837557⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prime_1670836401704629 : Nat.Prime 1670836401704629 :=
  lucas_nat _ 2 [(2, 2), (3, 4), (5156902474397, 1)] (by norm_num [r]) ⟨by norm_num, by norm_num, prime_5156902474397⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prime_1593227 : Nat.Prime 1593227 :=
  lucas_nat _ 2 [(2, 1), (19, 1), (41927, 1)] (by norm_num [r]) ⟨by norm_num, by norm_num, by norm_num⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prime_639533339 : Nat.Prime 639533339 :=
  lucas_nat _ 2 [(2, 1), (229, 1), (853, 1), (1637, 1)] (by norm_num [r]) ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prime_65865678001877903 : Nat.Prime 65865678001877903 :=
  lucas_nat _ 5 [(2, 1), (83, 1), (379, 1), (1637, 1), (639533339, 1)] (by norm_num [r]) ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_639533339⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prime_13818364434197438864469338081 : Nat.Prime 13818364434197438864469338081 :=
  lucas_nat _ 3 [(2, 5), (5, 1), (823, 1), (1593227, 1), (65865678001877903, 1)] (by norm_num [r]) ⟨by norm_num, by norm_num, by norm_num, prime_1593227, prime_65865678001877903⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prime_r : Nat.Prime r :=
  lucas_nat _ 5 [(2, 28), (3, 2), (13, 1), (29, 1), (983, 1), (11003, 1), (237073, 1), (405928799, 1), (1670836401704629, 1), (13818364434197438864469338081, 1)] (by norm_num [r]) ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_405928799, prime_1670836401704629, prime_13818364434197438864469338081⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- `ZkSteps.lean`・`LessThan.lean` の仮定 `IsPrime p`（2 ≤ p ∧ 約数は 1 か p）を r が満たす。 -/
theorem isPrime_r : 2 ≤ r ∧ ∀ d, d ∣ r → d = 1 ∨ d = r :=
  ⟨prime_r.two_le, fun _ h => (Nat.dvd_prime prime_r).mp h⟩

/-- circomlib の LessThan の `assert(n <= 252)` なら、`lessThan_sound` の仮定 2^(n+1) < p が r で成り立つ。
253 では 2^254 > r で成り立たない。 -/
theorem lessThan_bound (n : ℕ) (hn : n ≤ 252) : 2 ^ (n + 1) < r := by
  have h : 2 ^ (n + 1) ≤ 2 ^ 253 := Nat.pow_le_pow_right (by norm_num) (by omega)
  exact lt_of_le_of_lt h (by norm_num [r])

theorem lessThan_bound_tight : ¬ 2 ^ (253 + 1) < r := by norm_num [r]

#print axioms prime_r
#print axioms lessThan_bound
