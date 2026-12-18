/-
grind の部品を、スライドの検証条件の中身で 1 つずつ見る。
エラーになる行は、わざと残してある（grind が示せないことを見せるため）。
変数の名前は vcgen の表示とプログラムに合わせた（reverse は pref・cur・b、繰り返し自乗法は x・y・e・root・n）。
-/

-- 1. 合同閉包: a = b なら f (f b) = f (f a)。登録された定理を 1 つも使わない（grind only）
example (f : Nat → Nat) (a b : Nat) (h : a = b) : f (f b) = f (f a) := by grind only

-- 2. E-matching: reverse の「1 回分」の検証条件の中身。
--    標準ライブラリの List.reverse_concat が grind 用に登録されているので、補題なしで通る
set_option trace.grind.ematch.instance true in
example (pref : List α) (cur : α) (b : List α)
    (h : b = pref.reverse) : cur :: b = (pref ++ [cur]).reverse := by
  grind

--    登録された定理を使わせない（grind only）と通らない【エラー】
example (pref : List α) (cur : α) (b : List α)
    (h : b = pref.reverse) : cur :: b = (pref ++ [cur]).reverse := by
  grind only

-- 3. 線形算術: 停止の尺度が減ること
example (e : Nat) (h : 0 < e) : e - 1 < e := by grind
example (e : Nat) (h : 0 < e) : e / 2 < e := by grind
--    自然数の引き算は 0 で止まる（0 - 1 = 0）ので、0 < e が無いと成り立たない
#eval (0 : Nat) - 1

-- 4. 環: 掛け算の並べ替えと代入
example (root n : Nat) : 1 * root ^ n = root ^ n := by grind
example (x y p q t : Nat) (h1 : x * p = q) (h2 : y * q = t) : x * y * p = t := by grind

-- 5. 場合分け: 結論が「A かつ B」だと、その否定は「A でない、または B でない」になる
example (e mb : Nat) (p : Prop) (hp : p) (h1 : 0 < e) (h2 : e = mb) : e - 1 < mb ∧ p := by grind
--    if の場合分け。-splitIte で止めると通らない【エラー】
example (c : Bool) (x y : Nat) (h : x = y) : (if c then x else y) = x := by grind
example (c : Bool) (x y : Nat) (h : x = y) : (if c then x else y) = x := by grind -splitIte

-- 6. grind が補題なしでは示せない冪の事実【3 つともエラー】。スライドの「適切な補題は要る」の中身
example (x e : Nat) (h : 0 < e) : x * x ^ (e - 1) = x ^ e := by grind
example (x e : Nat) (h : e % 2 = 0) : (x * x) ^ (e / 2) = x ^ e := by grind
example (x e : Nat) (h : ¬ 0 < e) : x ^ e = 1 := by grind
--    指数が e + 1 の形なら示せる
example (x e : Nat) : x ^ (e + 1) = x * x ^ e := by grind
--    e が k + 1 だと分かっていれば、e - 1 の形でも示せる
example (x e k : Nat) (hk : e = k + 1) : x * x ^ (e - 1) = x ^ e := by grind
--    ¬0 < e から e = 0 は分かっている（f e = f 0 は通る）
example (e : Nat) (f : Nat → Nat) (h : ¬ 0 < e) : f e = f 0 := by grind
--    でも e = 0 から x ^ e = 1 は出ない【エラー】
example (x e : Nat) (h : e = 0) : x ^ e = 1 := by grind
--    結論に x ^ 0 と書いても、黒板に載る前に 1 に書き換えられる【エラー。表示は ¬x ^ e = 1】
example (x e : Nat) (h : e = 0) : x ^ e = x ^ 0 := by grind
--    人が「e は 0 か、何か + 1 か」の場合分けを書けば、残りは grind が示す
example (x e : Nat) (h : 0 < e) : x * x ^ (e - 1) = x ^ e := by
  cases e <;> grind
example (x e : Nat) (h : ¬ 0 < e) : x ^ e = 1 := by
  cases e <;> grind
--    指数の足し算の法則は知っている
example (x a b : Nat) : x ^ (a + b) = x ^ a * x ^ b := by grind
--    指数の掛け算の法則と、掛け算の冪の法則は知らない【3 つともエラー】
example (x a b : Nat) : x ^ (a * b) = (x ^ a) ^ b := by grind
example (x e : Nat) : (x * x) ^ e = x ^ (2 * e) := by grind
example (x e : Nat) : (x * x) ^ e = x ^ e * x ^ e := by grind

-- 7. 補題を渡すと、E-matching が黒板の上の項に当てはめる
theorem pow_odd_step (x e : Nat) (h : 0 < e) : x * x ^ (e - 1) = x ^ e := by
  cases e with
  | zero => omega
  | succ k => simp [Nat.pow_succ, Nat.mul_comm]

theorem pow_exit (x e : Nat) (h : ¬ 0 < e) : x ^ e = 1 := by
  have : e = 0 := by omega
  subst this; rfl

--    「奇数の枝」の検証条件の中身（尺度の部分と、使わない仮定 e % 2 = 1 を外したもの）
set_option trace.grind.ematch.instance true in
example (x y e root n : Nat) (hinv : y * x ^ e = root ^ n) (h1 : 0 < e) :
    x * y * x ^ (e - 1) = root ^ n := by
  grind [pow_odd_step]

--    grind? は、使ったものだけの手順を出す（instantiate only [pow_odd_step] のあと ring）
example (x y e root n : Nat) (hinv : y * x ^ e = root ^ n) (h1 : 0 < e) :
    x * y * x ^ (e - 1) = root ^ n := by
  grind? [pow_odd_step]

--    「条件が偽」の検証条件の中身。pow_exit は x ^ e と root ^ n の両方に当てはめられる
set_option trace.grind.ematch.instance true in
example (x y e root n : Nat) (hinv : y * x ^ e = root ^ n) (h1 : ¬ 0 < e) :
    y = root ^ n := by
  grind [pow_exit]

-- 8. 「どの形を見たら当てはめるか」で結果が変わる
--    左辺 x * x ^ (e - 1) の形で当てはめる（[grind =]）と失敗する【エラー】。
--    黒板にあるのは (x * y) * x ^ (e - 1) で、x * x ^ (e - 1) の形の項が無い
example (x y e root n : Nat) (hinv : y * x ^ e = root ^ n) (h1 : 0 < e) :
    x * y * x ^ (e - 1) = root ^ n := by
  grind [= pow_odd_step]

--    右辺 x ^ e の形で当てはめる（[grind =_]）と、冪 3 つ全部に当てはめて通る
set_option trace.grind.ematch.instance true in
example (x y e root n : Nat) (hinv : y * x ^ e = root ^ n) (h1 : 0 < e) :
    x * y * x ^ (e - 1) = root ^ n := by
  grind [=_ pow_odd_step]

-- 9. 失敗の報告。補題なしの「奇数の枝」【エラー】
--    Assignment の所に x := 0、e := 1 なのに「x ^ (e - 1)」:= 0 のような割り当てが出る
example (x y e root n : Nat) (hinv : y * x ^ e = root ^ n) (h1 : 0 < e) :
    x * y * x ^ (e - 1) = root ^ n := by
  grind
