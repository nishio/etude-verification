-- 本物の Lean で、A・B・C をプリミティブ（axiom で置いた中身の無い命題）にして S と間違い 2 つを検査する（2026-12-18）。
-- わざと拒ませる行が 3 つある（s_bad1・s_bad2・最初の example）ので、終了コードは 1。
-- 実行: lean Atoms.lean
-- A・B・C をプリミティブ（中身の無い定数）として置く。∀ は書かない
axiom A : Prop
axiom B : Prop
axiom C : Prop

theorem s_ok : (A → B → C) → (A → B) → A → C := fun f g x => f x (g x)
theorem s_bad1 : (A → B → C) → (A → B) → A → C := fun f _ x => f x x
theorem s_bad2 : (A → B → C) → (A → B) → A → C := fun _ g x => g x

-- 全部同じ 1 つの命題にすると、間違いも通る
axiom N : Prop
theorem n_ok : (N → N → N) → (N → N) → N → N := fun f g x => f x (g x)
theorem n_bad1 : (N → N → N) → (N → N) → N → N := fun f _ x => f x x
theorem n_bad2 : (N → N → N) → (N → N) → N → N := fun _ g x => g x

-- s_ok はこの A・B・C についての定理。ほかの命題には使えない
example (P Q R : Prop) : (P → Q → R) → (P → Q) → P → R := s_ok
-- ∀ を書いた版なら、どの命題にも当てられる
theorem s_all : ∀ (A B C : Prop), (A → B → C) → (A → B) → A → C := fun _ _ _ f g x => f x (g x)
example (P Q R : Prop) : (P → Q → R) → (P → Q) → P → R := s_all P Q R
