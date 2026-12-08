-- 型クラスの探索が無限に潜る形: Foo α を探すのに Foo (List α) を探し、それには Foo (List (List α)) を…
class Foo (α : Type) where
  x : Nat
instance [Foo (List α)] : Foo α := ⟨0⟩
#synth Foo Nat
