"""12 個の主張に、タクティク 1 語ずつを当てる。1 つの主張と 1 つのタクティクごとに別のファイルにする。
同じファイルに並べると、失敗した定理（sorry 入り）も環境に入り、exact? がそれを引いてしまったため（1 回目の失敗）。"""
import os
LEMMAS = [
 ("s", "∀ (A B C : Prop), (A → B → C) → (A → B) → A → C"),
 ("mp", "∀ (A B : Prop), A → (A → B) → B"),
 ("add_zero", "∀ (x : Nat), x + 0 = x"),
 ("zero_add", "∀ (x : Nat), 0 + x = x"),
 ("one_add_one", "1 + 1 = 2"),
 ("add_comm", "∀ (a b : Nat), a + b = b + a"),
 ("add_assoc", "∀ (a b c : Nat), a + b + c = a + (b + c)"),
 ("mul_add", "∀ (a b c : Nat), a * (b + c) = a * b + a * c"),
 ("le_lt", "∀ (a b : Nat), a ≤ b → a < b + 1"),
 ("rev_rev", "∀ (l : List Nat), l.reverse.reverse = l"),
 ("len_append", "∀ (l m : List Nat), (l ++ m).length = l.length + m.length"),
 ("sum_formula", "∀ (n : Nat), 2 * sumTo n = n * (n + 1)"),
]
TACS = ["rfl", "decide", "simp", "omega", "grind", "exact?"]
PRE = """def sumTo : Nat → Nat
  | 0 => 0
  | n + 1 => (n + 1) + sumTo n
"""
if __name__ == "__main__":
    os.makedirs("oneword", exist_ok=True)
    for name, st in LEMMAS:
        for t in TACS:
            tn = t.replace("?", "Q")
            open(f"oneword/{name}__{tn}.lean", "w").write(PRE + f"\ntheorem {name}__{tn} : {st} := by\n  intros\n  {t}\n")
