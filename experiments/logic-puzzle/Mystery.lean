/-
小さな推理パズル（「Alloyで言語女子会殺人事件」の形をまねたもの）
- 容疑者は Ruby・Python・Perl・JS の 4 人。PHP が裏山で殺された
- 犯人は 1 人で、犯行時刻に裏山にいた。犯人でない人は裏山にいなかった
- 犯人でない人は本当のことを言う。犯人は嘘をついてもよい
- Ruby「Python は海岸にいた」
- Python「Perl と私は同じ場所にいた」
- Perl「JS は海岸にいなかった」
- JS「Ruby は河川敷にいた」
場所: 0 = 河川敷, 1 = 海岸, 2 = 裏山。人: 0 = Ruby, 1 = Python, 2 = Perl, 3 = JS
-/

def place (ru py pe js : Fin 3) : Fin 4 → Fin 3
  | 0 => ru | 1 => py | 2 => pe | 3 => js

/-- 犯人 k と、4 人の居場所が、全ての手がかりと合うか -/
def consistent (k : Fin 4) (ru py pe js : Fin 3) : Prop :=
  let at_ := place ru py pe js
  (∀ p : Fin 4, (at_ p = 2 ↔ p = k)) ∧
  (k ≠ 0 → py = 1) ∧        -- Ruby が犯人でなければ、Ruby の言葉は正しい
  (k ≠ 1 → pe = py) ∧       -- Python
  (k ≠ 2 → js ≠ 1) ∧        -- Perl
  (k ≠ 3 → ru = 0)          -- JS

instance (k : Fin 4) (ru py pe js : Fin 3) : Decidable (consistent k ru py pe js) := by
  unfold consistent; exact inferInstance

/-- Alloy の run のように、手がかりに合う場合を全部並べる -/
def solutions : List (Fin 4 × Fin 3 × Fin 3 × Fin 3 × Fin 3) := Id.run do
  let mut out := []
  for k in List.finRange 4 do
    for ru in List.finRange 3 do
      for py in List.finRange 3 do
        for pe in List.finRange 3 do
          for js in List.finRange 3 do
            if consistent k ru py pe js then out := out ++ [(k, ru, py, pe, js)]
  return out

#eval solutions

/-- 犯人は JS（3）に決まる。手がかりに合う全ての場合で犯人が JS -/
theorem killer_is_js : ∀ (k : Fin 4) (ru py pe js : Fin 3), consistent k ru py pe js → k = 3 := by
  decide

/-- 手がかりは矛盾していない（合う場合が少なくとも 1 つある） -/
theorem clues_consistent : ∃ (ru py pe js : Fin 3), consistent 3 ru py pe js := by
  decide

#print axioms killer_is_js
