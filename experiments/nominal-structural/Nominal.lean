-- 『コーディングを支える技術』の加筆案「名前的型システムと構造的型システムの違い」の
-- Dart の例（同じ形の T1 と T2）を Lean で書く

structure T1 where
  x : Int

structure T2 where
  x : Int

-- (1) 同じ形でも名前が違えば別の型か
def b : T2 := { x := 1 }
def a1 : T1 := b

-- (2) 中身を写せば通る（形を使うのは書く人）
def a2 : T1 := ⟨b.x⟩
def a3 : T1 := { x := b.x }

-- (3) extends で部分型の関係を宣言すると、自動でつながるか
structure T3 extends T1 where
  y : Int

def c : T3 := { x := 1, y := 2 }
def a4 : T1 := c
def a5 : T1 := c.toT1

-- (4) 名前だけ付けた別名（def / abbrev）は新しい型ではない
abbrev T4 := T1
def d : T4 := { x := 1 }
def a6 : T1 := d
