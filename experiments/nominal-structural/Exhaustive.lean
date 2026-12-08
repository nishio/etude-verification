-- 10年の変化の「パターンマッチ」と「Result 型」: Lean は match の漏れを型検査で落とすか
def describe (r : Except String Nat) : String :=
  match r with
  | .ok n => s!"ok {n}"

-- Hoare の null（部分関数）を Option で書くと、none の場合を書き忘れたら落ちるか
structure Person where
  name : String
  father : Option String

def fatherName (p : Person) : String :=
  match p.father with
  | some f => f
