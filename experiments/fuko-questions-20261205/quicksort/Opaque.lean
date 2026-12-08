partial def collatzSteps (n : Nat) : Nat :=
  if n ≤ 1 then 0 else if n % 2 == 0 then 1 + collatzSteps (n / 2) else 1 + collatzSteps (3 * n + 1)
-- partial の関数は、証明の中で中身を展開できない
example : collatzSteps 6 = 8 := by rfl
