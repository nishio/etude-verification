-- 0 + n = n は、どの n でも成り立つ（帰納法で示せる）
example (n : Nat) : 0 + n = n := Nat.zero_add n
-- でも 2 つの関数は、計算だけでは同じにならない（n が変数のままだと 0 + n が計算で進まない）
example : (fun n : Nat => 0 + n) = (fun n => n) := rfl
