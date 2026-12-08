-- 人が書く形
theorem twoThree : 2 + 3 = 5 := rfl
-- エラボレータが作り、カーネルが受け取る形（暗黙の引数・型クラスのインスタンス・数の書き方を全部書き出す）
set_option pp.all true in
#print twoThree
