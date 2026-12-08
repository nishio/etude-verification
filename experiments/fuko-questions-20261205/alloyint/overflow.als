sig A {}
-- 1. 間違った反例: 9 個の A を数えると、4 ビットの整数では溢れて負になる
check countNonNeg { #A >= 0 } for exactly 9 A, 4 Int
-- 2. 見逃し: 「x と y が 0 以上なら x + y は 0 以上」は、溢れるなら本当は破れる（本物の溢れの反例）
check sumNonNeg { all x, y: Int | (x >= 0 and y >= 0) implies x.plus[y] >= 0 } for 4 Int
-- 3. 見逃し: 「どんな x, y でも x + y は 9 にならない」は算数では偽（4 + 5）。でも 4 ビット（-8〜7）では 9 を表せないので反例が出ない
check sumNot9 { all x, y: Int | x.plus[y] != 9 } for 4 Int
-- 同じ性質を 5 ビットで
check sumNot9wide { all x, y: Int | x.plus[y] != 9 } for 5 Int
