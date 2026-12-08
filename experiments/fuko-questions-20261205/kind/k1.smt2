; 系: a と b を入れ替える（a' = b, b' = a）。初期は a = b = 0。性質 P: a = 0
; 1-帰納法の 1 手: P が成り立つ 1 つの状態から、1 手で P が破れるか
(declare-const a0 Int) (declare-const b0 Int) (declare-const a1 Int) (declare-const b1 Int)
(assert (= a0 0))                         ; P(s0)
(assert (and (= a1 b0) (= b1 a0)))        ; s0 → s1
(assert (not (= a1 0)))                   ; P(s1) が破れる
(check-sat) (get-value (a0 b0))
