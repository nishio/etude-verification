; 2-帰納法の 1 手: P が成り立つ「続いた 2 つの状態」から、次の 1 手で P が破れるか
(declare-const a0 Int) (declare-const b0 Int) (declare-const a1 Int) (declare-const b1 Int) (declare-const a2 Int) (declare-const b2 Int)
(assert (= a0 0)) (assert (= a1 0))       ; P(s0), P(s1)
(assert (and (= a1 b0) (= b1 a0)))        ; s0 → s1
(assert (and (= a2 b1) (= b2 a1)))        ; s1 → s2
(assert (not (= a2 0)))                   ; P(s2) が破れる
(check-sat)
