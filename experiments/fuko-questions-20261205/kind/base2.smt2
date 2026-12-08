; 2-帰納法の土台: 初期状態から 2 手（s0, s1）で P が破れるか
(declare-const a0 Int) (declare-const b0 Int) (declare-const a1 Int) (declare-const b1 Int)
(assert (and (= a0 0) (= b0 0)))
(assert (and (= a1 b0) (= b1 a0)))
(assert (or (not (= a0 0)) (not (= a1 0))))
(check-sat)
