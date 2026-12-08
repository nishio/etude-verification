; 不変条件を弱くした（「x ≠ 7」だけ）: 1 手後に 7 になる状態が「ありうる」と答える
(declare-const x Int)
(assert (not (= x 7)))
(assert (= (+ x 2) 7))
(check-sat)
(get-value (x))
