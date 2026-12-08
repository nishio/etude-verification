; 反例を探す: x は 0 から 2 ずつ増える。3 手以内に x = 7 になる実行はあるか
(declare-const x0 Int) (declare-const x1 Int) (declare-const x2 Int) (declare-const x3 Int)
(assert (= x0 0)) (assert (= x1 (+ x0 2))) (assert (= x2 (+ x1 2))) (assert (= x3 (+ x2 2)))
(assert (or (= x0 7) (= x1 7) (= x2 7) (= x3 7)))   ; 性質「x ≠ 7」の否定
(check-sat)
