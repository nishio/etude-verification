; 「x > 0 かつ y > 0 なら x + y > 0」を、否定が解を持たないことで示す
(declare-const x Int) (declare-const y Int)
(assert (> x 0)) (assert (> y 0))
(assert (not (> (+ x y) 0)))
(check-sat)
