(declare-const x Int)
(assert (< (+ x 1) x))
(check-sat)
