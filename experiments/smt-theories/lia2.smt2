(declare-const x Int)
(assert (and (< 0 (* 2 x)) (< (* 2 x) 2)))
(check-sat)
