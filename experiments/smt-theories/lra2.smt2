(declare-const x Real)
(assert (and (< 0 (* 2 x)) (< (* 2 x) 2)))
(check-sat)
(get-model)
