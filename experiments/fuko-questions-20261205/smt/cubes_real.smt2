; 同じ式を実数で
(declare-const x Real) (declare-const y Real) (declare-const z Real)
(assert (= (+ (* x x x) (* y y y) (* z z z)) 33))
(check-sat)
(get-value (x y z))
