; 同じ式を整数の算術として（< も + も 0 も普通の意味）
(declare-const x Int) (declare-const y Int)
(assert (< x y))
(assert (not (< x (+ y 0))))
(check-sat)
