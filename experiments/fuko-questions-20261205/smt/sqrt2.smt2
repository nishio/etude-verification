; x * x = 2 は実数なら解がある（√2）、整数なら無い
(push)
(declare-const r Real) (assert (= (* r r) 2.0)) (check-sat) (get-value (r))
(pop)
(push)
(declare-const n Int) (assert (= (* n n) 2)) (check-sat)
(pop)
