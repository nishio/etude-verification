; 量化子つきの式で、ソルバが「分からない」と返す例
(set-option :timeout 5000)
(declare-fun f (Int) Int)
(assert (forall ((x Int)) (> (f x) (f (+ x 1)))))   ; f は真に減り続ける
(assert (forall ((x Int)) (>= (f x) 0)))             ; でも 0 以上
(check-sat)
(get-info :reason-unknown)
