#!/bin/bash
# 同じ性質を、状態を数えずに帰納法の 1 手で確かめる（Z3）。N が変わっても式の大きさは変わらない
N=$1
cat <<SMT
(declare-const x Int) (declare-const y Int) (declare-const x2 Int) (declare-const y2 Int)
(define-fun dom ((a Int)) Bool (and (>= a 0) (< a $N) (= (mod a 2) 0)))
(define-fun inv ((a Int) (b Int)) Bool (= (mod (+ a b) 2) 0))
(assert (and (dom x) (dom y) (inv x y)))
(assert (or (and (= x2 (mod (+ x 2) $N)) (= y2 y)) (and (= y2 (mod (+ y 4) $N)) (= x2 x))))
(assert (not (and (dom x2) (dom y2) (inv x2 y2))))
(check-sat)
SMT
