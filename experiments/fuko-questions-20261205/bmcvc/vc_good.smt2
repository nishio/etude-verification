; 証明する: 不変条件「x は偶数」が 1 手で保たれ、x ≠ 7 を導くか（帰納法の 1 手）
(declare-const x Int)
(assert (= (mod x 2) 0))                       ; 不変条件が成り立つ状態
(assert (or (not (= (mod (+ x 2) 2) 0)) (= (+ x 2) 7)))  ; 1 手後に不変条件が破れるか、x = 7 になる
(check-sat)
