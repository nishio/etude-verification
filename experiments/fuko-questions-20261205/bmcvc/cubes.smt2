; 整数で x^3 + y^3 + z^3 = 33（2019 年に 16 桁の数の解が見つかった有名な問題）
(set-option :timeout 5000)
(declare-const x Int) (declare-const y Int) (declare-const z Int)
(assert (= (+ (* x x x) (* y y y) (* z z z)) 33))
(check-sat)
(get-info :reason-unknown)
