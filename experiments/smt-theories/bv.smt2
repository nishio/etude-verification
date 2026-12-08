(declare-const x (_ BitVec 8))
(assert (bvslt (bvadd x #x01) x))
(check-sat)
(get-model)
