---- MODULE Counter ----
\* 0 から 3 まで 1 ずつ進むカウンタ。
\* safety: x は 3 を超えない（悪いことは起きない）
\* liveness: いつか x = 3 になる（良いことはいつか起きる）
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
SpecNoFair == Init /\ [][Next]_x
SpecFair   == SpecNoFair /\ WF_x(Next)
Safe == x <= 3
Reach3 == <>(x = 3)
====
