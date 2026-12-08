---- MODULE Bad ----
\* safety の破れ: 間違えて 4 まで進めてしまう版
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 4 /\ x' = x + 1
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Safe == x <= 3
====
