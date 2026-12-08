---- MODULE Even ----
\* x は 0 から始めて 2 ずつ増える（20 で止まる）。安全: x は 5 にならない。
\* 帰納法の 1 手を確かめるには、「安全な全ての状態」から 1 手だけ進めて、安全のままかを見る。
EXTENDS Naturals
VARIABLE x
Safe == x /= 5
Inv  == Safe /\ x % 2 = 0          \* 強めた不変条件
Next == x < 20 /\ x' = x + 2
\* 本当の動き: 0 から始める
Spec    == x = 0 /\ [][Next]_x
\* 1 手の検査: 安全な状態ならどこからでも始める
StepSafe == x \in 0..20 /\ Safe /\ [][Next]_x
StepInv  == x \in 0..20 /\ Inv  /\ [][Next]_x
====
