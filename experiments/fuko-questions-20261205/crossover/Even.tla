---- MODULE Even ----
\* x と y は 0 から始め、x は 2 ずつ、y は 4 ずつ増える（N で折り返す）。性質: x + y は偶数
EXTENDS Naturals
CONSTANT N
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == \/ (x' = (x + 2) % N /\ y' = y)
        \/ (y' = (y + 4) % N /\ x' = x)
Inv == (x + y) % 2 = 0
====
