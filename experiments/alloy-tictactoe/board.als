-- 盤・勝ち筋の定義（時間を持たない部分）。tictactoe.als と lines.als が open する。
-- run.py はモデルの勝ち筋 modelLines を 1 本ずつ消して変異させる。
module board

abstract sig Player {}
one sig X, O extends Player {}

abstract sig Status {}
one sig Playing, Won, Draw extends Status {}

abstract sig Idx {}
one sig I0, I1, I2 extends Idx {}

abstract sig Cell { r: one Idx, c: one Idx }
one sig C0, C1, C2, C3, C4, C5, C6, C7, C8 extends Cell {}
fact coords {
  C0.r = I0 and C0.c = I0
  C1.r = I0 and C1.c = I1
  C2.r = I0 and C2.c = I2
  C3.r = I1 and C3.c = I0
  C4.r = I1 and C4.c = I1
  C5.r = I1 and C5.c = I2
  C6.r = I2 and C6.c = I0
  C7.r = I2 and C7.c = I1
  C8.r = I2 and C8.c = I2
}

fun other: Player -> Player { X -> O + O -> X }

pred full[b: Cell -> Player] { Cell in b.Player }

-- モデルが勝ちの判定に使う勝ち筋
fun modelLines: Cell -> Cell -> Cell {
  C0 -> C1 -> C2 + C3 -> C4 -> C5 + C6 -> C7 -> C8 +
  C0 -> C3 -> C6 + C1 -> C4 -> C7 + C2 -> C5 -> C8 +
  C0 -> C4 -> C8 + C2 -> C4 -> C6
}

pred fullOf[b: Cell -> Player, x, y, z: Cell, p: Player] { (x + y + z) -> p in b }

pred wins[b: Cell -> Player, p: Player] {
  some x, y, z: Cell | x -> y -> z in modelLines and fullOf[b, x, y, z, p]
}

-- modelLines を使わず、座標（行・列・斜め）から作った勝ち筋
fun anti: Idx -> Idx { I0 -> I2 + I1 -> I1 + I2 -> I0 }
pred specLine[x, y, z: Cell] {
  (x.r = y.r and y.r = z.r) or
  (x.c = y.c and y.c = z.c) or
  (x.r = x.c and y.r = y.c and z.r = z.c) or
  (x.r -> x.c in anti and y.r -> y.c in anti and z.r -> z.c in anti)
}
pred specWin[b: Cell -> Player, p: Player] {
  some disj x, y, z: Cell | specLine[x, y, z] and fullOf[b, x, y, z, p]
}
